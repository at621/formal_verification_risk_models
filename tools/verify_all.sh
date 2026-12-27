#!/usr/bin/env bash
# Rebuilds and re-verifies the whole project from source. Run in WSL/Linux after setup_wsl.sh:
#   bash tools/verify_all.sh
# Writes logs/verification.log, logs/compilation.log, logs/reconciliation_*.log and logs/lean_error_list.txt.
set -uo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
MODULES="Specification Implementation_Buggy Implementation_Fixed EngineCounterexamples Verification Verification_Fixed"
C=logs/compilation.log; V=logs/verification.log; T=$(mktemp -d); fail=0
check() { if [ "$1" -eq 0 ]; then echo "PASS  $2"; else echo "FAIL  $2"; fail=1; fi; }

# 1. Clean build. Only this project's own output is removed, never Mathlib's.
rm -rf .lake/build
{ echo "# Clean build $(date -u +%Y-%m-%dT%H:%M:%SZ)"; lean --version; lake --version; lake build; } > "$C" 2>&1; built=$?

# 2. Independent parts, side by side.
pids=()
# One checker process for all modules: a process per module would load Mathlib six times.
( lake env leanchecker $MODULES > "$T/chk" 2>&1; echo $? > "$T/rc_chk" ) & pids+=($!)
( lake env lean tools/audit_selftest.lean > "$T/self" 2>&1; echo $? > "$T/rc_self" ) & pids+=($!)
for m in buggy fixed attribution; do
  ( lake env lean --run lean/TestCases.lean $m > "logs/reconciliation_$m.log" 2>&1; echo $? > "$T/rc_run_$m" ) & pids+=($!)
done
( lake env lean tools/show_errors.lean > logs/lean_error_list.txt 2>&1; echo $? > "$T/rc_err" ) & pids+=($!)
wait "${pids[@]}"
for f in reconciliation reconciliation_fixed; do python3 tools/crosscheck.py data/$f.csv > "$T/py_$f" 2>&1; echo $? > "$T/rc_py_$f"; done

# 3. Results.
{
  echo "# Verification run $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  lean --version
  echo; echo "== Frozen files"
  for f in docs/METHODOLOGY.md lean/Specification.lean lean/Implementation_Buggy.lean docs/SEEDED_ERRORS.md; do
    want=$(grep " \*\?$(basename "$f")\$" logs/freeze_hashes.txt | tail -1 | cut -c1-64); have=$(sha256sum "$f" | cut -c1-64)
    [ "$want" = "$have" ]; check $? "$f matches its frozen hash $have"
  done
  echo; echo "== Build and proofs"
  check $built "clean build of all modules"
  ! grep -qE "^error|declaration uses" "$C"; check $? "no errors and no 'sorry' warnings in the build log"
  ! grep -nwE "sorry|admit|native_decide|axiom|unsafe|implemented_by" $(printf 'lean/%s.lean ' $MODULES) lean/TestCases.lean; check $? "no forbidden constructs in the source files"
  check "$(cat "$T/rc_chk")" "leanchecker replayed: $MODULES"; cat "$T/chk"
  check "$(cat "$T/rc_self")" "audit self-test"; grep -A1 "SELF-TEST" "$T/self"
  check "$(cat "$T/rc_err")" "list of errors written to logs/lean_error_list.txt"
  echo; echo "== Numerical runs"
  for m in buggy fixed attribution; do check "$(cat "$T/rc_run_$m")" "reconciliation run: $m"; done
  for f in reconciliation reconciliation_fixed; do check "$(cat "$T/rc_py_$f")" "Python cross-check"; cat "$T/py_$f"; done
  grep -q "^Differences (FAIL): *0$" logs/reconciliation_fixed.log; check $? "corrected engine matches on every loan"
  echo; echo "== Audit output and axioms (from the build log)"
  sed -n '/AxiomAudit.lean:/,$p' "$C" | grep -vE "module system|^(⚠|✔|ℹ)"
  echo; [ $fail -eq 0 ] && echo "OVERALL: ALL CHECKS PASSED" || echo "OVERALL: AT LEAST ONE CHECK FAILED"
} > "$V" 2>&1
grep -E "^(PASS|FAIL|OVERALL|SELF)|AUDIT|confirmed" "$V"
rm -rf "$T"
grep -q "^OVERALL: ALL" "$V"
