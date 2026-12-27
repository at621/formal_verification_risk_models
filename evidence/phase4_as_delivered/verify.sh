#!/usr/bin/env bash
# Rebuilds Counterexamples.lean and Verification.lean from source by calling `lean` directly.
# `lake build` cannot be used: Mathlib has its own library called `Counterexamples`, and Lake
# pulls that one in as soon as a file imports `Counterexamples`.
# Usage: verify.sh [file stems], default: Counterexamples Verification
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")" || exit 1
OUT="$PWD/.lake/build/lib/lean"
export LEAN_PATH="$OUT:$(lake env printenv LEAN_PATH)"
[ $# -eq 0 ] && set -- Counterexamples Verification
lean --version
sha256sum METHODOLOGY.md Specification.lean Implementation_Buggy.lean Counterexamples.lean Verification.lean
echo "== lake build Specification Implementation_Buggy"
lake build Specification Implementation_Buggy 2>&1 | grep -v 'module system'
for f in "$@"; do
  rm -f "$OUT/$f".*
  echo "== lean $f.lean"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$OUT/$f.olean" -i "$OUT/$f.ilean" "$f.lean" || { echo "== FAILED: $f"; exit 1; }
  echo "== OK: $f"
done
echo "== BUILD SUCCESSFUL"
