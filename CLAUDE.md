# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

A lifetime ECL engine (IFRS 9) is compared with a formal specification in Lean 4 with Mathlib. The original engine contains three planted errors and is disproved; the corrected engine is proved equal to the specification. The README is written for risk and finance readers who do not know Lean.

## Commands

Everything runs in Linux or WSL, with elan installed. `tools/lean.sh` puts Lean on the PATH and changes to the repo root; `lean/TestCases.lean` needs that because it opens `data/...` by relative path.

```bash
bash tools/setup_wsl.sh                                               # once: Lean and prebuilt Mathlib
bash tools/verify_all.sh                                              # everything, about 2 minutes
bash tools/lean.sh lake build                                         # build only
bash tools/lean.sh lake build Verification_Fixed                      # one module and its imports
bash tools/lean.sh lake env lean tools/show_errors.lean               # one file outside the library
bash tools/lean.sh lake env lean --run lean/TestCases.lean buggy      # reconcile; or: fixed, attribution
python3 tools/crosscheck.py data/reconciliation_fixed.csv             # check expected values without Lean
```

Proofs are the tests: a module that builds is verified. Work is done when `verify_all.sh` ends with `OVERALL: ALL CHECKS PASSED`. It rewrites tracked files in `logs/` and `data/`. After a run without content changes, only the times and version lines in `logs/verification.log` should differ.

## Architecture

Requirement IDs (`REQ-001` to `REQ-016`) in `docs/METHODOLOGY.md` link the methodology, the Lean files, the findings (`IVF-1` to `IVF-3`) and the validation report.

- **Specification and engine are written differently on purpose.** `Specification.lean` uses functions of the year `t`, counted from 1, with `∑` and `∏`. The engines use lists of yearly values, running totals and `foldl`. The engines import `Specification` for the input structures only.
- **`yearly` in `Verification.lean` joins the two.** It turns a function of the year into a list. Component theorems have the form `someCurve ... = yearly T (Spec.something x s)` and are combined into the theorem for the whole engine.
- **`Verification_Fixed.lean` imports `Verification.lean`** and reuses these helper lemmas, so a change there affects both sets of proofs.
- **`Valid` is the condition of the main theorem.** The engine itself accepts invalid input; only `parseRow` in `TestCases.lean` rejects it.
- **`EngineCounterexamples.lean` has `engine`,** the original engine with its three faulty components as parameters. The effect of each error on its own is calculated with it.
- **`AxiomAudit.lean` fails the build** if a proof uses more than Lean's three standard axioms, or if an engine uses a calculation function of the specification.
- All amounts are exact rationals (`ℚ`). Comparisons are exact, without a tolerance.

## Rules

- **Frozen files must stay byte-identical:** `docs/METHODOLOGY.md`, `docs/SEEDED_ERRORS.md`, `lean/Specification.lean`, `lean/Implementation_Buggy.lean`, `tools/worked_examples.py`, and the validator's files in `evidence/`. Never edit them to make a proof pass. A real change to the methodology or specification needs a new version and a new hash line in `logs/freeze_hashes.txt`; `verify_all.sh` uses the last line for each file name.
- **Keep the names and places of `logs/freeze_hashes.txt` and `tools/worked_examples.py`.** Frozen files refer to them.
- **Do not change `* -text` in `.gitattributes`.** Converted line endings break the hashes.
- **Never use `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` or `implemented_by`** in the modules in `lean/`. `verify_all.sh` searches for these words, also in comments. Only `AxiomAudit.lean` is exempt.
- **A failed proof attempt is not evidence of an error.** To call something wrong, give a loan that is proved `Valid` and prove that the results differ.
- **A new Lean module with proofs** must be added in three places: `roots` in `lakefile.toml`, `MODULES` in `tools/verify_all.sh` and `projectModules` in `lean/AxiomAudit.lean`.
- **Do not name a module `Counterexamples`.** Mathlib has a library with that name.
- **Run one `leanchecker` process at a time.** Each one loads Mathlib, and several can use up the memory.
- **Results are repeated by hand** in `README.md`, `docs/images/method.svg` and `docs/VALIDATION_REPORT.md`. If a result changes, update all three from the files in `logs/`.
