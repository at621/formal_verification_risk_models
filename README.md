# Can a computer prove that an ECL engine is right?

Testing an expected credit loss (ECL) engine shows that it is right for the loans you tested. This project uses the proof tool [Lean](https://lean-lang.org) to show it for **every valid loan**.

We planted three errors in a small lifetime ECL engine. A separate validator found all three, and the corrected engine is proved to follow the written methodology exactly.

## How it works

![The verification method in eight steps, from the written methodology to a proved and reconciled engine](docs/images/method.svg)

**Two descriptions of the same rules (steps 1 to 3).** The ECL rules are first written in words and formulas. They are then turned into two separate things: a mathematical specification, which says what ECL *should be*, and an engine, which is the code that *calculates* it. The methodology and the specification were frozen before the engine was built, so neither could be adjusted to fit the code.

**The comparison (step 4).** The question is whether both give the same ECL for every valid loan. A loan is valid if its inputs are within the ranges set by the methodology, for example a PD between 0% and 100%. Lean accepts an answer only if every step of the proof is correct.

**If they are not equal (steps 5 and 6).** One valid loan with a different result is enough to prove an error. For example, a loan of 100,000 that is certain to default, with an LGD of 45% and an EIR of 0%, should have an ECL of 45,000. The original engine gave 0. The faulty part is corrected and the comparison starts again.

**If they are equal (steps 7 and 8).** The proof covers every valid loan, including loans nobody thought of testing. The portfolio of 150 loans then confirms the result with actual amounts, and a separate calculation in Python confirms the expected values.

## Results

| | Original engine | Corrected engine |
|---|---|---|
| Properties proved | 19 of 26 | **26 of 26** |
| Loans that match exactly | 6 of 150 | **150 of 150** |
| ECL of the 124 normal test loans | 3.98% too low | **Exact** |

| Planted error | What the engine did | Effect on its own, normal loans |
|---|---|---|
| Marginal PD | Used survival at the end of the year instead of the start | -5.82% |
| Discounting | Discounted every loss for one year too few | +4.77% |
| Scenario weighting | Averaged the scenario inputs instead of the scenario ECLs | -3.57% |

The errors partly cancel each other, so ordinary checks can miss them: 96 of the 150 loans are within 5% of the correct ECL.

This is the main statement that Lean proved. In words: for every valid loan, the corrected engine gives exactly the specified ECL.

```lean
∀ (x : Loan), Valid x → Fixed.fixedECL x = specifiedECL x
```

## Limits

- The proof compares the engine with the written rules. It does not show that the rules, the parameters or the loan data are right.
- It covers this Lean code only, not a version in another language or system.
- All loans are synthetic and the methodology is illustrative. AI agents wrote the engine and validated it, so the validation is not fully independent.

## Run it yourself

You need Linux, or Windows with [WSL](https://learn.microsoft.com/windows/wsl/install), with `git`, `curl` and Python 3, and about 12 GB of free disk space.

```bash
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y   # install Lean's installer, elan
git clone https://github.com/at621/formal_verification_risk_models.git
cd formal_verification_risk_models
bash tools/setup_wsl.sh     # once: download Lean and its library
bash tools/verify_all.sh    # check everything, about 2 minutes
```

The last line should be `OVERALL: ALL CHECKS PASSED`. You can ignore warnings about Lean's module system.

## Folder structure

The step numbers refer to the picture above.

```text
docs/                            Methodology (step 1), validation report, record of the planted errors
lean/                            The specification, both engines and all proofs
  Specification.lean               Step 2: the rules as mathematics
  Implementation_Buggy.lean        Step 3: the original engine with the planted errors
  Verification.lean                Step 4: checks of the original engine
  EngineCounterexamples.lean       Step 5: loans that prove the errors
  Implementation_Fixed.lean        Step 6: the corrected engine
  Verification_Fixed.lean          Step 7: proof that the corrected engine is right
  TestCases.lean                   Step 8: reconciliation of the portfolio
  AxiomAudit.lean                  Checks that no proof has a gap
data/                            The 150 synthetic loans and the results of both engines
logs/                            What Lean and the checks reported
evidence/                        The validator's files, exactly as delivered
tools/                           Scripts for setup and checks, and the Python calculation
```

**Where to start:** the [validation report](docs/VALIDATION_REPORT.md) has all findings and limitations, the [methodology](docs/METHODOLOGY.md) has the ECL rules, and the [error list from Lean](logs/lean_error_list.txt) shows the errors as Lean calculated them.

Licence: [MIT](LICENSE)
