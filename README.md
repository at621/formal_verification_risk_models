# Validating an IFRS 9 ECL engine with Lean

**[Lean](https://lean-lang.org) is a programming language that can also check mathematical proofs.** In Lean, you can write a calculation, state exactly what it should do, and prove that it always does so. Lean checks every step of the proof and rejects it if there is a mistake or a gap.

This repository shows how Lean can be used to validate a credit risk model. The example is a small IFRS 9 expected credit loss (ECL) engine, which is also written in Lean. We planted three errors in the original version and asked a separate AI agent to validate it. The agent knew that the engine contained errors, but not how many or where. It found all three. We then corrected the engine and used Lean to prove that it calculates ECL exactly as specified for every loan with valid inputs.

## Why Lean?

ECL engines are often validated by recalculating a sample of loans and comparing the results. This catches many errors, but an error that only affects loans outside the sample can go unnoticed. Lean adds three things:

- **Proof for every loan.** A proof in Lean covers all loans with valid inputs, not just those in a test portfolio.
- **Proof of errors.** When a calculation is wrong, Lean can prove it with a specific loan and exact amounts.
- **Repeatable checks.** After a change to the code, all proofs can be checked again in about two minutes.

## Lean in practice: the discount factor

The methodology discounts a loss in year *t* by 1 / (1 + EIR)<sup>t</sup>. In Lean, this rule is written as a definition:

```lean
def discount (x : Loan) (t : ℕ) : ℚ := 1 / (1 + x.eir) ^ t
```

The engine calculates the same factors in a different way. It takes a starting value and multiplies it by 1 / (1 + EIR) each year. The original engine started from 1, so first-year losses were not discounted at all:

```lean
discountFrom (1 / (1 + eir)) 1 years                   -- original engine (wrong)
discountFrom (1 / (1 + eir)) (1 / (1 + eir)) years     -- corrected engine
```

With an EIR of 5%, the original engine used factors of 1.0000 and 0.9524 for the first two years instead of 0.9524 and 0.9070. For the corrected engine, Lean confirms that the factors are right for any loan `x` and any number of years `T`:

```lean
theorem discountCurve_correct (x : Loan) (T : ℕ) :
    discountCurve x.eir T = yearly T (Spec.discount x)
```

Every part of the engine was checked in this way. The final theorem covers the whole calculation:

```lean
theorem fixedECL_eq_specifiedECL : ∀ x, Valid x → fixedECL x = specifiedECL x
```

In words: for every loan with valid inputs, the ECL calculated by the corrected engine (`fixedECL`) equals the ECL defined by the specification (`specifiedECL`). Inputs are valid if they fall within the ranges set by the methodology. For example, PDs must be between 0% and 100%, and scenario weights must add up to 100%.

## The validation process

![The validation process in eight steps, from the written methodology to the portfolio reconciliation](docs/images/method.svg)

1. **Write the methodology.** The ECL formulas, assumptions and permitted input ranges are set out in a document.
2. **Write the same rules in Lean.** The formulas become mathematical definitions. Together they form the specification, which defines the correct ECL.
3. **Build the engine.** This is the code that calculates ECL. It is structured like a typical ECL program, with loops and running totals.
4. **Compare the engine with the specification.** We take one part of the calculation at a time and try to prove that both give the same result.
5. **Find a counterexample.** Where they differ, we look for a loan that demonstrates the error. For example, a loan of 100,000 with a PD of 100%, an LGD of 45% and an EIR of 0% should have an ECL of 45,000, but the original engine returned zero.
6. **Correct the engine** and repeat the comparison.
7. **Prove it for every loan.** Once every part agrees, we prove that the engine as a whole matches the specification.
8. **Reconcile a portfolio.** As a final cross-check, we run the engine on 150 synthetic loans and compare each result with the specification. A separate Python calculation confirms the specified amounts.

The methodology and the specification were finalised before the engine was written, so they could not be adjusted to match the code.

## Results

We checked 26 properties of each engine, such as "the discount factor is correct" and "ECL is never negative".

| | Original engine | Corrected engine |
|---|---|---|
| Properties proved in Lean | 19 of 26 | **26 of 26** |
| Loans whose ECL matches exactly | 6 of 150 | **150 of 150** |

These are the three errors and their effect on total ECL:

| Error | What the original engine did wrong | Effect on ECL |
|---|---|---|
| Marginal PD | Multiplied the conditional PD by the survival probability at the end of the year instead of the start | -5.82% |
| Discounting | Discounted each loss by one year too few | +4.77% |
| Scenario weighting | Calculated ECL once from probability-weighted inputs, instead of calculating ECL for each scenario and probability-weighting the results | -3.57% |
| **All three together** | | **-3.98%** |

The first three percentages show each error on its own. All four cover the 124 standard loans in the test portfolio; the other 26 are edge cases, such as zero exposure or a very high PD.

The errors interact and partly offset each other, which makes them hard to spot. With all three present, 96 of all 150 loans were still within 5% of the correct ECL.

## Limitations

- Lean proves that the engine matches the specification. Whether the specification reflects the written methodology, and whether that methodology is appropriate under IFRS 9, still needs expert review.
- The proof says nothing about the quality of the inputs. PDs, LGDs, scenarios and loan data are taken as given.
- The proof applies only to the Lean code in this repository. An engine written in SAS, SQL or Python would have to be verified separately.
- This is a demonstration. The loans are synthetic, and the methodology is simplified: it calculates lifetime ECL over a two-year horizon and does not include staging.
- AI agents both wrote and validated the engine, so the validation is not fully independent.

## Running the checks

You need Linux, or Windows with [WSL](https://learn.microsoft.com/windows/wsl/install), as well as `git`, `curl`, Python 3 and about 15 GB of free disk space.

```bash
# Install elan, the Lean version manager
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y

# Download this repository
git clone https://github.com/at621/formal_verification_risk_models.git
cd formal_verification_risk_models

# Download Lean and Mathlib, its mathematics library (only needed once)
bash tools/setup_wsl.sh

# Check all proofs and recalculate the portfolio (about 2 minutes)
bash tools/verify_all.sh
```

If all checks pass, the last line of the output is `OVERALL: ALL CHECKS PASSED`. You can ignore the warnings about Lean's module system.

## Repository structure

The step numbers refer to the diagram above.

```text
lean/                            All Lean code
  Specification.lean               Step 2: the methodology as mathematical definitions
  Implementation_Buggy.lean        Step 3: the original engine, including the three errors
  Verification.lean                Step 4: comparison of the original engine with the specification
  EngineCounterexamples.lean       Step 5: loans that the original engine gets wrong
  Implementation_Fixed.lean        Step 6: the corrected engine
  Verification_Fixed.lean          Step 7: proof that the corrected engine matches the specification
  TestCases.lean                   Step 8: portfolio reconciliation
  AxiomAudit.lean                  Check that no proof relies on an unproved assumption
docs/                            Methodology (step 1), validation report, list of planted errors
data/                            Synthetic loans and the ECL calculated by both engines
logs/                            Output from Lean and the check scripts
evidence/                        The validating agent's original files, unedited
tools/                           Setup and check scripts, and the Python calculation
```

To explore the Lean code, start with [Specification.lean](lean/Specification.lean) and [Verification_Fixed.lean](lean/Verification_Fixed.lean). The [validation report](docs/VALIDATION_REPORT.md) describes the errors in detail, and the [methodology](docs/METHODOLOGY.md) sets out the ECL formulas.

## Licence

[MIT](LICENSE)
