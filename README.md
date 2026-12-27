# Verifying a simplified IFRS 9 ECL engine with Lean

How can a model validator tell whether a credit loss engine follows the methodology for every loan, including loans outside the test portfolio?

We built a two-year lifetime expected credit loss (ECL) engine and deliberately introduced three calculation errors. We asked a separate AI agent to validate it. The agent knew there were errors but had no information about their number or location. It found all three.

After correcting the engine, we used [Lean](https://lean-lang.org/) to **prove that the engine returns the ECL defined by the formal specification for every valid loan**. The proof covers the implementation. Experts still need to assess the methodology and its interpretation of IFRS 9.

[Validation report](docs/VALIDATION_REPORT.md) · [Methodology](docs/METHODOLOGY.md) · [Lean specification](lean/Specification.lean) · [Final proof](lean/Verification_Fixed.lean) · [Run the checks](#run-the-checks)

## Key results

| Check | Original engine | Corrected engine |
| --- | ---: | ---: |
| Properties proved in Lean | 19 of 26 | 26 of 26 |
| Synthetic loans with an exact ECL match | 6 of 150 | 150 of 150 |
| Agreement with the specification for every valid loan | Disproved by counterexample | Proved |

The original engine matched the specification exactly on **6 of 150 loans**, yet **96 of 150** were within 5% of the specified ECL. The three errors partly offset one another. Across the 124 standard loans, they reduced total ECL by 3.98%.

The portfolio comparison measures the impact on these particular loans. The proof rules out a discrepancy for *any* valid loan in the corrected engine, including loans we never tested.

## How a loss of 45,000 became zero

Consider a loan with an exposure of 100,000, a first-year probability of default (PD) of 100%, a loss given default (LGD) of 45% and an effective interest rate (EIR) of 0%. For simplicity, use the same inputs in every scenario.

To find the probability of default during a particular year, multiply the probability of reaching that year without default by the conditional PD for the year. The original engine used the survival probability one year too late.

| Calculation | Survival probability used | First-year default probability | ECL |
| --- | ---: | ---: | ---: |
| Specification | Start of year, 100% | 100% × 100% = 100% | 45,000 |
| Original engine | End of year, 0% | 0% × 100% = 0% | 0 |

By year-end, the probability of survival has already fallen to zero. Multiplying by that zero wipes out the very default the engine should count. The specified loss is 100,000 × 100% × 45% = **45,000**.

A single valid loan like this is enough to disprove a claim of agreement for every loan. See the [counterexamples checked by Lean](lean/EngineCounterexamples.lean).

## How the three errors affected ECL

The portfolio contains **124 standard loans and 26 edge cases**. The table measures the change in total ECL relative to the specification for the 124 standard loans only. Each of the first three rows isolates one error.

| Error | What the original engine did | Change in total ECL |
| --- | --- | ---: |
| Marginal PD | Multiplied conditional PD by year-end survival. The calculation requires survival to the start of the year. | −5.82% |
| Discounting | Treated the first year's loss as due today, shifting every discount factor by one year. | +4.77% |
| Scenario weighting | Averaged the inputs before calculating ECL. The methodology calls for calculating each scenario's ECL first, then weighting the results. | −3.57% |
| **All three together** | **Original engine compared with the specification** | **−3.98%** |

The combined effect comes from running the original engine with all three errors present. Adding the individual percentages would miss the interactions between the errors.

## What Lean checks

Lean is a programming language and proof assistant. We used it to write the mathematical rules, implement the engine and check proofs that connect the two.

### Why the first discount factor matters

The methodology discounts a loss in year *t* by the factor $1/(1+\mathrm{EIR})^t$. The [specification](lean/Specification.lean) expresses the rule directly.

```lean
def discount (x : Loan) (t : ℕ) : ℚ := 1 / (1 + x.eir) ^ t
```

The engine builds the factors one year at a time. It multiplies each factor by the same one-year discount factor to obtain the next. The original engine started at 1. The correction was to start at the one-year discount factor, about 0.9524 at a 5% EIR.

| Year of loss | Original engine | Corrected engine | Specification |
| --- | ---: | ---: | ---: |
| 1 | 1.0000 | 0.9524 | 0.9524 |
| 2 | 0.9524 | 0.9070 | 0.9070 |

The table rounds the factors to four decimal places. Lean uses exact rational numbers (`ℚ`) for this calculation. The proof establishes that the corrected sequence agrees with the formula for any loan and any number of years.

```lean
theorem discountCurve_correct (x : Loan) (T : ℕ) :
    discountCurve x.eir T = yearly T (Spec.discount x)
```

### The full calculation

The [final proof](lean/Verification_Fixed.lean) combines the results for each component into a single theorem about ECL.

```lean
theorem fixedECL_eq_specifiedECL : ∀ x, Valid x → fixedECL x = specifiedECL x
```

Read `∀ x` as “for every loan”. The condition `Valid x` restricts the claim to the inputs allowed by the [specification](lean/Specification.lean). For example, probabilities must lie between 0% and 100%, and scenario weights must sum to 100%. For every such loan, the corrected engine and the specification return exactly the same ECL.

## How we validated the engine

![Eight validation steps from the written methodology through the proof and portfolio reconciliation](docs/images/method.svg)

1. **Write the [methodology](docs/METHODOLOGY.md).** Set out the formulas, assumptions and permitted inputs.
2. **Formalise the [specification](lean/Specification.lean).** We completed both the methodology and its translation into Lean before writing the engine.
3. **Build the [original engine](lean/Implementation_Buggy.lean).** Implement the calculation with loops and running totals, including the three deliberate errors.
4. **[Check the properties](lean/Verification.lean).** Compare each part of the engine with the specification.
5. **Find [counterexamples](lean/EngineCounterexamples.lean).** A failed proof attempt alone cannot establish that a calculation is wrong. A verified counterexample can.
6. **[Correct the engine](lean/Implementation_Fixed.lean).** Fix the three errors and repeat the comparison against the same specification.
7. **[Prove agreement for every valid loan](lean/Verification_Fixed.lean).** The [axiom audit](lean/AxiomAudit.lean) checks which assumptions the proofs depend on.
8. **[Reconcile the portfolio](lean/TestCases.lean).** Compare all 150 synthetic loans, including cases with zero exposure or very high PD. A [separate Python calculation](tools/) cross-checks the specified amounts.

### The roles of AI and Lean

One AI agent wrote the engine. A separate agent investigated discrepancies. Lean's kernel checked the proofs. The [validating agent's original files](evidence/) document its work. Both agents could share the same misunderstanding of a rule, so the review is only partly independent.

## Scope and limitations

- **Methodology.** Experts must assess whether the formal specification captures the written rules and whether those rules are appropriate under IFRS 9. This demonstration uses a two-year lifetime horizon and omits staging.
- **Inputs.** An input can satisfy the mathematical conditions and still be a poor estimate. The proof does not assess PD or LGD calibration, scenario plausibility or data quality.
- **Implementation.** The result covers the Lean engine in this repository. A production implementation in another language would need its own verification.

## Run the checks

Use Linux or Windows with [WSL](https://learn.microsoft.com/windows/wsl/install). You will need Git, curl, Python 3 and about 15 GB of free disk space.

### First-time setup

Install `elan`, the Lean version manager, if you do not already have it.

```bash
curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"
```

Clone the repository and download the Lean toolchain and Mathlib.

```bash
git clone https://github.com/at621/formal_verification_risk_models.git
cd formal_verification_risk_models
bash tools/setup_wsl.sh
```

### Verify the proofs and recalculate the portfolio

Run this command from the repository root. After setup, the checks take about two minutes.

```bash
bash tools/verify_all.sh
```

A successful run ends with the following line.

```text
OVERALL: ALL CHECKS PASSED
```

You can also inspect the [recorded output](logs/) and [portfolio data](data/) without installing Lean.

## Licence

[MIT](LICENSE)
