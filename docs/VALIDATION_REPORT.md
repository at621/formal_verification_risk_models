# Model validation report: lifetime ECL calculation engine

| | |
|---|---|
| Subject | Executable ECL engine, original and corrected versions |
| Reference | [`METHODOLOGY.md`](METHODOLOGY.md) v1.0 and [`Specification.lean`](../lean/Specification.lean), both frozen before the engine was written |
| Date | 27 December 2026 |
| Tool | Lean 4.37.1 with Mathlib v4.37.1 |
| Status | Demonstration on synthetic data. Not an approval of any production model |

In this report "difference" means implemented minus specified ECL. Amounts have no currency because all data are synthetic. File paths start at the top folder of the repo. Lean files named without a path are in `lean/`.

## 1. Executive summary

**Conclusion.** The original engine does not implement the methodology and should not be used. The corrected engine is mathematically proved to give the specified ECL for every admissible loan.

| | Result |
|---|---|
| Objective | Test whether formal verification can find and rule out implementation errors in an ECL engine |
| Scope | Lifetime ECL over two years: PD, LGD, survival, discounting, scenario weighting, portfolio total, rounding |
| Errors introduced on purpose | 3 |
| Errors identified by the independent validator | 3, with no false findings |
| Properties checked | 26 |
| Original engine | 19 proved, 7 disproved by counterexample |
| Corrected engine | 26 proved |
| Unfinished proofs | None |

**Financial impact on the synthetic portfolio**

| Loans | Specified ECL | Original engine | Difference | |
|---|---|---|---|---|
| 124 normal loans | 10,097,816.78 | 9,695,864.90 | -401,951.87 | **-3.98%** |
| All 150 loans | 53,211,705.69 | 21,514,948.16 | -31,696,757.53 | -59.57% |

The first line is the more meaningful one. The second is dominated by eight extreme loans that were added as stress cases and hold 80% of the specified ECL.

**The errors were hard to see.** They partly cancel each other. On the methodology's own Example A the original engine is only 0.30% too low, and 96 of the 150 loans are within 5% of the correct figure.

**Outstanding limitations.** The proof covers the Lean code against the written formulas. It does not show that the methodology, its parameters or its data are right (section 8). The engine does not itself reject inadmissible input (OBS-1).

## 2. Validation methodology

Three descriptions of the same calculation were compared:

1. **Methodology** ([`METHODOLOGY.md`](METHODOLOGY.md)): formulas in words and mathematics, with 16 numbered requirements.
2. **Formal specification** ([`Specification.lean`](../lean/Specification.lean)): the same formulas in Lean, written as sums and products over years.
3. **Implementation** ([`Implementation_Buggy.lean`](../lean/Implementation_Buggy.lean) and [`Implementation_Fixed.lean`](../lean/Implementation_Fixed.lean)): the engine that runs. It is built differently, with yearly curves, running values and loops.

Lean checks proofs mechanically. A completed proof of "implemented = specified" covers **every** admissible input. Where the two differ, the validator had to give a concrete, admissible loan and prove that the results differ. A failed proof attempt was never treated as evidence of an error.

**Three kinds of evidence are kept apart in this report:**

| Evidence | What it shows |
|---|---|
| Proof | The statement holds for all inputs that meet its conditions |
| Counterexample | The statement is false; one admissible input is enough |
| Numerical test | Something about the tested loans only |

**Independence.** The validation of the original engine was done by a separate AI agent in its own folder. It had the methodology, the specification and the engine, but not [`SEEDED_ERRORS.md`](SEEDED_ERRORS.md), and was not told how many errors there were. Its files are preserved unchanged in [`evidence/phase4_as_delivered/`](../evidence/phase4_as_delivered/). The limits of this independence are described in section 8.

**Integrity checks** ([`logs/verification.log`](../logs/verification.log)):

- Frozen files still match the hashes recorded when they were frozen.
- All 574 declarations in the project, including 272 theorems, rest only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, `admit`, `native_decide` or added axiom. A self-test confirms that the audit catches planted violations.
- Neither engine uses the specification's calculation functions, directly or indirectly.
- `leanchecker` replayed all proofs in a second pass.

## 3. Requirements traceability matrix

Status is given for the original engine, then the corrected one. Theorems for the original engine are in [`Verification.lean`](../lean/Verification.lean) and those for the corrected engine in [`Verification_Fixed.lean`](../lean/Verification_Fixed.lean). Where one name is shown, it exists in both.

| Requirement ID | Mathematical Rule | Implementation Function | Lean Theorem | Verification Status | Finding ID |
|---|---|---|---|---|---|
| REQ-001 | Two years of inputs per loan | `parseRow` (loader) | None; tested on every build | NOT EXECUTED | OBS-1 |
| REQ-002 | $EAD \ge 0$, PD and LGD in [0, 1], $r \ge 0$ | `parseRow` (loader) | None; tested on every build | NOT EXECUTED | OBS-1 |
| REQ-003 | At least two scenarios, weights sum to 1 | `parseRow` (loader) | None; tested on every build | NOT EXECUTED | OBS-1 |
| REQ-004 | $h = \min(1, \kappa \cdot PD)$ | `stress`, `hazardCurve` | `hazardCurve_correct` | PROVED / PROVED | |
| REQ-005 | $L = \min(1, \lambda \cdot LGD)$ | `stress`, `lgdCurve` | `lgdCurve_correct` | PROVED / PROVED | |
| REQ-006 | $S_t = \prod (1 - h_k)$ | `survivalCurve` | `survivalCurve_correct` | PROVED / PROVED | |
| REQ-007 | $m_t = S_{t-1} \cdot h_t$ | `marginalCurve` | `marginalCurve_not_correct` / `marginalCurve_correct` | DISPROVED BY COUNTEREXAMPLE / PROVED | IVF-1 |
| REQ-008 | $DF_t = 1/(1+r)^t$ | `discountCurve` | `discountCurve_not_correct` / `discountCurve_correct` | DISPROVED BY COUNTEREXAMPLE / PROVED | IVF-2 |
| REQ-009 | $EL_t = EAD_t \cdot L_t \cdot m_t \cdot DF_t$ | `lossLoop` | `lossLoop_correct` / `lossLoop_from` | PROVED / PROVED (given correct curves) | |
| REQ-010 | $ECL_s = \sum_t EL_{s,t}$ | `scenarioLoss` | `scenarioLoss_not_correct` / `scenarioLoss_correct` | DISPROVED BY COUNTEREXAMPLE / PROVED | IVF-1, IVF-2 |
| REQ-011 | $ECL = \sum_s w_s \cdot ECL_s$ | `probabilityWeight` | `probabilityWeight_not_correct` / `probabilityWeight_correct` | DISPROVED BY COUNTEREXAMPLE / PROVED | IVF-3 |
| REQ-012 | Portfolio is the sum over loans | `implementedPortfolioECL`, `fixedPortfolioECL` | `portfolio_not_correct` / `portfolio_correct` | DISPROVED BY COUNTEREXAMPLE / PROVED | Follows from IVF-1 to IVF-3; the summation itself is proved (`portfolio_adds_up`) |
| REQ-013 | No intermediate rounding | Whole engine | `implementedECL_closed_form` / `fixedECL_eq_specifiedECL` | PROVED / PROVED | |
| REQ-014 | Round half up to two decimals | `report` | `report_correct` | PROVED / PROVED | |
| REQ-015 | Range rules and $ECL \ge 0$ | All curves | `*_in_unit`, `implementedECL_nonneg` / `fixedECL_nonneg` | PROVED / PROVED | |
| REQ-015 | $\sum_t m_t = 1 - S_T$ | `marginalCurve` | `marginalCurve_sum_not_correct` / `marginalCurve_sum_correct` | DISPROVED BY COUNTEREXAMPLE / PROVED | IVF-1 |
| REQ-016 | Zero EAD, LGD or PD gives zero ECL | Whole engine | `implementedECL_zero*` / `fixedECL_zero*` | PROVED / PROVED | |

## 4. Detailed findings

All counterexample loans are proved admissible. "Effect alone" is measured with the other two errors corrected.

### IVF-1: Marginal PD uses survival at the end of the year

| | |
|---|---|
| Severity | **High.** Alone it can never overstate ECL, and it is worst for the weakest borrowers |
| Requirement | REQ-007, and the sum rule in REQ-015 |

**Business description.** To default in year 2, a borrower must still be performing at the *start* of year 2. The engine requires the borrower to have survived year 2 as well. Part of the default probability disappears. If default in year 1 is certain, ECL becomes zero.

**Mathematical description.** The engine calculates $S_t \cdot h_t$ instead of $S_{t-1} \cdot h_t$. Every marginal PD is too low by the factor $(1 - h_t)$.

**Root cause.** Two lists of equal length are multiplied position by position, without moving survival by one year.

| | Code (`marginalCurve`) |
|---|---|
| Original, line 33 | `List.zipWith (· * ·) (survivalCurve 1 hazards) hazards` |
| Corrected, line 35 | `List.zipWith (· * ·) (1 :: survivalCurve 1 hazards) hazards` |

**Numerical counterexamples.** EIR 0% and identical scenarios switch off the other two errors.

| Loan | Inputs | Expected | Implemented | Difference | Relative |
|---|---|---|---|---|---|
| `loanMarginal` | EAD 100,000 in both years, PD 10% then 20%, LGD 50% | 14,000 | 11,700 | -2,300 | -16.43% |
| `loanCertainDefault` | EAD 100,000 in both years, PD 100%, LGD 45% | 45,000 | 0 | -45,000 | -100% |

**Lean proof of the discrepancy.** `loanMarginal_valid`, `loanMarginal_ne`, `marginal_component_wrong`, `marginalCurve_not_correct`.

**Financial impact alone.** -587,253.48 (-5.82%) on normal loans, -37,816,800.48 (-71.07%) on all loans.

**Remediation.** Begin the survival list with 1. **Status after remediation:** PROVED (`marginalCurve_correct`).

### IVF-2: Discounting starts one year too late

| | |
|---|---|
| Severity | **High.** It affects every loan with a positive EIR and positive ECL, and hides IVF-1 |
| Requirement | REQ-008 |

**Business description.** Losses are placed at year end, so a first-year loss is discounted for one year. The engine does not discount it at all, and discounts a second-year loss for one year instead of two.

**Mathematical description.** The engine uses $DF_{t-1}$ instead of $DF_t$. Alone, this multiplies every ECL by exactly $(1 + r)$, which is proved for all admissible loans (`discount_error_effect`).

**Root cause.** The code counts years from 0, while the methodology counts from 1.

| | Code (`discountCurve`) |
|---|---|
| Original, line 42 | `discountFrom (1 / (1 + eir)) 1 years` |
| Corrected, line 45 | `discountFrom (1 / (1 + eir)) (1 / (1 + eir)) years` |

**Numerical counterexamples**

| Loan | Inputs | Expected | Implemented | Difference | Relative |
|---|---|---|---|---|---|
| `loanDiscountOnly` | EIR 5%, EAD 105,000 then 55,125, PD 10%, LGD 80%, LGD multipliers 1 and 1.5 | 13,050 | 13,702.50 | +652.50 | +5.00% |
| `loanDiscount` | EIR 5%, EAD 210,000 then 112,500, PD 2%, LGD 50%, identical scenarios | 3,000 | 3,087 | +87 | +2.90% |

In `loanDiscountOnly` the other two errors cancel exactly, so the whole difference is due to discounting. `loanDiscount` also contains IVF-1; the discount error alone gives 3,150. IVF-1 cannot simply be switched off for this purpose: whenever it has no effect, the implemented ECL is zero (`discount_error_not_isolable`).

**Lean proof of the discrepancy.** `loanDiscountOnly_valid`, `loanDiscountOnly_ne`, `discount_component_wrong`, `discountCurve_not_correct`.

**Financial impact alone.** +481,298.80 (+4.77%) on normal loans, +3,665,369.53 (+6.89%) on all loans.

**Remediation.** Start with the first-year factor. **Status after remediation:** PROVED (`discountCurve_correct`).

### IVF-3: Scenario multipliers are averaged instead of scenario ECLs

| | |
|---|---|
| Severity | **High.** The engine does not evaluate a range of outcomes, and the error has no fixed direction |
| Requirement | REQ-011. Related accounting requirement: IFRS 9 5.5.17(a) |

**Business description.** The engine builds one artificial average scenario and calculates a single ECL. In a downturn PD and LGD usually rise together, and that joint effect is lost.

**Mathematical description.** ECL is not linear in the multipliers, so the ECL of the average is not the average of the ECLs. The reasons are the product of PD and LGD, the caps at 100% and the survival effect.

**Root cause.** A shortcut that avoids calculating each scenario. It would be valid only if ECL were linear.

| | Code (`probabilityWeight`) |
|---|---|
| Original, line 60 | `loss ⟨1, weightedAverage Scenario.pdMult ss, weightedAverage Scenario.lgdMult ss⟩` |
| Corrected, line 64 | `weightedAverage loss ss` |

**Numerical counterexamples.** Both use EIR 1/24 (about 4.17%), PD 4%, EAD 100,000 and two equally likely scenarios. With these values IVF-1 and IVF-2 cancel exactly in the implemented figure.

| Loan | Other inputs | Expected | Implemented | Difference | Relative |
|---|---|---|---|---|---|
| `loanScenario` | LGD 50%, PD ×0.5 and ×1.5, LGD ×0.8 and ×1.2 | 4,032.61 | 3,689.47 | -343.14 | -8.51% |
| `loanCap` | LGD 60%, LGD ×1 and ×2, so the cap applies | 5,903.16 | 6,641.05 | +737.89 | +12.50% |

**Lean proof of the discrepancy.** `loanScenario_valid`, `loanScenario_ne`, `loanCap_ne`, `weighting_component_wrong`, `probabilityWeight_not_correct`.

**Financial impact alone.** -360,713.45 (-3.57%) on normal loans, +12,877,748.26 (+24.20%) on all loans.

**Remediation.** Weight the scenario results. **Status after remediation:** PROVED (`probabilityWeight_correct`).

### Release advice

**Release the three corrections together.** IVF-1 and IVF-2 cancel exactly whenever $(1 - h_t)(1 + r) = 1$ in every year (`marginal_and_discount_errors_cancel`). Correcting only one of them would make some loans worse. It is proved that any two corrections are not enough (`all_three_corrections_needed`).

### Observations

These are not calculation errors and are not counted as findings.

| ID | Observation | Recommendation |
|---|---|---|
| OBS-1 | The methodology requires inadmissible input to be rejected, but the engine returns a number for any input. Weights that sum to 80% are silently rescaled. Here the loader rejects such rows, which is tested but not proved | Put the check into the engine's entry point and into the specification |
| OBS-2 | Non-negativity, zero conditions and range checks all pass on the faulty engine. Only the marginal PD sum rule reveals an error | Make the sum rule a required property of every engine |
| OBS-3 | Worked example D gives the same result whether amounts are rounded before or after summing | Add an example that tells the two apart |
| OBS-4 | Loans have no identifier in the model, so a loan supplied twice is not detected | Check for duplicates in the data load |
| OBS-5 | Two identical scenarios, or a scenario with weight 0, satisfy REQ-003 | Consider requiring scenarios that really differ |

## 5. Formal verification results

| Property | Original Implementation | Corrected Implementation | Proof Status | Evidence |
|---|---|---|---|---|
| Conditional PD | Correct | Correct | PROVED / PROVED | `hazardCurve_correct` |
| LGD | Correct | Correct | PROVED / PROVED | `lgdCurve_correct` |
| Caps at 100% | Correct | Correct | PROVED / PROVED | `stress_cap` |
| Survival probability | Correct | Correct | PROVED / PROVED | `survivalCurve_correct` |
| Marginal PD | **Wrong** | Correct | DISPROVED BY COUNTEREXAMPLE / PROVED | `marginalCurve_not_correct` / `marginalCurve_correct` |
| Discount factor | **Wrong** | Correct | DISPROVED BY COUNTEREXAMPLE / PROVED | `discountCurve_not_correct` / `discountCurve_correct` |
| Adding up yearly losses, given correct curves | Correct | Correct | PROVED / PROVED | `lossLoop_correct` / `lossLoop_from` |
| Scenario ECL | **Wrong** | Correct | DISPROVED BY COUNTEREXAMPLE / PROVED | `scenarioLoss_not_correct` / `scenarioLoss_correct` |
| Scenario weighting | **Wrong** | Correct | DISPROVED BY COUNTEREXAMPLE / PROVED | `probabilityWeight_not_correct` / `probabilityWeight_correct` |
| **Loan ECL equals specification** | **Wrong** | **Correct** | DISPROVED BY COUNTEREXAMPLE / PROVED | `implementedECL_not_correct` / `fixedECL_eq_specifiedECL` |
| Portfolio adds each loan result once | Correct | Correct | PROVED / PROVED | `portfolio_adds_up` / `portfolio_correct` |
| Portfolio ECL equals specification | **Wrong** | Correct | DISPROVED BY COUNTEREXAMPLE / PROVED | `portfolio_not_correct` / `portfolio_correct` |
| Report rounding | Correct | Correct | PROVED / PROVED | `report_correct` |
| Portfolio total is rounded once, after summing | Correct | Correct | PROVED / PROVED | `report_portfolio_rounds_once` / `reported_portfolio_correct` |
| ECL is never negative | Holds | Holds | PROVED / PROVED | `implementedECL_nonneg` / `fixedECL_nonneg` |
| Zero EAD gives zero ECL | Holds | Holds | PROVED / PROVED | `implementedECL_zeroEAD` / `fixedECL_zeroEAD` |
| Zero LGD gives zero ECL | Holds | Holds | PROVED / PROVED | `implementedECL_zeroLGD` / `fixedECL_zeroLGD` |
| Zero PD gives zero ECL | Holds | Holds | PROVED / PROVED | `implementedECL_zeroPD` / `fixedECL_zeroPD` |
| Conditional PD in [0, 1] | Holds | Holds | PROVED / PROVED | `hazardCurve_in_unit` |
| LGD in [0, 1] | Holds | Holds | PROVED / PROVED | `lgdCurve_in_unit` |
| Survival in [0, 1] | Holds | Holds | PROVED / PROVED | `survivalCurve_in_unit` |
| Marginal PD in [0, 1] | Holds | Holds | PROVED / PROVED | `marginalCurve_in_unit` |
| Discount factor above 0 and at most 1 | Holds | Holds | PROVED / PROVED | `discountCurve_in_unit` |
| Marginal PDs sum to 1 minus final survival | **Fails** | Holds | DISPROVED BY COUNTEREXAMPLE / PROVED | `marginalCurve_sum_not_correct` / `marginalCurve_sum_correct` |
| A scenario with weight 0 has no effect | Holds | Holds | PROVED / PROVED | `zero_weight_no_effect` |
| Loan repaid after year 1: only year 1 counts | Holds | Holds | PROVED / PROVED | `repaid_only_year_one` |
| Engine itself rejects inadmissible input | Not provided | Not provided | NOT EXECUTED | OBS-1 |

No property is UNVERIFIED. The main theorem, as confirmed by Lean:

```lean
theorem fixedECL_eq_specifiedECL : ∀ x, Valid x → fixedECL x = specifiedECL x
```

- It holds for any number of scenarios. A stronger version covers a horizon of any length (`fixedECL_correct_any_horizon`).
- The condition `Valid` is needed: without it the statement is proved false (`validity_is_needed`), because the engine rescales weights that do not sum to 1.

## 6. Financial reconciliation

The portfolio has 150 synthetic loans. The expected ECL of every loan was confirmed by a separate calculation in Python. Exact equality is required; there is no tolerance.

### Portfolio level

| Loans | Number | Specified | Original engine | Corrected engine | Exact matches, original | Exact matches, corrected |
|---|---|---|---|---|---|---|
| Normal | 124 | 10,097,816.78 | 9,695,864.90 | 10,097,816.78 | 0 | 124 |
| Boundary | 15 | 220,679.54 | 84,981.86 | 220,679.54 | 3 | 15 |
| Extreme | 8 | 42,737,597.52 | 11,578,489.55 | 42,737,597.52 | 0 | 8 |
| Compensating errors | 3 | 155,611.85 | 155,611.85 | 155,611.85 | 3 | 3 |
| **Total** | **150** | **53,211,705.69** | **21,514,948.16** | **53,211,705.69** | **6** | **150** |

The original engine overstates 35 loans and understates 109.

### Effect of each error

| Error | Normal loans | | All loans | |
|---|---|---|---|---|
| IVF-1 marginal PD, alone | -587,253.48 | -5.82% | -37,816,800.48 | -71.07% |
| IVF-2 discounting, alone | +481,298.80 | +4.77% | +3,665,369.53 | +6.89% |
| IVF-3 weighting, alone | -360,713.45 | -3.57% | +12,877,748.26 | +24.20% |
| **All three together** | **-401,951.87** | **-3.98%** | **-31,696,757.53** | **-59.57%** |

The separate effects do not add up to the combined one because the errors interact.

### Selected loans

| Loan | Case | Expected | Original | Difference | Relative | Corrected |
|---|---|---|---|---|---|---|
| L0005 | Mortgage, closest normal loan | 4,993.06 | 4,998.21 | +5.15 | +0.10% | 4,993.06 |
| L0002 | Consumer, furthest normal loan | 4,893.36 | 4,132.44 | -760.91 | -15.55% | 4,893.36 |
| L0118 | Default certain | 52,258.81 | 0.00 | -52,258.81 | -100% | 52,258.81 |
| L0127 | No single scenario has a loss | 0.00 | 5,653.13 | +5,653.13 | n/a | 0.00 |
| L0135 | Very high PD, weight on the tail | 17,112,729.49 | 666,514.91 | -16,446,214.58 | -96.11% | 17,112,729.49 |
| L0137 | **Right answer from a wrong engine** | 4,929.37 | 4,929.37 | 0.00 | 0.00% | 4,929.37 |

### Why ordinary testing can miss these errors

- **Errors cancel.** Loan L0137 has EIR 2.4% and PD 2.34375%. The factor from IVF-2 is 1.024 and the factor from IVF-1 is 0.9765625; their product is exactly 1. The result is right although two components are wrong on this very loan.
- **Tolerances hide errors.** 96 of the 150 loans are within 5%, and 27 are within 1%.
- **Zero cases say little.** Loans with zero EAD, PD or LGD pass whatever the rest of the engine does.
- **Plausibility checks pass.** ECL is never negative and all probabilities stay between 0 and 1.

A test portfolio with exact comparison did reveal that something was wrong here. It could not show how many errors there were or where, nor that none remained after the fix. The proof does.

## 7. Seeded error reconciliation

[`SEEDED_ERRORS.md`](SEEDED_ERRORS.md) was written together with the engine and never given to the validator. The comparison below was made after the validator had delivered its findings.

| Seeded error | Function | Independent finding | Same root cause | Same correction |
|---|---|---|---|---|
| SE-1, discounting | `discountCurve` | IVF-2 | Yes | Yes |
| SE-2, marginal PD | `marginalCurve` | IVF-1 | Yes | Yes |
| SE-3, scenario weighting | `probabilityWeight` | IVF-3 | Yes | Yes |

| Measure | Result |
|---|---|
| True positives | 3 |
| False positives | 0 |
| Undetected errors | 0 |
| Detection rate | 100% (3 of 3) |

The absence of a fourth calculation error is proved, not assumed: with these three corrections and no other change, the engine equals the specification (`corrected_engine_correct`, `fixedECL_eq_specifiedECL`).

A detection rate based on three errors in a small engine should not be generalised to larger systems.

## 8. Limitations

**What Lean has established.** For every loan that satisfies `Valid`, the Lean function `fixedECL` returns exactly the value defined by `specifiedECL`, and the portfolio total and report rounding follow.

**What remains outside the proof**

| Area | Limitation |
|---|---|
| Correctness of the methodology | Not assessed. If a formula in the methodology is wrong, the proof confirms the wrong formula |
| Interpretation of IFRS 9 | A matter of accounting judgement. The methodology is illustrative and leaves out staging, 12-month ECL, collateral and prepayments |
| Statistical calibration | PD, LGD, multipliers and weights are taken as given |
| Data quality | Wrong but admissible data give a wrong ECL. Duplicate loans are not detected |
| Numerical precision | The proof covers exact fractions. An engine that uses floating-point numbers needs its own error analysis |
| Production integration | The proof covers this Lean code only. A version in SQL, SAS, Python or a vendor system would need its own link to the specification |
| Model risk assumptions | Year-end losses, constant multipliers and a two-year horizon are assumptions that need separate justification |
| Specification and written requirements | That `Specification.lean` says the same as `METHODOLOGY.md` was checked by reading and by the worked examples. It cannot be proved, because the methodology is written in ordinary language |

**Limits of this exercise**

- **Independence is partial.** The methodology, specification, engine and validation were all produced by AI agents based on the same underlying model, so shared blind spots are possible. The separation was by folder and instruction, not by technical access control.
- **The file name `Implementation_Buggy` revealed that errors existed**, but not how many or where.
- **Timing.** The test portfolio was prepared while the independent validation was running. Nothing was passed to the validator.
- **Program runs are not proofs.** Portfolio results come from running the Lean functions, which relies on Lean's interpreter as well as its proof checker. The expected values were therefore confirmed in Python.
- **Trust in the tool.** The results depend on the correctness of Lean's proof checker.

## 9. Final conclusion

**Formal verification is suitable for the calculation core of an IFRS 9 engine**, as an addition to existing validation and not a replacement. In this exercise it found all seeded errors, showed how each arose, and proved that none was left. Testing alone cannot do the last of these.

| Stage | Possible use |
|---|---|
| Model development | Write the approved formulas as a formal specification. This also exposes gaps in the documentation, such as OBS-1 |
| Implementation validation | Prove each component, then the whole engine. Demand a concrete counterexample for each finding |
| Change management | Rerun [`tools/verify_all.sh`](../tools/verify_all.sh) after every change. A change that breaks a requirement fails the build |

**Main conditions for use in practice**

1. The specification must be reviewed by people who did not write it. This is where an error would do the most harm.
2. Production code must be connected to the verified version, for example by using it as a reference calculator for exact comparison.
3. Data, calibration, accounting judgement and system integration need their existing controls.

**Recommended next steps**

1. Do not use the original engine. Release the three corrections together.
2. Resolve OBS-1 and OBS-2 before extending the scope.
3. Have a credit risk modeller and an accountant review `METHODOLOGY.md` against `Specification.lean`.
4. Try the approach on one real, limited component before deciding on wider use.
