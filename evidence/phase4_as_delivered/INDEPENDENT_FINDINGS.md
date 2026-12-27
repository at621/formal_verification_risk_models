# Independent validation findings: lifetime ECL engine

| | |
|---|---|
| Component reviewed | `Implementation_Buggy.lean`, function `implementedECL` and everything it calls |
| Reference | `METHODOLOGY.md` v1.0 and `Specification.lean`, both used unchanged |
| Evidence | `Counterexamples.lean`, `Verification.lean`, build log `logs/verification_phase4.log` |
| Tool | Lean 4.37.1 with Mathlib, exact rational arithmetic |

## Conclusion

**The engine does not implement the approved methodology and should not be used.** Three of its components are wrong. Each one breaks an explicit rule of the methodology:

| Finding | Component | Rule | Error | Effect of this error alone |
|---|---|---|---|---|
| IVF-1 | `marginalCurve` | REQ-007 | Uses survival at the end of the year instead of the start | Never overstates ECL. A certain default gives zero |
| IVF-2 | `discountCurve` | REQ-008 | Discounts every loss for one year too few | Overstates ECL by exactly the EIR |
| IVF-3 | `probabilityWeight` | REQ-011 | Averages the scenario multipliers instead of the scenario ECLs | Can go either way |

There is no fourth calculation error for admissible inputs. With the three proposed corrections and no other change, the engine is proved equal to the specification for every admissible loan (`corrected_engine_correct`). Correcting only two of them is not enough (`all_three_corrections_needed`).

**The errors hide each other.** On the methodology's own Example A they amount to -2.95%, +5.00% and -2.39%, but the combined result is only 0.30% too low. A comparison with a 1% tolerance would have passed. On Example B the same engine is 67.97% too low.

In this document "difference" means implemented minus specified. Theorem names without a prefix are in `Counterexamples.lean` or `Verification.lean`.

---

## IVF-1: Marginal PD uses survival at the end of the year

| | |
|---|---|
| Violated requirement | REQ-007. As a consequence also the sum rule for marginal PDs in REQ-015 |
| Function | `marginalCurve`, line 33: `List.zipWith (· * ·) (survivalCurve 1 hazards) hazards` |
| Severity | **High** |

**Business explanation.** A borrower can default in year 2 only if it was still performing at the *start* of year 2. The engine requires it to have survived year 2 as well, and then lets it default in that year. Part of the default probability disappears.

**Mathematical root cause.** The engine calculates $S_t \cdot h_t$ instead of $S_{t-1} \cdot h_t$. Every marginal PD is therefore the correct one multiplied by $(1 - h_t)$ (`marginalCurve_factor`). `survivalCurve` itself is correct. The error is in how `marginalCurve` uses it.

**Counterexample at component level.** Conditional PDs of 10% and 20% are given directly. Specified marginal PDs: 10% and 18%. Implemented: 9% and 14.4%. They add up to 23.4%, although the probability of default over two years is 28%.

**Counterexamples at engine level.** Both use EIR 0% and two scenarios with multipliers of 1, which switches off IVF-2 and IVF-3. Correcting this component alone gives the specified ECL.

| Loan | Inputs | Expected ECL | Implemented ECL | Difference | Relative |
|---|---|---|---|---|---|
| `loanMarginal` | EAD 100,000 in both years, PD 10% then 20%, LGD 50% | 14,000 | 11,700 | -2,300 | -16.43% |
| `loanCertainDefault` | EAD 100,000 in both years, PD 100%, LGD 45% | 45,000 | 0 | -45,000 | -100% |

**Lean theorems.** Component: `marginal_component_wrong`, `marginal_component_sum`, `marginalCurve_not_correct`. Engine: `loanMarginal_valid`, `_specified`, `_implemented`, `_ne`, `_attribution`, and the same five for `loanCertainDefault`. General: `marginalCurve_factor`, `marginal_error_effect`, `certain_default_gives_zero`.

**Proposed correction.** Start the survival list with 1:

```lean
List.zipWith (· * ·) (1 :: survivalCurve 1 hazards) hazards
```

**Reason for the severity.** Taken alone, the error can never overstate ECL (`marginal_error_effect`), so it is a one-sided bias towards too little provision. It grows with PD, so it is worst for the weakest borrowers. If default in year 1 is certain at the averaged multipliers, the ECL is zero whatever the exposure (`certain_default_gives_zero`). On Example B this error alone removes 73.37% of the ECL.

---

## IVF-2: Discounting starts one year too late

| | |
|---|---|
| Violated requirement | REQ-008, and section 4: "A first-year loss is discounted for one year" |
| Function | `discountCurve`, line 42: `discountFrom (1 / (1 + eir)) 1 years` |
| Severity | **High** |

**Business explanation.** Losses are placed at year end, so a first-year loss must be discounted for one year. The engine does not discount it at all, and discounts a second-year loss for one year instead of two.

**Mathematical root cause.** The running factor starts at 1 instead of $1/(1+r)$. Entry $t$ is $DF_{t-1}$ instead of $DF_t$ (`discountCurve_actual`). Each factor is therefore too high by exactly $(1+r)$ (`discount_factor_overstated`).

**Counterexample at component level.** EIR 5%, two years. Specified factors: 20/21 and 400/441. Implemented: 1 and 20/21.

**Counterexamples at engine level.**

| Loan | Inputs | Expected ECL | Implemented ECL | Difference | Relative |
|---|---|---|---|---|---|
| `loanDiscount` | EIR 5%, EAD 210,000 then 112,500, PD 2%, LGD 50%, two scenarios with multipliers of 1 | 3,000 | 3,087 | +87 | +2.90% |
| `loanDiscountOnly` | EIR 5%, EAD 105,000 then 55,125, PD 10%, LGD 80%, LGD multipliers 1 and 1.5 with weight 50% each | 13,050 | 13,702.50 | +652.50 | +5.00% |

- `loanDiscount` is the simple case, but it also contains IVF-1. The discount error alone gives 3,150 (+5%), the marginal PD error alone 2,940 (-2%).
- In `loanDiscountOnly` IVF-1 and IVF-3 cancel exactly. The whole difference comes from discounting: correcting this component alone gives 13,050.

IVF-1 cannot simply be switched off here. Whenever it has no effect on the implemented ECL, that ECL is zero and the discount factors do not matter. This is proved for all admissible loans (`discount_error_not_isolable`).

**Lean theorems.** Component: `discount_component_wrong`, `discountCurve_not_correct`. Engine: `loanDiscount_valid`, `_specified`, `_implemented`, `_ne`, `_attribution`, the same five for `loanDiscountOnly`, and `loanDiscount_only_discount_ne`. General: `discountCurve_actual`, `discount_factor_overstated`, `discount_error_effect`.

**Proposed correction.** Start with the first-year factor:

```lean
discountFrom (1 / (1 + eir)) (1 / (1 + eir)) years
```

**Reason for the severity.** The size is predictable: alone, the error multiplies the ECL of every admissible loan by exactly $(1+r)$ (`discount_error_effect`). It is a systematic bias on every loan with a positive EIR and a positive ECL. Being conservative does not excuse it, because the methodology requires an unbiased amount. It also offsets, and so hides, the understatement from IVF-1.

---

## IVF-3: Scenario multipliers are averaged instead of scenario ECLs

| | |
|---|---|
| Violated requirement | REQ-011: weights are applied to the scenario ECLs, "after each scenario has been calculated in full" |
| Function | `probabilityWeight`, line 60: `loss ⟨1, weightedAverage Scenario.pdMult ss, weightedAverage Scenario.lgdMult ss⟩` |
| Severity | **High** |

**Business explanation.** The engine builds one artificial average scenario and calculates a single ECL for it. The scenarios themselves are never calculated. In a downturn PD and LGD usually rise together, and that joint effect is lost.

**Mathematical root cause.** ECL is not linear in the multipliers, so the ECL of the average is not the average of the ECLs. There are three sources: the product of PD and LGD multipliers, the caps at 100%, and the survival effect. The helper `weightedAverage` is correct (`weightedAverage_correct`), but it is applied to the wrong quantity.

**Counterexample at component level.** The component receives the exact *specified* scenario ECLs of `loanScenario` and still returns 3,689.472 instead of 4,032.6144.

**Counterexamples at engine level.** Both use EIR 1/24 (about 4.17%), EAD 100,000 and PD 4% in both years, and two scenarios with weight 50% each.

| Loan | Other inputs | Expected ECL | Implemented ECL | Difference | Relative |
|---|---|---|---|---|---|
| `loanScenario` | LGD 50%. Benign: PD x0.5, LGD x0.8. Adverse: PD x1.5, LGD x1.2 | 4,032.6144 | 3,689.4720 | -343.1424 | -8.51% |
| `loanCap` | LGD 60%. PD multipliers 1. LGD multipliers 1 and 2, so the cap applies in the second scenario | 5,903.1552 | 6,641.0496 | +737.8944 | +12.50% |

The unusual EIR is deliberate. With PD 4% it makes IVF-1 and IVF-2 cancel exactly in the implemented figure, because (1 - 4%) x (1 + 1/24) = 1. Correcting those two components changes neither implemented figure. For `loanCap`, correcting the weighting alone gives the specified ECL.

**Lean theorems.** Component: `weighting_component_wrong`, `probabilityWeight_not_correct`, `weighting_component_overstates_exampleC`. Engine: `loanScenario_valid`, `_specified`, `_implemented`, `_ne`, `_attribution`, and the same five for `loanCap`.

**Proposed correction.** Average the losses:

```lean
weightedAverage loss ss
```

**Reason for the severity.** The engine does not evaluate a range of possible outcomes, which is the purpose of REQ-011 and of IFRS 9 5.5.17(a) as paraphrased in the methodology. The error has no fixed sign: -2.39% on Example A, +23.10% on Example B, +1.25% on Example C, each measured with the other two errors corrected. It cannot be repaired with a flat adjustment.

---

## Interactions between the errors

**Effect on the methodology's worked examples** (`workedA_effects`, `workedB_effects`, `workedC_effects`, `worked_reported`, `quoted_percentages`):

| Example | Specified (reported) | Implemented (reported) | IVF-1 alone | IVF-2 alone | IVF-3 alone | All three |
|---|---|---|---|---|---|---|
| A | 20,496.69 | 20,435.91 | -2.95% | +5.00% | -2.39% | **-0.30%** |
| B | 69,388.43 | 22,226.40 | -73.37% | +10.00% | +23.10% | **-67.97%** |
| C | 2,000.00 | 1,530.00 | -26.75% | 0.00% | +1.25% | **-23.50%** |
| D (portfolio) | 91,885.12 | 44,192.31 | | | | **-51.90%** |

- **Exact cancellation of IVF-1 and IVF-2.** Whenever $(1 - h_t)(1 + r) = 1$ in every year, the scenario result is exactly right although both components are wrong (`marginal_and_discount_errors_cancel`). For `loanCancel` (EIR 1/24, PD 4%, LGD 50%, EAD 100,000, multipliers of 1) the engine returns the correct 3,689.472 (`loanCancel_agrees`). Correcting only one of the two would make this loan wrong.
- **Exact cancellation of IVF-1 and IVF-3** occurs for `loanDiscountOnly`.
- **Offsetting in a portfolio.** `loanMarginal` (-2,300) and `loanDiscount` (+87) together give 14,787 instead of 17,000, a difference of -2,213 or -13.02%.
- **Consequence.** The three corrections should be released together. Agreement on single loans or totals is not evidence of correctness.

---

## Property table

"All inputs" means that no admissibility condition is needed.

### Components

| Property | REQ | Holds for | Status | Theorem |
|---|---|---|---|---|
| Conditional PD curve equals specification | REQ-004 | All inputs | PROVED | `hazardCurve_correct` |
| LGD curve equals specification | REQ-005 | All inputs | PROVED | `lgdCurve_correct` |
| Cap: 100% when exceeded, otherwise unchanged | REQ-004, REQ-005 | All inputs | PROVED | `stress_cap`, `stress_eq` |
| Survival curve equals specification, given correct conditional PDs | REQ-006 | All inputs | PROVED | `survivalCurve_correct` |
| Marginal PD curve equals specification, given correct conditional PDs | REQ-007 | | DISPROVED BY COUNTEREXAMPLE | `marginalCurve_not_correct` |
| Discount curve equals specification | REQ-008 | | DISPROVED BY COUNTEREXAMPLE | `discountCurve_not_correct` |
| Discount curve equals specification when EIR is 0 | REQ-008 | EIR = 0 | PROVED | `discountCurve_correct_at_zero_eir` |
| Yearly loss accumulation equals scenario ECL, given correct curves | REQ-009, REQ-010 | All inputs | PROVED | `lossLoop_correct`, `lossLoop_adds_up` |
| Complete scenario calculation equals scenario ECL | REQ-010 | | DISPROVED BY COUNTEREXAMPLE | `scenarioLoss_not_correct` |
| Helper `weightedAverage` is a correct weighted average | REQ-011 | Weights sum to 1 | PROVED | `weightedAverage_correct` |
| Scenario weighting equals specification, given correct scenario ECLs | REQ-011 | | DISPROVED BY COUNTEREXAMPLE | `probabilityWeight_not_correct` |
| Portfolio total adds up the engine's own loan results, each once | REQ-012 | All inputs | PROVED | `portfolio_adds_up` |
| Portfolio total is right if every loan result is right | REQ-012 | All inputs | PROVED | `portfolio_correct_if_loans_correct` |
| Portfolio total equals the specified portfolio ECL | REQ-012 | | DISPROVED BY COUNTEREXAMPLE | `portfolio_not_correct` |
| No intermediate rounding (exact closed form of the result) | REQ-013 | All inputs | PROVED | `implementedECL_closed_form` |
| Report rounding equals specification | REQ-014 | All inputs, including negative | PROVED | `report_correct` |
| Reported portfolio total rounds the sum of unrounded loan results | REQ-014 | All inputs | PROVED | `report_portfolio_rounds_once` |

### Engine properties, as defined in `Specification.lean`

| Property | REQ | Status | Theorem |
|---|---|---|---|
| `CorrectECL` | REQ-011 | DISPROVED BY COUNTEREXAMPLE | `implementedECL_not_correct` |
| `NonNegativeECL` | REQ-015 | PROVED | `implementedECL_nonneg` |
| `ZeroEAD` | REQ-016 | PROVED | `implementedECL_zeroEAD` |
| `ZeroLGD` | REQ-016 | PROVED | `implementedECL_zeroLGD` |
| `ZeroPD` | REQ-016 | PROVED | `implementedECL_zeroPD` |

### Probability constraints on the engine's own curves (REQ-015)

They are proved for every admissible loan and every admissible scenario, including the averaged scenario that the engine really uses (`averageScenario_valid`).

| Property | Status | Theorem |
|---|---|---|
| Conditional PDs lie in [0, 1] | PROVED | `hazardCurve_in_unit` |
| LGDs lie in [0, 1] | PROVED | `lgdCurve_in_unit` |
| Survival probabilities lie in [0, 1] | PROVED | `survivalCurve_in_unit` |
| Marginal PDs lie in [0, 1] | PROVED | `marginalCurve_in_unit` |
| Discount factors lie in (0, 1] | PROVED | `discountCurve_in_unit` |
| Marginal PDs add up to 1 minus final survival | DISPROVED BY COUNTEREXAMPLE | `marginalCurve_sum_not_correct` |

### Other checks

| Property | Status | Theorem or reason |
|---|---|---|
| A scenario with weight 0 has no effect | PROVED | `zero_weight_no_effect` |
| If EAD is 0 in year 2, only year 1 contributes | PROVED | `repaid_only_year_one` |
| Engine with all three corrections satisfies `CorrectECL` | PROVED | `corrected_engine_correct` |
| Each of the three corrections is needed | PROVED | `all_three_corrections_needed` |
| Worked examples A to D are reproduced by the specification | PROVED | `Examples.exampleA_ecl`, `exampleB_ecl`, `exampleC_ecl`, `exampleD_portfolio`, `examples_reported` |
| Yearly losses of A and scenario ECLs of B and C match the methodology's tables | PROVED | `methodology_tables` |
| Inadmissible input is rejected (REQ-001 to REQ-003) | NOT EXECUTED | No formal property exists, see OBS-1 |
| Frozen files match the recorded freeze hashes | NOT EXECUTED | `logs/freeze_hashes.txt` was not supplied. The hashes of the files used are in the build log |

No property is UNVERIFIED. Every attempted proof was completed.

---

## Observations on methodology, specification and engine design

These are not calculation errors.

**OBS-1: Inadmissible input is not rejected.** The methodology requires rejection before calculation (REQ-001 to REQ-003, section 6 step 1). The specification only treats admissibility as an assumption, and the engine returns a number for any input. Example: `loanMarginal` with weights that add up to only 80% still gives 11,700 (`invalid_input_gets_a_result`). `weightedAverage` divides by the total weight and so hides the wrong weights. Clarify who performs the check, and add it to the specification.

**OBS-2: The formal safety properties are weak.** The engine passes non-negativity, all three zero conditions and all range checks, although three components are wrong. Of the REQ-015 rules, only the sum rule for marginal PDs reveals an error. The specification proves that rule for its own functions but does not state it as a requirement on an engine. Add it, together with "the first discount factor is $1/(1+r)$".

**OBS-3: The worked examples do not test the rounding order.** In Example D, rounding the sum and adding up the rounded amounts give the same 91,885.12 (`exampleD_does_not_test_rounding_order`). The engine also has no function for the reported portfolio total, so the caller must apply `report` to the unrounded sum.

**OBS-4: Duplicate loans cannot be detected.** REQ-012 says that each loan is counted exactly once. Loans carry no identifier, so neither the specification nor the engine can notice a loan that is supplied twice.

**OBS-5: The scenario rule can be met in form only.** REQ-003 accepts two identical scenarios, or one with weight 1 and another with weight 0. Some counterexamples here use identical scenarios on purpose, to isolate an error. They are admissible under the methodology as written, but a real scenario set should differ between scenarios.

**OBS-6: Year 0 and missing years.** The specification's `period` function returns year 1 for $t = 0$ and a period of zeros for years beyond the horizon. This has no effect on admissible loans, because sums run from year 1 to the horizon.

I found no point at which the specification's calculation formulas differ from REQ-004 to REQ-012 and REQ-014. The three rules that the engine breaks are stated clearly in the methodology.

---

## Evidence and limits

- **Axioms.** All 129 theorems audited with `#print axioms` depend only on `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no `sorry`, no `native_decide` and no added axiom.
- **Scope.** The proofs cover the Lean source of the engine. Upstream data, parameter calibration and any transfer of the engine to another language are not covered.
- **Rebuilding.** Run `verify.sh`, not `lake build Verification`. Mathlib has its own library called `Counterexamples`, and Lake pulls it in as soon as a file imports `Counterexamples`; the build then fails although both files are correct. `verify.sh` calls `lean` directly on both files. Any other project that uses this file name together with Mathlib has the same problem.
