/-
  Counterexamples.lean: independent validation, concrete disproofs.

  Every loan below is proved `Valid`. All figures are exact rationals evaluated by the Lean
  kernel (`decide +kernel`).
-/
import Specification
import Implementation_Buggy

namespace IFRS9.Counterexamples

open IFRS9.Buggy

/-! ## Attribution harness

`engine` is `implementedECL` with its three suspect components as parameters, so that one
component at a time can be exchanged for a corrected version. `engine_eq_implemented` shows
that nothing else was changed. -/

/-- Corrected marginal PD: multiply by survival at the START of the year. -/
def marginalFix (hazards : List ℚ) : List ℚ :=
  List.zipWith (· * ·) (1 :: survivalCurve 1 hazards) hazards

/-- Corrected discounting: the first factor is `1 / (1 + r)`, not 1. -/
def discountFix (eir : ℚ) (years : ℕ) : List ℚ :=
  discountFrom (1 / (1 + eir)) (1 / (1 + eir)) years

/-- Corrected weighting: average the scenario losses, not the multipliers. -/
def weightFix (loss : Scenario → ℚ) (ss : List Scenario) : ℚ := weightedAverage loss ss

/-- The implemented engine with exchangeable marginal PD, discount and weighting components. -/
def engine (marginal : List ℚ → List ℚ) (discount : ℚ → ℕ → List ℚ)
    (weighting : (Scenario → ℚ) → List Scenario → ℚ) (x : Loan) : ℚ :=
  weighting (fun s => lossLoop x.periods (lgdCurve s x.periods)
    (marginal (hazardCurve s x.periods)) (discount x.eir x.periods.length) 0) x.scenarios

theorem engine_eq_implemented :
    engine marginalCurve discountCurve probabilityWeight = implementedECL := rfl

/-- Two scenarios without any stress. They neutralise the scenario weighting error. -/
def unstressed : List Scenario := [⟨1/2, 1, 1⟩, ⟨1/2, 1, 1⟩]

/-! ## IVF-1: marginal PD uses survival at the end of the year (REQ-007)

### Component level: conditional PDs of 10% and 20% are given directly -/

/-- EIR 0%, EAD 100,000 in both years, PD 10% then 20%, LGD 50%, no stress. -/
def loanMarginal : Loan :=
  ⟨0, [⟨100000, 10/100, 50/100⟩, ⟨100000, 20/100, 50/100⟩], unstressed⟩

theorem loanMarginal_valid : Valid loanMarginal := by decide +kernel

theorem marginal_component_implemented :
    marginalCurve [10/100, 20/100] = [9/100, 144/1000] := by decide +kernel

theorem marginal_component_specified :
    [Spec.condPD loanMarginal ⟨1/2, 1, 1⟩ 1, Spec.condPD loanMarginal ⟨1/2, 1, 1⟩ 2]
      = [10/100, 20/100] ∧
    [Spec.marginalPD loanMarginal ⟨1/2, 1, 1⟩ 1, Spec.marginalPD loanMarginal ⟨1/2, 1, 1⟩ 2]
      = [10/100, 18/100] := by decide +kernel

/-- The component is wrong even when it receives the specified conditional PDs. -/
theorem marginal_component_wrong :
    marginalCurve [Spec.condPD loanMarginal ⟨1/2, 1, 1⟩ 1, Spec.condPD loanMarginal ⟨1/2, 1, 1⟩ 2]
      ≠ [Spec.marginalPD loanMarginal ⟨1/2, 1, 1⟩ 1, Spec.marginalPD loanMarginal ⟨1/2, 1, 1⟩ 2] := by
  decide +kernel

/-- REQ-015 on the same curve: marginal PDs add up to 23.4%, but 1 - S_2 is 28%. -/
theorem marginal_component_sum :
    (marginalCurve [10/100, 20/100]).sum = 234/1000 ∧
    1 - (survivalCurve 1 [10/100, 20/100]).getLast! = 28/100 := by decide +kernel

/-! ### Engine level: EIR 0% and equal scenarios neutralise the other two errors -/

theorem loanMarginal_specified : specifiedECL loanMarginal = 14000 := by decide +kernel
theorem loanMarginal_implemented : implementedECL loanMarginal = 11700 := by decide +kernel
theorem loanMarginal_ne : implementedECL loanMarginal ≠ specifiedECL loanMarginal := by
  rw [loanMarginal_specified, loanMarginal_implemented]; norm_num
theorem loanMarginal_difference :
    implementedECL loanMarginal - specifiedECL loanMarginal = -2300 ∧
    (implementedECL loanMarginal - specifiedECL loanMarginal) / specifiedECL loanMarginal
      = -23/140 := by
  rw [loanMarginal_specified, loanMarginal_implemented]; norm_num
/-- Attribution: correcting this component alone gives the specified ECL, and correcting the
other two changes nothing. -/
theorem loanMarginal_attribution :
    engine marginalFix discountCurve probabilityWeight loanMarginal = specifiedECL loanMarginal ∧
    engine marginalCurve discountFix weightFix loanMarginal = implementedECL loanMarginal := by
  decide +kernel

/-- EIR 0%, EAD 100,000, LGD 45%, default certain in year 1. -/
def loanCertainDefault : Loan :=
  ⟨0, [⟨100000, 1, 45/100⟩, ⟨100000, 1, 45/100⟩], unstressed⟩

theorem loanCertainDefault_valid : Valid loanCertainDefault := by decide +kernel
theorem loanCertainDefault_specified : specifiedECL loanCertainDefault = 45000 := by decide +kernel
theorem loanCertainDefault_implemented : implementedECL loanCertainDefault = 0 := by decide +kernel
theorem loanCertainDefault_ne :
    implementedECL loanCertainDefault ≠ specifiedECL loanCertainDefault := by
  rw [loanCertainDefault_specified, loanCertainDefault_implemented]; norm_num
theorem loanCertainDefault_attribution :
    engine marginalFix discountCurve probabilityWeight loanCertainDefault
      = specifiedECL loanCertainDefault ∧
    engine marginalCurve discountFix weightFix loanCertainDefault
      = implementedECL loanCertainDefault := by decide +kernel

/-! ## IVF-2: discounting starts one year too late (REQ-008)

### Component level: only the EIR and the horizon enter -/

/-- EIR 5%, EAD 210,000 then 112,500, PD 2%, LGD 50%, no stress. -/
def loanDiscount : Loan :=
  ⟨5/100, [⟨210000, 2/100, 50/100⟩, ⟨112500, 2/100, 50/100⟩], unstressed⟩

theorem loanDiscount_valid : Valid loanDiscount := by decide +kernel

theorem discount_component_implemented : discountCurve (5/100) 2 = [1, 20/21] := by
  decide +kernel
theorem discount_component_specified :
    [Spec.discount loanDiscount 1, Spec.discount loanDiscount 2] = [20/21, 400/441] := by
  decide +kernel
theorem discount_component_wrong :
    discountCurve loanDiscount.eir 2 ≠ [Spec.discount loanDiscount 1, Spec.discount loanDiscount 2] := by
  decide +kernel

/-! ### Engine level

Equal scenarios neutralise the weighting error. The marginal PD error cannot be switched off at
the same time: `Verification.discount_error_not_isolable` proves that whenever it has no effect,
the implemented ECL is zero whatever the discount factors are. For `loanDiscount` the effects are
therefore separated by correcting one component at a time. For `loanDiscountOnly` below, the
marginal PD error and the weighting error cancel each other exactly, so that the whole
difference comes from discounting. -/

theorem loanDiscount_specified : specifiedECL loanDiscount = 3000 := by decide +kernel
theorem loanDiscount_implemented : implementedECL loanDiscount = 3087 := by decide +kernel
theorem loanDiscount_ne : implementedECL loanDiscount ≠ specifiedECL loanDiscount := by
  rw [loanDiscount_specified, loanDiscount_implemented]; norm_num
theorem loanDiscount_difference :
    implementedECL loanDiscount - specifiedECL loanDiscount = 87 ∧
    (implementedECL loanDiscount - specifiedECL loanDiscount) / specifiedECL loanDiscount
      = 29/1000 := by
  rw [loanDiscount_specified, loanDiscount_implemented]; norm_num
/-- Attribution. Discount error alone: 3150 (+5%). Marginal PD error alone: 2940 (-2%).
Weighting error alone: no effect. -/
theorem loanDiscount_attribution :
    engine marginalFix discountCurve weightFix loanDiscount = 3150 ∧
    engine marginalCurve discountFix weightFix loanDiscount = 2940 ∧
    engine marginalFix discountFix probabilityWeight loanDiscount = 3000 := by decide +kernel
theorem loanDiscount_only_discount_ne :
    engine marginalFix discountCurve weightFix loanDiscount ≠ specifiedECL loanDiscount := by
  decide +kernel

/-- EIR 5%, EAD 105,000 then 55,125, PD 10%, LGD 80%, LGD multipliers 1 and 1.5 (the cap binds
in the second scenario). The marginal PD error (x0.9) and the weighting error (LGD 100% instead
of 90%) cancel exactly. -/
def loanDiscountOnly : Loan :=
  ⟨5/100, [⟨105000, 10/100, 80/100⟩, ⟨55125, 10/100, 80/100⟩], [⟨1/2, 1, 1⟩, ⟨1/2, 1, 15/10⟩]⟩

theorem loanDiscountOnly_valid : Valid loanDiscountOnly := by decide +kernel
theorem loanDiscountOnly_specified : specifiedECL loanDiscountOnly = 13050 := by decide +kernel
theorem loanDiscountOnly_implemented :
    implementedECL loanDiscountOnly = 137025/10 := by decide +kernel
theorem loanDiscountOnly_ne :
    implementedECL loanDiscountOnly ≠ specifiedECL loanDiscountOnly := by
  rw [loanDiscountOnly_specified, loanDiscountOnly_implemented]; norm_num
theorem loanDiscountOnly_difference :
    implementedECL loanDiscountOnly - specifiedECL loanDiscountOnly = 6525/10 ∧
    (implementedECL loanDiscountOnly - specifiedECL loanDiscountOnly)
      / specifiedECL loanDiscountOnly = 5/100 := by
  rw [loanDiscountOnly_specified, loanDiscountOnly_implemented]; norm_num
/-- Correcting discounting alone gives the specified ECL; correcting only the other two changes
nothing. -/
theorem loanDiscountOnly_attribution :
    engine marginalCurve discountFix probabilityWeight loanDiscountOnly
      = specifiedECL loanDiscountOnly ∧
    engine marginalFix discountCurve weightFix loanDiscountOnly
      = implementedECL loanDiscountOnly := by decide +kernel

/-! ## IVF-3: scenario multipliers are averaged instead of scenario ECLs (REQ-011) -/

/-- EIR 1/24 (4.1667%), EAD 100,000, PD 4%, LGD 50%. Benign scenario: PD x0.5, LGD x0.8.
Adverse scenario: PD x1.5, LGD x1.2. Equal weights. -/
def loanScenario : Loan :=
  ⟨1/24, [⟨100000, 4/100, 50/100⟩, ⟨100000, 4/100, 50/100⟩],
    [⟨1/2, 5/10, 8/10⟩, ⟨1/2, 15/10, 12/10⟩]⟩

theorem loanScenario_valid : Valid loanScenario := by decide +kernel

/-! ### Component level: the weighting receives the specified scenario ECLs -/

theorem weighting_component_specified :
    (loanScenario.scenarios.map fun s => s.weight * Spec.scenarioECL loanScenario s).sum
      = 40326144/10000 := by decide +kernel
theorem weighting_component_implemented :
    probabilityWeight (Spec.scenarioECL loanScenario) loanScenario.scenarios = 3689472/1000 := by
  decide +kernel
theorem weighting_component_wrong :
    probabilityWeight (Spec.scenarioECL loanScenario) loanScenario.scenarios
      ≠ (loanScenario.scenarios.map fun s => s.weight * Spec.scenarioECL loanScenario s).sum := by
  decide +kernel

/-! ### Engine level

At the averaged multipliers the PD is 4% and (1 - 4%) x (1 + 1/24) = 1, so the marginal PD and
discount errors cancel exactly in the implemented figure. -/

theorem loanScenario_specified : specifiedECL loanScenario = 40326144/10000 := by decide +kernel
theorem loanScenario_implemented : implementedECL loanScenario = 3689472/1000 := by decide +kernel
theorem loanScenario_ne : implementedECL loanScenario ≠ specifiedECL loanScenario := by
  rw [loanScenario_specified, loanScenario_implemented]; norm_num
theorem loanScenario_difference :
    implementedECL loanScenario - specifiedECL loanScenario = -3431424/10000 ∧
    -851/10000 < (implementedECL loanScenario - specifiedECL loanScenario)
      / specifiedECL loanScenario ∧
    (implementedECL loanScenario - specifiedECL loanScenario)
      / specifiedECL loanScenario < -850/10000 := by
  rw [loanScenario_specified, loanScenario_implemented]; norm_num
/-- Correcting the other two components does not change the implemented figure. -/
theorem loanScenario_attribution :
    engine marginalFix discountFix probabilityWeight loanScenario = implementedECL loanScenario := by
  decide +kernel

/-- EIR 1/24, EAD 100,000, PD 4%, LGD 60%, LGD multipliers 1 and 2: the LGD cap binds in the
second scenario. PD multipliers are 1. -/
def loanCap : Loan :=
  ⟨1/24, [⟨100000, 4/100, 60/100⟩, ⟨100000, 4/100, 60/100⟩], [⟨1/2, 1, 1⟩, ⟨1/2, 1, 2⟩]⟩

theorem loanCap_valid : Valid loanCap := by decide +kernel
theorem loanCap_specified : specifiedECL loanCap = 59031552/10000 := by decide +kernel
theorem loanCap_implemented : implementedECL loanCap = 66410496/10000 := by decide +kernel
theorem loanCap_ne : implementedECL loanCap ≠ specifiedECL loanCap := by
  rw [loanCap_specified, loanCap_implemented]; norm_num
theorem loanCap_difference :
    implementedECL loanCap - specifiedECL loanCap = 7378944/10000 ∧
    (implementedECL loanCap - specifiedECL loanCap) / specifiedECL loanCap = 125/1000 := by
  rw [loanCap_specified, loanCap_implemented]; norm_num
/-- Here correcting the weighting alone gives the specified ECL, and correcting the other two
components changes nothing. -/
theorem loanCap_attribution :
    engine marginalCurve discountCurve weightFix loanCap = specifiedECL loanCap ∧
    engine marginalFix discountFix probabilityWeight loanCap = implementedECL loanCap := by
  decide +kernel

/-- The error has no fixed sign. With PD multipliers alone (worked example C, exact scenario
ECLs) averaging the multipliers gives 2025 instead of 2000. -/
theorem weighting_component_overstates_exampleC :
    probabilityWeight (Spec.scenarioECL Examples.exampleC) Examples.exampleC.scenarios = 2025 ∧
    specifiedECL Examples.exampleC = 2000 := by decide +kernel

/-! ## Interaction: errors that cancel -/

/-- EIR 1/24, EAD 100,000, PD 4%, LGD 50%, no stress. -/
def loanCancel : Loan :=
  ⟨1/24, [⟨100000, 4/100, 50/100⟩, ⟨100000, 4/100, 50/100⟩], unstressed⟩

theorem loanCancel_valid : Valid loanCancel := by decide +kernel
/-- The engine returns the right ECL although two components are wrong on this very loan. -/
theorem loanCancel_agrees :
    implementedECL loanCancel = 3689472/1000 ∧ specifiedECL loanCancel = 3689472/1000 ∧
    engine marginalCurve discountFix weightFix loanCancel ≠ specifiedECL loanCancel ∧
    engine marginalFix discountCurve weightFix loanCancel ≠ specifiedECL loanCancel := by
  decide +kernel

/-! ## The methodology's own worked examples (section 10) -/

open Examples in
theorem workedA_implemented : implementedECL exampleA = 32697460107/1600000 := by decide +kernel
open Examples in
theorem workedB_implemented : implementedECL exampleB = 111132/5 := by decide +kernel
open Examples in
theorem workedC_implemented : implementedECL exampleC = 1530 := by decide +kernel
open Examples in
theorem worked_reported :
    report (implementedECL exampleA) = 2043591/100 ∧
    report (implementedECL exampleB) = 2222640/100 ∧
    report (implementedECL exampleC) = 1530 ∧
    report (implementedPortfolioECL [exampleA, exampleB, exampleC]) = 4419231/100 := by
  decide +kernel
open Examples in
theorem workedD_ne :
    report (implementedPortfolioECL [exampleA, exampleB, exampleC])
      ≠ specifiedReport (specifiedPortfolioECL [exampleA, exampleB, exampleC]) := by
  decide +kernel

/-! ## Portfolio: the loan errors reach the total and can offset each other -/

theorem portfolio_specified :
    specifiedPortfolioECL [loanMarginal, loanDiscount] = 17000 := by decide +kernel
theorem portfolio_implemented :
    implementedPortfolioECL [loanMarginal, loanDiscount] = 14787 := by decide +kernel
theorem portfolio_ne : implementedPortfolioECL [loanMarginal, loanDiscount]
    ≠ specifiedPortfolioECL [loanMarginal, loanDiscount] := by
  rw [portfolio_specified, portfolio_implemented]; norm_num

/-- Signed relative difference `a / b - 1` in per cent, rounded to two decimals. -/
def relPct (a b : ℚ) : ℚ := specifiedReport ((a / b - 1) * 100)

/-- Effect of each error alone, then of all three, on worked example A. They almost offset each
other: -2.95%, +5.00%, -2.39%, together -0.30%. -/
theorem workedA_effects :
    relPct (engine marginalCurve discountFix weightFix Examples.exampleA)
      (specifiedECL Examples.exampleA) = -295/100 ∧
    relPct (engine marginalFix discountCurve weightFix Examples.exampleA)
      (specifiedECL Examples.exampleA) = 5 ∧
    relPct (engine marginalFix discountFix probabilityWeight Examples.exampleA)
      (specifiedECL Examples.exampleA) = -239/100 ∧
    relPct (implementedECL Examples.exampleA) (specifiedECL Examples.exampleA) = -30/100 := by
  decide +kernel

/-- The same for worked example B, where PD and LGD reach the cap. -/
theorem workedB_effects :
    relPct (engine marginalCurve discountFix weightFix Examples.exampleB)
      (specifiedECL Examples.exampleB) = -7337/100 ∧
    relPct (engine marginalFix discountCurve weightFix Examples.exampleB)
      (specifiedECL Examples.exampleB) = 10 ∧
    relPct (engine marginalFix discountFix probabilityWeight Examples.exampleB)
      (specifiedECL Examples.exampleB) = 2310/100 ∧
    relPct (implementedECL Examples.exampleB) (specifiedECL Examples.exampleB) = -6797/100 := by
  decide +kernel

/-- The same for worked example C, where the EIR is zero. -/
theorem workedC_effects :
    relPct (engine marginalCurve discountFix weightFix Examples.exampleC)
      (specifiedECL Examples.exampleC) = -2675/100 ∧
    relPct (engine marginalFix discountCurve weightFix Examples.exampleC)
      (specifiedECL Examples.exampleC) = 0 ∧
    relPct (engine marginalFix discountFix probabilityWeight Examples.exampleC)
      (specifiedECL Examples.exampleC) = 125/100 ∧
    relPct (implementedECL Examples.exampleC) (specifiedECL Examples.exampleC) = -2350/100 := by
  decide +kernel

/-- Remaining percentages quoted in the findings. -/
theorem quoted_percentages :
    relPct (implementedECL loanMarginal) (specifiedECL loanMarginal) = -1643/100 ∧
    relPct (implementedECL loanCertainDefault) (specifiedECL loanCertainDefault) = -100 ∧
    relPct (implementedECL loanDiscount) (specifiedECL loanDiscount) = 290/100 ∧
    relPct (implementedECL loanDiscountOnly) (specifiedECL loanDiscountOnly) = 5 ∧
    relPct (implementedECL loanScenario) (specifiedECL loanScenario) = -851/100 ∧
    relPct (implementedECL loanCap) (specifiedECL loanCap) = 1250/100 ∧
    relPct (implementedPortfolioECL [Examples.exampleA, Examples.exampleB, Examples.exampleC])
      (specifiedPortfolioECL [Examples.exampleA, Examples.exampleB, Examples.exampleC])
      = -5190/100 ∧
    implementedPortfolioECL [loanMarginal, loanDiscount]
      - specifiedPortfolioECL [loanMarginal, loanDiscount] = -2213 ∧
    relPct (implementedPortfolioECL [loanMarginal, loanDiscount])
      (specifiedPortfolioECL [loanMarginal, loanDiscount]) = -1302/100 := by
  decide +kernel

/-- Figures printed in the methodology's worked examples that `Specification.lean` does not
check itself: yearly losses of example A, scenario ECLs of examples B and C, caps of example B. -/
theorem methodology_tables :
    (Spec.yearLoss Examples.exampleA Examples.upside 1 = 43200/7 ∧
     Spec.yearLoss Examples.exampleA Examples.upside 2 = 1700352/245 ∧
     Spec.yearLoss Examples.exampleA Examples.base 1 = 60000/7 ∧
     Spec.yearLoss Examples.exampleA Examples.base 2 = 9600 ∧
     Spec.yearLoss Examples.exampleA Examples.downside 1 = 108000/7 ∧
     Spec.yearLoss Examples.exampleA Examples.downside 2 = 838080/49) ∧
    Examples.exampleB.scenarios.map (Spec.scenarioECL Examples.exampleB)
      = [6660000/121, 1000000/11] ∧
    Examples.exampleB.scenarios.map (fun s => (Spec.condPD Examples.exampleB s 1,
        Spec.condPD Examples.exampleB s 2, Spec.scenarioLGD Examples.exampleB s 1))
      = [(4/10, 5/10, 9/10), (1, 1, 1)] ∧
    Examples.exampleC.scenarios.map (Spec.scenarioECL Examples.exampleC) = [1400, 2600] := by
  decide +kernel

/-! ## Observations that are not calculation errors -/

/-- Scenario weights that add up to 80% only. Inadmissible under REQ-003. -/
def loanBadWeights : Loan :=
  ⟨0, loanMarginal.periods, [⟨4/10, 1, 1⟩, ⟨4/10, 1, 1⟩]⟩

/-- The engine returns an ordinary-looking amount for inadmissible input: the weights are
silently rescaled. -/
theorem invalid_input_gets_a_result :
    ¬ Valid loanBadWeights ∧ implementedECL loanBadWeights = 11700 := by decide +kernel

/-- Worked example D does not distinguish "round the sum" from "sum the rounded amounts". -/
theorem exampleD_does_not_test_rounding_order :
    ([Examples.exampleA, Examples.exampleB, Examples.exampleC].map
      fun x => specifiedReport (specifiedECL x)).sum
    = specifiedReport (specifiedPortfolioECL
        [Examples.exampleA, Examples.exampleB, Examples.exampleC]) := by decide +kernel

end IFRS9.Counterexamples
