/-
  Verification_Fixed.lean: the checks of Verification.lean repeated for the corrected engine.

  Every component is compared with the unchanged specification, then the engine as a whole.
  "No hypothesis needed" means that the equality holds for every input, valid or not.
-/
import Specification
import Implementation_Fixed
import Verification

namespace IFRS9.VerificationFixed

open IFRS9.Fixed Finset
open IFRS9.Verification (yearly sum_yearly mem_yearly yearly_congr periods_eq map_periods
  foldl_add_eq_sum)

variable {T : ℕ} {x : Loan} {s : Scenario}

/-! ## 1. Conditional PD and LGD (REQ-004, REQ-005) -/

theorem stress_eq (m v : ℚ) : stress m v = min 1 (m * v) := by
  unfold stress
  by_cases h : 1 < m * v
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (not_lt.mp h)]

/-- No hypothesis needed. -/
theorem hazardCurve_correct (x : Loan) (s : Scenario) :
    hazardCurve s x.periods = yearly x.periods.length (Spec.condPD x s) := by
  unfold hazardCurve
  rw [map_periods]
  exact yearly_congr fun t _ => stress_eq _ _

/-- No hypothesis needed. -/
theorem lgdCurve_correct (x : Loan) (s : Scenario) :
    lgdCurve s x.periods = yearly x.periods.length (Spec.scenarioLGD x s) := by
  unfold lgdCurve
  rw [map_periods]
  exact yearly_congr fun t _ => stress_eq _ _

/-! ## 2. Survival (REQ-006) -/

theorem survivalCurve_from (x : Loan) (s : Scenario) (n j : ℕ) :
    survivalCurve (Spec.survival x s j) ((List.range' (j + 1) n).map (Spec.condPD x s))
      = (List.range' (j + 1) n).map (Spec.survival x s) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h : Spec.survival x s j - Spec.survival x s j * Spec.condPD x s (j + 1)
        = Spec.survival x s (j + 1) := by rw [Spec.survival_succ]; ring
    simp only [List.range'_succ, List.map_cons, survivalCurve, h, ih]

/-- No hypothesis needed. -/
theorem survivalCurve_correct (x : Loan) (s : Scenario) (T : ℕ) :
    survivalCurve 1 (yearly T (Spec.condPD x s)) = yearly T (Spec.survival x s) := by
  have h := survivalCurve_from x s T 0
  rwa [Spec.survival_zero] at h

/-! ## 3. Marginal PD (REQ-007), corrected under IVF-1 -/

/-- No hypothesis needed. -/
theorem marginalCurve_correct (x : Loan) (s : Scenario) (T : ℕ) :
    marginalCurve (yearly T (Spec.condPD x s)) = yearly T (Spec.marginalPD x s) := by
  unfold marginalCurve
  rw [survivalCurve_correct]
  apply List.ext_getElem
  · simp [yearly]
  · intro i h₁ h₂
    have hi : i < T := by simpa [yearly] using h₂
    rcases i with _ | i
    · simp [yearly, Spec.marginalPD, Spec.survival_zero]
    · simp [yearly, Spec.marginalPD, Nat.add_comm 1 i]

/-! ## 4. Discount factor (REQ-008), corrected under IVF-2 -/

theorem discountFrom_eq (v : ℚ) (n j : ℕ) :
    discountFrom v (v ^ j) n = (List.range' j n).map fun t => v ^ t := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [discountFrom, List.range'_succ, List.map_cons, ← pow_succ, ih]

/-- No hypothesis needed. -/
theorem discountCurve_correct (x : Loan) (T : ℕ) :
    discountCurve x.eir T = yearly T (Spec.discount x) := by
  have h := discountFrom_eq (1 / (1 + x.eir)) T 1
  rw [pow_one] at h
  rw [discountCurve, h, yearly]
  exact List.map_congr_left fun t _ => by simp [Spec.discount]

/-! ## 5. Yearly losses and scenario ECL (REQ-009, REQ-010) -/

theorem lossLoop_from (P : ℕ → Period) (L m d : ℕ → ℚ) (n j : ℕ) (total : ℚ) :
    lossLoop ((List.range' j n).map P) ((List.range' j n).map L) ((List.range' j n).map m)
        ((List.range' j n).map d) total
      = total + ((List.range' j n).map fun t => (P t).ead * L t * m t * d t).sum := by
  induction n generalizing j total with
  | zero => simp [lossLoop]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, lossLoop, ih, List.sum_cons, add_assoc]

/-- The complete scenario calculation. No hypothesis needed. -/
theorem scenarioLoss_correct (x : Loan) (s : Scenario) :
    scenarioLoss x.eir x.periods s = Spec.scenarioECL x s := by
  rw [scenarioLoss, lgdCurve_correct, hazardCurve_correct, marginalCurve_correct,
    discountCurve_correct]
  have h := lossLoop_from (Spec.period x) (Spec.scenarioLGD x s) (Spec.marginalPD x s)
    (Spec.discount x) x.periods.length 1 0
  rw [← periods_eq, zero_add] at h
  exact h.trans (sum_yearly _ _)

/-! ## 6. Scenario weighting (REQ-011), corrected under IVF-3 -/

/-- Correct for any scenario result `f`, provided the weights sum to 1. -/
theorem probabilityWeight_correct (f : Scenario → ℚ) (ss : List Scenario)
    (h : (ss.map Scenario.weight).sum = 1) :
    probabilityWeight f ss = (ss.map fun s => s.weight * f s).sum := by
  simp only [probabilityWeight, weightedAverage]
  rw [foldl_add_eq_sum fun s : Scenario => s.weight * f s, foldl_add_eq_sum Scenario.weight, h]
  simp

/-! ## 7. The general correctness theorem -/

/-- Holds for a horizon of any length. -/
theorem fixedECL_correct_any_horizon (hx : ValidFor T x) : fixedECL x = specifiedECL x := by
  rw [fixedECL, probabilityWeight_correct _ _ hx.weights_sum, specifiedECL]
  congr 1
  exact List.map_congr_left fun s _ => by rw [scenarioLoss_correct]

/-- MAIN THEOREM: for every valid input the corrected engine equals the specification. -/
theorem fixedECL_eq_specifiedECL : ∀ x, Valid x → fixedECL x = specifiedECL x :=
  fun _ hx => fixedECL_correct_any_horizon hx

/-- The same statement in the form used for both engines. -/
theorem fixedECL_correct : CorrectECL fixedECL := fixedECL_eq_specifiedECL

/-- `Valid` is not decoration: if the weights do not sum to 1, the two can differ. -/
theorem validity_is_needed : ¬ ∀ x, fixedECL x = specifiedECL x := fun h =>
  absurd (h Counterexamples.loanBadWeights) (by decide +kernel)

/-! ## 8. Portfolio and reporting (REQ-012, REQ-014) -/

theorem portfolio_correct (xs : List Loan) (h : ∀ x ∈ xs, Valid x) :
    fixedPortfolioECL xs = specifiedPortfolioECL xs := by
  rw [fixedPortfolioECL, foldl_add_eq_sum, zero_add, specifiedPortfolioECL,
    List.map_congr_left fun x hx => fixedECL_eq_specifiedECL x (h x hx)]

/-- No hypothesis needed. -/
theorem report_correct (q : ℚ) : report q = specifiedReport q := Verification.report_correct q

/-- The reported portfolio total is the rounded sum of the unrounded loan ECLs. -/
theorem reported_portfolio_correct (xs : List Loan) (h : ∀ x ∈ xs, Valid x) :
    report (fixedPortfolioECL xs) = specifiedReport (specifiedPortfolioECL xs) := by
  rw [report_correct, portfolio_correct xs h]

/-! ## 9. Required properties (REQ-015, REQ-016) -/

theorem fixedECL_nonneg : NonNegativeECL fixedECL := fun x hx =>
  (specifiedECL_nonneg x hx).trans_eq (fixedECL_correct x hx).symm
theorem fixedECL_zeroEAD : ZeroEAD fixedECL := fun x hx h =>
  (fixedECL_correct x hx).trans (specifiedECL_zeroEAD x hx h)
theorem fixedECL_zeroLGD : ZeroLGD fixedECL := fun x hx h =>
  (fixedECL_correct x hx).trans (specifiedECL_zeroLGD x hx h)
theorem fixedECL_zeroPD : ZeroPD fixedECL := fun x hx h =>
  (fixedECL_correct x hx).trans (specifiedECL_zeroPD x hx h)

theorem hazardCurve_in_unit (hx : ValidFor T x) (hs : ValidScenario s) :
    ∀ v ∈ hazardCurve s x.periods, 0 ≤ v ∧ v ≤ 1 := by
  rw [hazardCurve_correct]
  intro v hv
  obtain ⟨t, _, _, rfl⟩ := mem_yearly hv
  exact ⟨Spec.condPD_nonneg hx.periods_ok hs t, Spec.condPD_le_one t⟩

theorem lgdCurve_in_unit (hx : ValidFor T x) (hs : ValidScenario s) :
    ∀ v ∈ lgdCurve s x.periods, 0 ≤ v ∧ v ≤ 1 := by
  rw [lgdCurve_correct]
  intro v hv
  obtain ⟨t, _, _, rfl⟩ := mem_yearly hv
  exact ⟨Spec.scenarioLGD_nonneg hx.periods_ok hs t, Spec.scenarioLGD_le_one t⟩

theorem survivalCurve_in_unit (hx : ValidFor T x) (hs : ValidScenario s) :
    ∀ v ∈ survivalCurve 1 (hazardCurve s x.periods), 0 ≤ v ∧ v ≤ 1 := by
  rw [hazardCurve_correct, survivalCurve_correct]
  intro v hv
  obtain ⟨t, _, _, rfl⟩ := mem_yearly hv
  exact ⟨Spec.survival_nonneg t, Spec.survival_le_one hx.periods_ok hs t⟩

theorem marginalCurve_in_unit (hx : ValidFor T x) (hs : ValidScenario s) :
    ∀ v ∈ marginalCurve (hazardCurve s x.periods), 0 ≤ v ∧ v ≤ 1 := by
  rw [hazardCurve_correct, marginalCurve_correct]
  intro v hv
  obtain ⟨t, _, _, rfl⟩ := mem_yearly hv
  exact ⟨Spec.marginalPD_nonneg hx.periods_ok hs t, Spec.marginalPD_le_one hx.periods_ok hs t⟩

theorem discountCurve_in_unit (hx : ValidFor T x) :
    ∀ v ∈ discountCurve x.eir x.periods.length, 0 < v ∧ v ≤ 1 := by
  rw [discountCurve_correct]
  intro v hv
  obtain ⟨t, _, _, rfl⟩ := mem_yearly hv
  exact ⟨Spec.discount_pos hx.eir_nonneg t, Spec.discount_le_one hx.eir_nonneg t⟩

/-- Marginal PDs add up to 1 minus final survival (disproved for the original engine). -/
theorem marginalCurve_sum_correct (x : Loan) (s : Scenario) :
    (marginalCurve (hazardCurve s x.periods)).sum
      = 1 - (survivalCurve 1 (hazardCurve s x.periods)).getLastD 1 := by
  rw [hazardCurve_correct, survivalCurve_correct, marginalCurve_correct, sum_yearly,
    Spec.sum_marginalPD]
  congr 1
  generalize x.periods.length = n
  cases n with
  | zero => simp [yearly, Spec.survival_zero]
  | succ n => simp [yearly, List.range'_1_concat, Nat.add_comm 1 n]

/-- The cap: a stressed value above 100% becomes 100%, any other is unchanged. -/
theorem stress_cap (m v : ℚ) :
    (1 ≤ m * v → stress m v = 1) ∧ (m * v ≤ 1 → stress m v = m * v) :=
  ⟨fun h => by rw [stress_eq, min_eq_left h], fun h => by rw [stress_eq, min_eq_right h]⟩

/-- A scenario with weight zero has no effect. No hypothesis needed. -/
theorem zero_weight_no_effect (x : Loan) :
    fixedECL { x with scenarios := x.scenarios.filter fun s => s.weight ≠ 0 } = fixedECL x := by
  have hw : ∀ ss : List Scenario, (ss.map Scenario.weight).sum
      = (ss.map fun s => s.weight * (fun _ => (1 : ℚ)) s).sum := by simp
  have h : ∀ f : Scenario → ℚ, probabilityWeight f (x.scenarios.filter fun s => s.weight ≠ 0)
      = probabilityWeight f x.scenarios := by
    intro f
    simp only [probabilityWeight, weightedAverage]
    rw [foldl_add_eq_sum fun s : Scenario => s.weight * f s, foldl_add_eq_sum Scenario.weight,
      foldl_add_eq_sum fun s : Scenario => s.weight * f s, foldl_add_eq_sum Scenario.weight,
      Verification.filter_weights, hw, hw, Verification.filter_weights]
  exact h _

/-- When EAD is zero in year 2, only year 1 contributes. -/
theorem repaid_only_year_one (x : Loan) (hx : Valid x) (h : (Spec.period x 2).ead = 0) :
    fixedECL x = (x.scenarios.map fun s => s.weight * Spec.yearLoss x s 1).sum := by
  rw [fixedECL_eq_specifiedECL x hx, specifiedECL]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [Spec.scenarioECL, hx.horizon, approvedHorizon, Finset.sum_Icc_succ_top (by omega)]
  simp [Spec.yearLoss, h]

/-! ## 10. The counterexamples and worked examples, run on the corrected engine -/

open Counterexamples in
theorem counterexamples_resolved :
    fixedECL loanMarginal = 14000 ∧
    fixedECL loanCertainDefault = 45000 ∧
    fixedECL loanDiscount = 3000 ∧
    fixedECL loanDiscountOnly = 13050 ∧
    fixedECL loanScenario = 40326144/10000 ∧
    fixedECL loanCap = 59031552/10000 ∧
    fixedECL loanCancel = 3689472/1000 := by decide +kernel

open Examples in
theorem worked_examples :
    fixedECL exampleA = 717384/35 ∧
    fixedECL exampleB = 8396000/121 ∧
    fixedECL exampleC = 2000 ∧
    fixedPortfolioECL [exampleA, exampleB, exampleC] = 389133464/4235 ∧
    report (fixedPortfolioECL [exampleA, exampleB, exampleC]) = 9188512/100 := by decide +kernel

end IFRS9.VerificationFixed
