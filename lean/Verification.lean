/-
  Verification.lean: independent validation, component by component, then the whole engine.

  Correct components are proved equal to the specification for all inputs covered by the stated
  hypotheses. Incorrect components are disproved from the concrete loans in `Counterexamples`.
  The property definitions of `Specification.lean` are used unchanged.
-/
import Specification
import Implementation_Buggy
import EngineCounterexamples

namespace IFRS9.Verification

open IFRS9.Buggy IFRS9.Counterexamples Finset

/-- The values of `f` for years 1, …, `T`, as a list. Used to compare the engine's yearly curves
with the specification's functions of the year. -/
def yearly (T : ℕ) (f : ℕ → ℚ) : List ℚ := (List.range' 1 T).map f

/-! ## 0. Bridge between lists and sums over years -/

theorem sum_yearly (T : ℕ) (f : ℕ → ℚ) : (yearly T f).sum = ∑ t ∈ Icc 1 T, f t := by
  induction T with
  | zero => simp [yearly]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    simp [yearly, List.range'_1_concat, add_comm]

theorem mem_yearly {T : ℕ} {f : ℕ → ℚ} {v : ℚ} (h : v ∈ yearly T f) :
    ∃ t, 1 ≤ t ∧ t ≤ T ∧ f t = v := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range'_1] at ht
  exact ⟨t, ht.1, by omega, rfl⟩

theorem yearly_congr {T : ℕ} {f g : ℕ → ℚ} (h : ∀ t, 1 ≤ t → f t = g t) :
    yearly T f = yearly T g := by
  refine List.map_congr_left fun t ht => h t ?_
  rw [List.mem_range'_1] at ht
  exact ht.1

/-- The period list is the specification's `period` function on years 1, …, T. -/
theorem periods_eq (x : Loan) :
    x.periods = (List.range' 1 x.periods.length).map (Spec.period x) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [Spec.period, h₁]

theorem map_periods (x : Loan) (g : Period → ℚ) :
    x.periods.map g = yearly x.periods.length fun t => g (Spec.period x t) := by
  conv_lhs => rw [periods_eq x]
  simp [yearly, Function.comp_def]

theorem foldl_add_eq_sum {α : Type*} (g : α → ℚ) (l : List α) (a : ℚ) :
    l.foldl (fun acc s => acc + g s) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih => simp [ih, add_assoc]

/-! ## 1. Conditional PD (REQ-004): correct for all inputs -/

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

/-! ## 2. LGD including the cap (REQ-005): correct for all inputs -/

/-- No hypothesis needed. -/
theorem lgdCurve_correct (x : Loan) (s : Scenario) :
    lgdCurve s x.periods = yearly x.periods.length (Spec.scenarioLGD x s) := by
  unfold lgdCurve
  rw [map_periods]
  exact yearly_congr fun t _ => stress_eq _ _

/-- The cap: a stressed value above 100% becomes exactly 100%, any other is unchanged. -/
theorem stress_cap (m v : ℚ) :
    (1 ≤ m * v → stress m v = 1) ∧ (m * v ≤ 1 → stress m v = m * v) :=
  ⟨fun h => by rw [stress_eq, min_eq_left h], fun h => by rw [stress_eq, min_eq_right h]⟩

/-! ## 3. Survival (REQ-006): correct for all inputs, given correct conditional PDs -/

theorem survivalCurve_from (x : Loan) (s : Scenario) (n j : ℕ) :
    survivalCurve (Spec.survival x s j) ((List.range' (j + 1) n).map (Spec.condPD x s))
      = (List.range' (j + 1) n).map (Spec.survival x s) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have h : Spec.survival x s j - Spec.survival x s j * Spec.condPD x s (j + 1)
        = Spec.survival x s (j + 1) := by rw [Spec.survival_succ]; ring
    simp only [List.range'_succ, List.map_cons, survivalCurve, h, ih]

/-- No hypothesis needed. Entry `t` is survival to the END of year `t`. -/
theorem survivalCurve_correct (x : Loan) (s : Scenario) (T : ℕ) :
    survivalCurve 1 (yearly T (Spec.condPD x s)) = yearly T (Spec.survival x s) := by
  have h := survivalCurve_from x s T 0
  rwa [Spec.survival_zero] at h

/-! ## 4. Marginal PD (REQ-007): wrong -/

/-- What the component really calculates: `S_t · h_t` instead of `S_{t-1} · h_t`. -/
theorem marginalCurve_actual (x : Loan) (s : Scenario) (T : ℕ) :
    marginalCurve (yearly T (Spec.condPD x s))
      = yearly T fun t => Spec.survival x s t * Spec.condPD x s t := by
  unfold marginalCurve
  rw [survivalCurve_correct]
  simp [yearly, List.zipWith_map]

theorem survival_step (x : Loan) (s : Scenario) {t : ℕ} (ht : 1 ≤ t) :
    Spec.survival x s t = Spec.survival x s (t - 1) * (1 - Spec.condPD x s t) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact Spec.survival_succ n

/-- Every marginal PD is the specified one times `1 - h_t`. -/
theorem marginalCurve_factor (x : Loan) (s : Scenario) (T : ℕ) :
    marginalCurve (yearly T (Spec.condPD x s))
      = yearly T fun t => Spec.marginalPD x s t * (1 - Spec.condPD x s t) := by
  rw [marginalCurve_actual]
  refine yearly_congr fun t ht => ?_
  rw [survival_step x s ht, Spec.marginalPD]; ring

/-- Disproof, from `loanMarginal`. The component is given the specified conditional PDs. -/
theorem marginalCurve_not_correct :
    ¬ ∀ x, Valid x → ∀ s ∈ x.scenarios,
      marginalCurve (yearly x.periods.length (Spec.condPD x s))
        = yearly x.periods.length (Spec.marginalPD x s) := fun h =>
  marginal_component_wrong (h loanMarginal loanMarginal_valid ⟨1/2, 1, 1⟩ (by decide +kernel))

/-! ## 5. Discount factor (REQ-008): wrong -/

theorem discountFrom_eq (v : ℚ) (n j : ℕ) :
    discountFrom v (v ^ j) n = (List.range' j n).map fun t => v ^ t := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [discountFrom, List.range'_succ, List.map_cons, ← pow_succ, ih]

/-- What the component really calculates: `DF_{t-1}` instead of `DF_t`. No hypothesis needed. -/
theorem discountCurve_actual (x : Loan) (T : ℕ) :
    discountCurve x.eir T = yearly T fun t => Spec.discount x (t - 1) := by
  have h := discountFrom_eq (1 / (1 + x.eir)) T 0
  rw [pow_zero] at h
  rw [discountCurve, h, yearly, ← List.map_add_range' (a := 0) (s := 0) (n := T) (step := 1)]
  · simp [Spec.discount, List.range'_eq_map_range, Function.comp_def]

/-- Every factor is the specified one times `1 + r`. -/
theorem discount_factor_overstated (x : Loan) (hr : 0 ≤ x.eir) {t : ℕ} (ht : 1 ≤ t) :
    Spec.discount x (t - 1) = Spec.discount x t * (1 + x.eir) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h : (1 + x.eir) ≠ 0 := by positivity
  simp only [Spec.discount, Nat.add_sub_cancel]
  field_simp
  ring

/-- Correct when the EIR is zero. -/
theorem discountCurve_correct_at_zero_eir (x : Loan) (T : ℕ) (h : x.eir = 0) :
    discountCurve x.eir T = yearly T (Spec.discount x) := by
  rw [discountCurve_actual]
  exact yearly_congr fun t _ => by simp [Spec.discount, h]

/-- Disproof, from `loanDiscount`. Only the EIR and the horizon enter. -/
theorem discountCurve_not_correct :
    ¬ ∀ x, Valid x → discountCurve x.eir x.periods.length
        = yearly x.periods.length (Spec.discount x) := fun h =>
  discount_component_wrong (h loanDiscount loanDiscount_valid)

/-! ## 6. Yearly loss accumulation (REQ-009, REQ-010): correct given correct curves -/

theorem lossLoop_from (P : ℕ → Period) (L m d : ℕ → ℚ) (n j : ℕ) (total : ℚ) :
    lossLoop ((List.range' j n).map P) ((List.range' j n).map L) ((List.range' j n).map m)
        ((List.range' j n).map d) total
      = total + ((List.range' j n).map fun t => (P t).ead * L t * m t * d t).sum := by
  induction n generalizing j total with
  | zero => simp [lossLoop]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, lossLoop, ih, List.sum_cons, add_assoc]

/-- For any curves of the right length the loop adds up EAD × LGD × marginal PD × discount factor. -/
theorem lossLoop_adds_up (x : Loan) (L m d : ℕ → ℚ) :
    lossLoop x.periods (yearly x.periods.length L) (yearly x.periods.length m)
        (yearly x.periods.length d) 0
      = ∑ t ∈ Icc 1 x.periods.length, (Spec.period x t).ead * L t * m t * d t := by
  have h := lossLoop_from (Spec.period x) L m d x.periods.length 1 0
  rw [← periods_eq, zero_add] at h
  rw [← sum_yearly]
  exact h

/-- Given the specified curves, the loop returns the specified scenario ECL. No hypothesis needed. -/
theorem lossLoop_correct (x : Loan) (s : Scenario) :
    lossLoop x.periods (yearly x.periods.length (Spec.scenarioLGD x s))
        (yearly x.periods.length (Spec.marginalPD x s))
        (yearly x.periods.length (Spec.discount x)) 0
      = Spec.scenarioECL x s := lossLoop_adds_up x _ _ _

/-- Exact result of the scenario calculation as implemented. No hypothesis needed. -/
theorem scenarioLoss_actual (x : Loan) (s : Scenario) :
    scenarioLoss x.eir x.periods s
      = ∑ t ∈ Icc 1 x.periods.length, (Spec.period x t).ead * Spec.scenarioLGD x s t *
          (Spec.survival x s t * Spec.condPD x s t) * Spec.discount x (t - 1) := by
  rw [scenarioLoss, lgdCurve_correct, hazardCurve_correct, marginalCurve_actual,
    discountCurve_actual, lossLoop_adds_up]

/-- The scenario calculation as a whole is wrong, because its marginal PD and discount inputs are. -/
theorem scenarioLoss_not_correct :
    ¬ ∀ x, Valid x → ∀ s ∈ x.scenarios,
      scenarioLoss x.eir x.periods s = Spec.scenarioECL x s := fun h =>
  absurd (h loanMarginal loanMarginal_valid ⟨1/2, 1, 1⟩ (by decide +kernel)) (by decide +kernel)

/-! ## 7. Scenario weighting (REQ-011) -/

/-- The helper `weightedAverage` is correct for any function when the weights sum to 1. -/
theorem weightedAverage_correct (f : Scenario → ℚ) (ss : List Scenario)
    (h : (ss.map Scenario.weight).sum = 1) :
    weightedAverage f ss = (ss.map fun s => s.weight * f s).sum := by
  simp only [weightedAverage]
  rw [foldl_add_eq_sum fun s : Scenario => s.weight * f s, foldl_add_eq_sum Scenario.weight, h]
  simp

/-- Disproof, from `loanScenario`. The component is given the specified scenario ECL function. -/
theorem probabilityWeight_not_correct :
    ¬ ∀ x, Valid x → probabilityWeight (Spec.scenarioECL x) x.scenarios
        = (x.scenarios.map fun s => s.weight * Spec.scenarioECL x s).sum := fun h =>
  weighting_component_wrong (h loanScenario loanScenario_valid)

/-- The single artificial scenario that the engine evaluates. -/
def averageScenario (x : Loan) : Scenario :=
  ⟨1, weightedAverage Scenario.pdMult x.scenarios, weightedAverage Scenario.lgdMult x.scenarios⟩

theorem averageScenario_valid {T : ℕ} {x : Loan} (hx : ValidFor T x) :
    ValidScenario (averageScenario x) := by
  refine ⟨zero_le_one, ?_, ?_⟩ <;>
  · simp only [averageScenario]
    rw [weightedAverage_correct _ _ hx.weights_sum]
    refine List.sum_nonneg fun v hv => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
    have := hx.scenarios_ok s hs
    first
      | exact mul_nonneg this.weight_nonneg this.pdMult_nonneg
      | exact mul_nonneg this.weight_nonneg this.lgdMult_nonneg

/-! ## 8. The engine as a whole -/

/-- Exact closed form of the implemented ECL (REQ-013: no rounding anywhere). It contains all
three errors: `averageScenario`, `survival t` and `discount (t - 1)`. No hypothesis needed. -/
theorem implementedECL_closed_form (x : Loan) :
    implementedECL x
      = ∑ t ∈ Icc 1 x.periods.length,
          (Spec.period x t).ead * Spec.scenarioLGD x (averageScenario x) t *
          (Spec.survival x (averageScenario x) t * Spec.condPD x (averageScenario x) t) *
          Spec.discount x (t - 1) :=
  scenarioLoss_actual x (averageScenario x)

/-- Property `CorrectECL`: disproved. -/
theorem implementedECL_not_correct : ¬ CorrectECL implementedECL := fun h =>
  loanMarginal_ne (h loanMarginal loanMarginal_valid)

/-- For a horizon of any length `T`, every yearly term is non-negative. -/
theorem implementedECL_nonneg_for {T : ℕ} {x : Loan} (hx : ValidFor T x) :
    0 ≤ implementedECL x := by
  have hs := averageScenario_valid hx
  rw [implementedECL_closed_form]
  exact Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg (mul_nonneg
    (Spec.period_valid hx.periods_ok t).ead_nonneg (Spec.scenarioLGD_nonneg hx.periods_ok hs t))
    (mul_nonneg (Spec.survival_nonneg t) (Spec.condPD_nonneg hx.periods_ok hs t)))
    (Spec.discount_pos hx.eir_nonneg _).le

/-- Property `NonNegativeECL`: proved. -/
theorem implementedECL_nonneg : NonNegativeECL implementedECL := fun _ hx =>
  implementedECL_nonneg_for hx

/-- Property `ZeroEAD`: proved. -/
theorem implementedECL_zeroEAD : ZeroEAD implementedECL := fun x _ h => by
  rw [implementedECL_closed_form]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Spec.period_prop (P := fun p => p.ead = 0) rfl h t]; ring

/-- Property `ZeroLGD`: proved. -/
theorem implementedECL_zeroLGD : ZeroLGD implementedECL := fun x _ h => by
  rw [implementedECL_closed_form]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Spec.scenarioLGD, Spec.period_prop (P := fun p => p.lgd = 0) rfl h t]; simp

/-- Property `ZeroPD`: proved. -/
theorem implementedECL_zeroPD : ZeroPD implementedECL := fun x _ h => by
  rw [implementedECL_closed_form]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [Spec.condPD, Spec.period_prop (P := fun p => p.pd = 0) rfl h t]; simp

/-! ## 9. Portfolio aggregation (REQ-012) -/

/-- The loop adds up the engine's own loan results, each exactly once. No hypothesis needed. -/
theorem portfolio_adds_up (xs : List Loan) :
    implementedPortfolioECL xs = (xs.map implementedECL).sum := by
  rw [implementedPortfolioECL, foldl_add_eq_sum, zero_add]

/-- Hence the portfolio total is right whenever every loan result is right. -/
theorem portfolio_correct_if_loans_correct (xs : List Loan)
    (h : ∀ x ∈ xs, implementedECL x = specifiedECL x) :
    implementedPortfolioECL xs = specifiedPortfolioECL xs := by
  rw [portfolio_adds_up, specifiedPortfolioECL, List.map_congr_left h]

/-- The portfolio total does not equal the specified portfolio ECL in general. -/
theorem portfolio_not_correct :
    ¬ ∀ xs : List Loan, (∀ x ∈ xs, Valid x) →
      implementedPortfolioECL xs = specifiedPortfolioECL xs := fun h =>
  portfolio_ne (h [loanMarginal, loanDiscount] (by decide +kernel))

/-! ## 10. Reporting (REQ-014): correct for all rational inputs -/

/-- No hypothesis needed; negative amounts are covered too. -/
theorem report_correct (q : ℚ) : report q = specifiedReport q := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h : 100 * q + 1 / 2 = ((200 * q.num + q.den : ℤ) : ℚ) / ((2 * q.den : ℕ) : ℚ) := by
    have hq : q * q.den = q.num := Rat.mul_den_eq_num q
    push_cast
    rw [← hq]
    field_simp
    ring
  unfold report specifiedReport
  rw [h, Rat.floor_intCast_div_natCast, Rat.mkRat_eq_div]
  push_cast
  rfl

/-- The reported portfolio total rounds the sum of the unrounded loan results. -/
theorem report_portfolio_rounds_once (xs : List Loan) :
    report (implementedPortfolioECL xs) = specifiedReport (xs.map implementedECL).sum := by
  rw [report_correct, portfolio_adds_up]

/-! ## 11. REQ-015 for the engine's own curves

Stated for any admissible scenario `s`. This includes the averaged scenario that the engine
really evaluates (`averageScenario_valid`). -/

section Constraints

variable {T : ℕ} {x : Loan} {s : Scenario}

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
  rw [hazardCurve_correct, marginalCurve_actual]
  intro v hv
  obtain ⟨t, _, _, rfl⟩ := mem_yearly hv
  exact ⟨mul_nonneg (Spec.survival_nonneg t) (Spec.condPD_nonneg hx.periods_ok hs t),
    (mul_le_of_le_one_right (Spec.survival_nonneg t) (Spec.condPD_le_one t)).trans
      (Spec.survival_le_one hx.periods_ok hs t)⟩

theorem discountCurve_in_unit (hx : ValidFor T x) :
    ∀ v ∈ discountCurve x.eir x.periods.length, 0 < v ∧ v ≤ 1 := by
  rw [discountCurve_actual]
  intro v hv
  obtain ⟨t, _, _, rfl⟩ := mem_yearly hv
  exact ⟨Spec.discount_pos hx.eir_nonneg _, Spec.discount_le_one hx.eir_nonneg _⟩

/-- The implemented marginal PDs never exceed the specified ones. -/
theorem marginal_never_overstated (hx : ValidFor T x) (hs : ValidScenario s) {t : ℕ}
    (ht : 1 ≤ t) : Spec.survival x s t * Spec.condPD x s t ≤ Spec.marginalPD x s t := by
  rw [survival_step x s ht, Spec.marginalPD]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Spec.survival_nonneg _)
    (sub_le_self _ (Spec.condPD_nonneg hx.periods_ok hs t))) (Spec.condPD_nonneg hx.periods_ok hs t)

/-- The implemented discount factors are never below the specified ones. -/
theorem discount_never_understated (hx : ValidFor T x) {t : ℕ} (ht : 1 ≤ t) :
    Spec.discount x t ≤ Spec.discount x (t - 1) := by
  rw [discount_factor_overstated x hx.eir_nonneg ht]
  exact le_mul_of_one_le_right (Spec.discount_pos hx.eir_nonneg t).le
    (by linarith [hx.eir_nonneg])

end Constraints

/-- "Marginal PDs add up to 1 minus final survival" fails for the engine's own curves. -/
theorem marginalCurve_sum_not_correct :
    ¬ ∀ x, Valid x → ∀ s ∈ x.scenarios,
      (marginalCurve (hazardCurve s x.periods)).sum
        = 1 - (survivalCurve 1 (hazardCurve s x.periods)).getLastD 1 := fun h =>
  absurd (h loanMarginal loanMarginal_valid ⟨1/2, 1, 1⟩ (by decide +kernel)) (by decide +kernel)

/-! ## 12. Other boundary cases of methodology section 8 -/

theorem filter_weights (g : Scenario → ℚ) (ss : List Scenario) :
    ((ss.filter fun s => s.weight ≠ 0).map fun s => s.weight * g s).sum
      = (ss.map fun s => s.weight * g s).sum := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    by_cases h : a.weight = 0
    · simpa [h] using ih
    · simpa [h] using ih

/-- A scenario with weight zero has no effect. No hypothesis needed. -/
theorem zero_weight_no_effect (x : Loan) :
    implementedECL { x with scenarios := x.scenarios.filter fun s => s.weight ≠ 0 }
      = implementedECL x := by
  have hw : ∀ ss : List Scenario, (ss.map Scenario.weight).sum
      = (ss.map fun s => s.weight * (fun _ => (1 : ℚ)) s).sum := by simp
  have h : ∀ f : Scenario → ℚ, weightedAverage f (x.scenarios.filter fun s => s.weight ≠ 0)
      = weightedAverage f x.scenarios := by
    intro f
    simp only [weightedAverage]
    rw [foldl_add_eq_sum fun s : Scenario => s.weight * f s, foldl_add_eq_sum Scenario.weight,
      foldl_add_eq_sum fun s : Scenario => s.weight * f s, foldl_add_eq_sum Scenario.weight,
      filter_weights, hw, hw, filter_weights]
  simp only [implementedECL, probabilityWeight, h]

/-- When EAD is zero in year 2, only year 1 contributes. -/
theorem repaid_only_year_one (x : Loan) (hx : Valid x) (h : (Spec.period x 2).ead = 0) :
    implementedECL x = (Spec.period x 1).ead * Spec.scenarioLGD x (averageScenario x) 1 *
      (Spec.survival x (averageScenario x) 1 * Spec.condPD x (averageScenario x) 1) *
      Spec.discount x 0 := by
  rw [implementedECL_closed_form, hx.horizon, approvedHorizon, Finset.sum_Icc_succ_top (by omega)]
  simp [h]

/-! ## 13. Interactions between the errors -/

/-- When `(1 - h_t)(1 + r) = 1` in every year, the marginal PD error and the discount error cancel
exactly in the scenario result. -/
theorem marginal_and_discount_errors_cancel (x : Loan) (hr : 0 ≤ x.eir) (s : Scenario)
    (h : ∀ t, 1 ≤ t → t ≤ x.periods.length → (1 - Spec.condPD x s t) * (1 + x.eir) = 1) :
    scenarioLoss x.eir x.periods s = Spec.scenarioECL x s := by
  rw [scenarioLoss_actual, Spec.scenarioECL]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp ht
  rw [survival_step x s h₁, discount_factor_overstated x hr h₁, Spec.yearLoss, Spec.marginalPD]
  linear_combination (Spec.period x t).ead * Spec.scenarioLGD x s t *
    (Spec.survival x s (t - 1) * Spec.condPD x s t) * Spec.discount x t * h t h₁ h₂

theorem marginalFix_eq (x : Loan) (s : Scenario) (T : ℕ) :
    marginalFix (yearly T (Spec.condPD x s)) = yearly T (Spec.marginalPD x s) := by
  unfold marginalFix
  rw [survivalCurve_correct]
  apply List.ext_getElem
  · simp [yearly]
  · intro i h₁ h₂
    have hi : i < T := by simpa [yearly] using h₂
    rcases i with _ | i
    · simp [yearly, Spec.marginalPD, Spec.survival_zero]
    · simp [yearly, Spec.marginalPD, Nat.add_comm 1 i]

theorem discountFix_eq (x : Loan) (T : ℕ) :
    discountFix x.eir T = yearly T (Spec.discount x) := by
  have h := discountFrom_eq (1 / (1 + x.eir)) T 1
  rw [pow_one] at h
  rw [discountFix, h, yearly]
  exact List.map_congr_left fun t _ => by simp [Spec.discount]

/-- Whenever the marginal PD error has no effect on the implemented ECL of an admissible loan,
that ECL is zero, and correcting the discount factors changes nothing. The discount error can
therefore never be shown at engine level with the marginal PD error switched off. -/
theorem discount_error_not_isolable (x : Loan) (hx : Valid x)
    (h : engine marginalFix discountCurve probabilityWeight x = implementedECL x) :
    implementedECL x = 0 ∧ engine marginalCurve discountFix probabilityWeight x = 0 := by
  have hs := averageScenario_valid hx
  set s := averageScenario x with hsdef
  have e₁ : engine marginalFix discountCurve probabilityWeight x
      = ∑ t ∈ Icc 1 x.periods.length, (Spec.period x t).ead * Spec.scenarioLGD x s t *
          Spec.marginalPD x s t * Spec.discount x (t - 1) := by
    change lossLoop x.periods (lgdCurve s x.periods) (marginalFix (hazardCurve s x.periods))
      (discountCurve x.eir x.periods.length) 0 = _
    rw [lgdCurve_correct, hazardCurve_correct, marginalFix_eq, discountCurve_actual,
      lossLoop_adds_up]
  have e₂ : engine marginalCurve discountFix probabilityWeight x
      = ∑ t ∈ Icc 1 x.periods.length, (Spec.period x t).ead * Spec.scenarioLGD x s t *
          (Spec.survival x s t * Spec.condPD x s t) * Spec.discount x t := by
    change lossLoop x.periods (lgdCurve s x.periods) (marginalCurve (hazardCurve s x.periods))
      (discountFix x.eir x.periods.length) 0 = _
    rw [lgdCurve_correct, hazardCurve_correct, marginalCurve_actual, discountFix_eq,
      lossLoop_adds_up]
  have hle : ∀ t ∈ Icc 1 x.periods.length,
      (Spec.period x t).ead * Spec.scenarioLGD x s t *
          (Spec.survival x s t * Spec.condPD x s t) * Spec.discount x (t - 1)
        ≤ (Spec.period x t).ead * Spec.scenarioLGD x s t *
          Spec.marginalPD x s t * Spec.discount x (t - 1) := fun t ht =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (marginal_never_overstated hx hs (Finset.mem_Icc.mp ht).1)
      (mul_nonneg (Spec.period_valid hx.periods_ok t).ead_nonneg
        (Spec.scenarioLGD_nonneg hx.periods_ok hs t))) (Spec.discount_pos hx.eir_nonneg _).le
  rw [e₁, implementedECL_closed_form, ← hsdef] at h
  have hterm := (Finset.sum_eq_sum_iff_of_le hle).mp h.symm
  have hzero : ∀ t ∈ Icc 1 x.periods.length,
      (Spec.period x t).ead * Spec.scenarioLGD x s t *
        (Spec.survival x s t * Spec.condPD x s t) = 0 := by
    intro t ht
    have h₁ := (Finset.mem_Icc.mp ht).1
    have hd := (Spec.discount_pos hx.eir_nonneg (t - 1)).ne'
    have h₂ := mul_right_cancel₀ hd (hterm t ht)
    rw [survival_step x s h₁, Spec.marginalPD] at h₂
    rw [survival_step x s h₁]
    have h₃ : (Spec.period x t).ead * Spec.scenarioLGD x s t * Spec.survival x s (t - 1) *
        (Spec.condPD x s t * Spec.condPD x s t) = 0 := by linear_combination -h₂
    rcases mul_eq_zero.mp h₃ with h₄ | h₄
    · linear_combination (1 - Spec.condPD x s t) * Spec.condPD x s t * h₄
    · rw [mul_self_eq_zero.mp h₄]; ring
  constructor
  · rw [implementedECL_closed_form, ← hsdef]
    exact Finset.sum_eq_zero fun t ht => by rw [hzero t ht, zero_mul]
  · rw [e₂]
    exact Finset.sum_eq_zero fun t ht => by rw [hzero t ht, zero_mul]

/-- Effect of the discount error alone: the ECL of every admissible loan is multiplied by
exactly `1 + r`. -/
theorem discount_error_effect (x : Loan) (hx : Valid x) :
    engine marginalFix discountCurve weightFix x = (1 + x.eir) * specifiedECL x := by
  unfold engine weightFix
  rw [weightedAverage_correct _ _ hx.weights_sum, specifiedECL, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [lgdCurve_correct, hazardCurve_correct, marginalFix_eq, discountCurve_actual,
    lossLoop_adds_up, Spec.scenarioECL, mul_left_comm, Finset.mul_sum (a := 1 + x.eir)]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [discount_factor_overstated x hx.eir_nonneg (Finset.mem_Icc.mp ht).1, Spec.yearLoss]
  ring

/-- Effect of the marginal PD error alone: the ECL is never above the specified one. -/
theorem marginal_error_effect (x : Loan) (hx : Valid x) :
    engine marginalCurve discountFix weightFix x ≤ specifiedECL x := by
  unfold engine weightFix
  rw [weightedAverage_correct _ _ hx.weights_sum, specifiedECL]
  refine List.sum_le_sum fun s hs => ?_
  have hv := hx.scenarios_ok s hs
  rw [lgdCurve_correct, hazardCurve_correct, marginalCurve_actual, discountFix_eq,
    lossLoop_adds_up]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => ?_) hv.weight_nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (marginal_never_overstated hx hv (Finset.mem_Icc.mp ht).1)
    (mul_nonneg (Spec.period_valid hx.periods_ok t).ead_nonneg
      (Spec.scenarioLGD_nonneg hx.periods_ok hv t))) (Spec.discount_pos hx.eir_nonneg t).le

/-- If the averaged scenario makes default certain in year 1, the implemented ECL is zero,
whatever the exposure. -/
theorem certain_default_gives_zero (x : Loan) (h : Spec.condPD x (averageScenario x) 1 = 1) :
    implementedECL x = 0 := by
  rw [implementedECL_closed_form]
  refine Finset.sum_eq_zero fun t ht => ?_
  have h0 : Spec.survival x (averageScenario x) t = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_refl 1, (Finset.mem_Icc.mp ht).1⟩) (by rw [h]; ring)
  rw [h0]; ring

/-! ## 14. Completeness of the findings

With the three proposed corrections, and nothing else changed, the engine meets the
specification. There is therefore no fourth calculation error. Any two of them do not suffice. -/

/-- Only the condition "weights sum to 1" is needed. -/
theorem corrected_engine_eq (x : Loan) (h : (x.scenarios.map Scenario.weight).sum = 1) :
    engine marginalFix discountFix weightFix x = specifiedECL x := by
  unfold engine weightFix
  rw [weightedAverage_correct _ _ h, specifiedECL]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [lgdCurve_correct, hazardCurve_correct, marginalFix_eq, discountFix_eq, lossLoop_correct]

theorem corrected_engine_correct : CorrectECL (engine marginalFix discountFix weightFix) :=
  fun x hx => corrected_engine_eq x hx.weights_sum

theorem all_three_corrections_needed :
    ¬ CorrectECL (engine marginalCurve discountFix weightFix) ∧
    ¬ CorrectECL (engine marginalFix discountCurve weightFix) ∧
    ¬ CorrectECL (engine marginalFix discountFix probabilityWeight) :=
  ⟨fun h => absurd (h loanMarginal loanMarginal_valid) (by decide +kernel),
   fun h => loanDiscount_only_discount_ne (h loanDiscount loanDiscount_valid),
   fun h => absurd (h loanScenario loanScenario_valid) (by decide +kernel)⟩

end IFRS9.Verification

/-! ## 15. Axiom audit -/

section AxiomAudit

-- Counterexamples.lean
#print axioms IFRS9.Counterexamples.engine_eq_implemented
#print axioms IFRS9.Counterexamples.loanMarginal_valid
#print axioms IFRS9.Counterexamples.marginal_component_implemented
#print axioms IFRS9.Counterexamples.marginal_component_specified
#print axioms IFRS9.Counterexamples.marginal_component_wrong
#print axioms IFRS9.Counterexamples.marginal_component_sum
#print axioms IFRS9.Counterexamples.loanMarginal_specified
#print axioms IFRS9.Counterexamples.loanMarginal_implemented
#print axioms IFRS9.Counterexamples.loanMarginal_ne
#print axioms IFRS9.Counterexamples.loanMarginal_difference
#print axioms IFRS9.Counterexamples.loanMarginal_attribution
#print axioms IFRS9.Counterexamples.loanCertainDefault_valid
#print axioms IFRS9.Counterexamples.loanCertainDefault_specified
#print axioms IFRS9.Counterexamples.loanCertainDefault_implemented
#print axioms IFRS9.Counterexamples.loanCertainDefault_ne
#print axioms IFRS9.Counterexamples.loanCertainDefault_attribution
#print axioms IFRS9.Counterexamples.loanDiscount_valid
#print axioms IFRS9.Counterexamples.discount_component_implemented
#print axioms IFRS9.Counterexamples.discount_component_specified
#print axioms IFRS9.Counterexamples.discount_component_wrong
#print axioms IFRS9.Counterexamples.loanDiscount_specified
#print axioms IFRS9.Counterexamples.loanDiscount_implemented
#print axioms IFRS9.Counterexamples.loanDiscount_ne
#print axioms IFRS9.Counterexamples.loanDiscount_difference
#print axioms IFRS9.Counterexamples.loanDiscount_attribution
#print axioms IFRS9.Counterexamples.loanDiscount_only_discount_ne
#print axioms IFRS9.Counterexamples.loanDiscountOnly_valid
#print axioms IFRS9.Counterexamples.loanDiscountOnly_specified
#print axioms IFRS9.Counterexamples.loanDiscountOnly_implemented
#print axioms IFRS9.Counterexamples.loanDiscountOnly_ne
#print axioms IFRS9.Counterexamples.loanDiscountOnly_difference
#print axioms IFRS9.Counterexamples.loanDiscountOnly_attribution
#print axioms IFRS9.Counterexamples.loanScenario_valid
#print axioms IFRS9.Counterexamples.weighting_component_specified
#print axioms IFRS9.Counterexamples.weighting_component_implemented
#print axioms IFRS9.Counterexamples.weighting_component_wrong
#print axioms IFRS9.Counterexamples.loanScenario_specified
#print axioms IFRS9.Counterexamples.loanScenario_implemented
#print axioms IFRS9.Counterexamples.loanScenario_ne
#print axioms IFRS9.Counterexamples.loanScenario_difference
#print axioms IFRS9.Counterexamples.loanScenario_attribution
#print axioms IFRS9.Counterexamples.loanCap_valid
#print axioms IFRS9.Counterexamples.loanCap_specified
#print axioms IFRS9.Counterexamples.loanCap_implemented
#print axioms IFRS9.Counterexamples.loanCap_ne
#print axioms IFRS9.Counterexamples.loanCap_difference
#print axioms IFRS9.Counterexamples.loanCap_attribution
#print axioms IFRS9.Counterexamples.weighting_component_overstates_exampleC
#print axioms IFRS9.Counterexamples.loanCancel_valid
#print axioms IFRS9.Counterexamples.loanCancel_agrees
#print axioms IFRS9.Counterexamples.workedA_implemented
#print axioms IFRS9.Counterexamples.workedB_implemented
#print axioms IFRS9.Counterexamples.workedC_implemented
#print axioms IFRS9.Counterexamples.worked_reported
#print axioms IFRS9.Counterexamples.workedD_ne
#print axioms IFRS9.Counterexamples.portfolio_specified
#print axioms IFRS9.Counterexamples.portfolio_implemented
#print axioms IFRS9.Counterexamples.portfolio_ne
#print axioms IFRS9.Counterexamples.workedA_effects
#print axioms IFRS9.Counterexamples.workedB_effects
#print axioms IFRS9.Counterexamples.workedC_effects
#print axioms IFRS9.Counterexamples.quoted_percentages
#print axioms IFRS9.Counterexamples.methodology_tables
#print axioms IFRS9.Counterexamples.invalid_input_gets_a_result
#print axioms IFRS9.Counterexamples.exampleD_does_not_test_rounding_order

-- Verification.lean
#print axioms IFRS9.Verification.stress_eq
#print axioms IFRS9.Verification.hazardCurve_correct
#print axioms IFRS9.Verification.lgdCurve_correct
#print axioms IFRS9.Verification.stress_cap
#print axioms IFRS9.Verification.survivalCurve_correct
#print axioms IFRS9.Verification.marginalCurve_actual
#print axioms IFRS9.Verification.marginalCurve_factor
#print axioms IFRS9.Verification.marginalCurve_not_correct
#print axioms IFRS9.Verification.discountCurve_actual
#print axioms IFRS9.Verification.discount_factor_overstated
#print axioms IFRS9.Verification.discountCurve_correct_at_zero_eir
#print axioms IFRS9.Verification.discountCurve_not_correct
#print axioms IFRS9.Verification.lossLoop_adds_up
#print axioms IFRS9.Verification.lossLoop_correct
#print axioms IFRS9.Verification.scenarioLoss_actual
#print axioms IFRS9.Verification.scenarioLoss_not_correct
#print axioms IFRS9.Verification.weightedAverage_correct
#print axioms IFRS9.Verification.probabilityWeight_not_correct
#print axioms IFRS9.Verification.averageScenario_valid
#print axioms IFRS9.Verification.implementedECL_closed_form
#print axioms IFRS9.Verification.implementedECL_not_correct
#print axioms IFRS9.Verification.implementedECL_nonneg_for
#print axioms IFRS9.Verification.implementedECL_nonneg
#print axioms IFRS9.Verification.implementedECL_zeroEAD
#print axioms IFRS9.Verification.implementedECL_zeroLGD
#print axioms IFRS9.Verification.implementedECL_zeroPD
#print axioms IFRS9.Verification.portfolio_adds_up
#print axioms IFRS9.Verification.portfolio_correct_if_loans_correct
#print axioms IFRS9.Verification.portfolio_not_correct
#print axioms IFRS9.Verification.report_correct
#print axioms IFRS9.Verification.report_portfolio_rounds_once
#print axioms IFRS9.Verification.hazardCurve_in_unit
#print axioms IFRS9.Verification.lgdCurve_in_unit
#print axioms IFRS9.Verification.survivalCurve_in_unit
#print axioms IFRS9.Verification.marginalCurve_in_unit
#print axioms IFRS9.Verification.discountCurve_in_unit
#print axioms IFRS9.Verification.marginal_never_overstated
#print axioms IFRS9.Verification.discount_never_understated
#print axioms IFRS9.Verification.marginalCurve_sum_not_correct
#print axioms IFRS9.Verification.zero_weight_no_effect
#print axioms IFRS9.Verification.repaid_only_year_one
#print axioms IFRS9.Verification.marginal_and_discount_errors_cancel
#print axioms IFRS9.Verification.marginalFix_eq
#print axioms IFRS9.Verification.discountFix_eq
#print axioms IFRS9.Verification.discount_error_not_isolable
#print axioms IFRS9.Verification.discount_error_effect
#print axioms IFRS9.Verification.marginal_error_effect
#print axioms IFRS9.Verification.certain_default_gives_zero
#print axioms IFRS9.Verification.corrected_engine_eq
#print axioms IFRS9.Verification.corrected_engine_correct
#print axioms IFRS9.Verification.all_three_corrections_needed

-- Specification.lean: worked examples and required properties of the specification itself
#print axioms IFRS9.Examples.exampleA_ecl
#print axioms IFRS9.Examples.exampleB_ecl
#print axioms IFRS9.Examples.exampleC_ecl
#print axioms IFRS9.Examples.exampleD_portfolio
#print axioms IFRS9.Examples.examples_reported
#print axioms IFRS9.Examples.exampleA_discount
#print axioms IFRS9.Examples.exampleA_marginal
#print axioms IFRS9.Examples.exampleA_scenarios
#print axioms IFRS9.Spec.sum_marginalPD
#print axioms IFRS9.specifiedECL_nonneg
#print axioms IFRS9.specifiedECL_zeroEAD
#print axioms IFRS9.specifiedECL_zeroLGD
#print axioms IFRS9.specifiedECL_zeroPD

end AxiomAudit
