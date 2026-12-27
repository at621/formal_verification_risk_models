/-
  Specification.lean: formal mathematical specification of METHODOLOGY.md v1.0.

  Written from the methodology only. No implementation existed when this file was frozen.
  All arithmetic is exact, over the rational numbers (REQ-013).
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

namespace IFRS9

/-! ## Input structures (REQ-001) -/

/-- Loan inputs for one year. -/
structure Period where
  ead : ℚ
  pd  : ℚ
  lgd : ℚ
  deriving DecidableEq, Repr

/-- One macroeconomic scenario: weight `w`, PD multiplier `κ`, LGD multiplier `λ`. -/
structure Scenario where
  weight  : ℚ
  pdMult  : ℚ
  lgdMult : ℚ
  deriving DecidableEq, Repr

/-- One loan. `periods` holds years 1, 2, … in order. -/
structure Loan where
  eir       : ℚ
  periods   : List Period
  scenarios : List Scenario
  deriving DecidableEq, Repr

/-! ## Validity predicates (REQ-001, REQ-002, REQ-003) -/

/-- REQ-002, for one year. -/
structure ValidPeriod (p : Period) : Prop where
  ead_nonneg : 0 ≤ p.ead
  pd_nonneg  : 0 ≤ p.pd
  pd_le_one  : p.pd ≤ 1
  lgd_nonneg : 0 ≤ p.lgd
  lgd_le_one : p.lgd ≤ 1

/-- REQ-003, for one scenario. -/
structure ValidScenario (s : Scenario) : Prop where
  weight_nonneg  : 0 ≤ s.weight
  pdMult_nonneg  : 0 ≤ s.pdMult
  lgdMult_nonneg : 0 ≤ s.lgdMult

/-- Validity for a horizon of `T` years. -/
structure ValidFor (T : ℕ) (x : Loan) : Prop where
  horizon       : x.periods.length = T
  eir_nonneg    : 0 ≤ x.eir
  periods_ok    : ∀ p ∈ x.periods, ValidPeriod p
  two_scenarios : 2 ≤ x.scenarios.length
  scenarios_ok  : ∀ s ∈ x.scenarios, ValidScenario s
  weights_sum   : (x.scenarios.map Scenario.weight).sum = 1

/-- REQ-001: the approved horizon is two years. -/
def approvedHorizon : ℕ := 2

/-- Admissible input under the approved methodology. -/
abbrev Valid (x : Loan) : Prop := ValidFor approvedHorizon x

instance (p : Period) : Decidable (ValidPeriod p) :=
  decidable_of_iff (0 ≤ p.ead ∧ 0 ≤ p.pd ∧ p.pd ≤ 1 ∧ 0 ≤ p.lgd ∧ p.lgd ≤ 1)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

instance (s : Scenario) : Decidable (ValidScenario s) :=
  decidable_of_iff (0 ≤ s.weight ∧ 0 ≤ s.pdMult ∧ 0 ≤ s.lgdMult)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

instance (T : ℕ) (x : Loan) : Decidable (ValidFor T x) :=
  decidable_of_iff
    (x.periods.length = T ∧ 0 ≤ x.eir ∧ (∀ p ∈ x.periods, ValidPeriod p) ∧
      2 ≤ x.scenarios.length ∧ (∀ s ∈ x.scenarios, ValidScenario s) ∧
      (x.scenarios.map Scenario.weight).sum = 1)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/-! ## Mathematical functions -/

namespace Spec

/-- Inputs for year `t`, counted from 1 (methodology section 4). -/
def period (x : Loan) (t : ℕ) : Period := x.periods.getD (t - 1) ⟨0, 0, 0⟩

/-- REQ-004: `h_{s,t} = min(1, κ_s · PD_t)`. -/
def condPD (x : Loan) (s : Scenario) (t : ℕ) : ℚ := min 1 (s.pdMult * (period x t).pd)

/-- REQ-005: `L_{s,t} = min(1, λ_s · LGD_t)`. -/
def scenarioLGD (x : Loan) (s : Scenario) (t : ℕ) : ℚ := min 1 (s.lgdMult * (period x t).lgd)

/-- REQ-006: `S_{s,t} = ∏_{k=1}^{t} (1 - h_{s,k})`, so `S_{s,0} = 1`. -/
def survival (x : Loan) (s : Scenario) (t : ℕ) : ℚ := ∏ k ∈ Finset.Icc 1 t, (1 - condPD x s k)

/-- REQ-007: `m_{s,t} = S_{s,t-1} · h_{s,t}`. -/
def marginalPD (x : Loan) (s : Scenario) (t : ℕ) : ℚ := survival x s (t - 1) * condPD x s t

/-- REQ-008: `DF_t = 1 / (1 + r)^t`. -/
def discount (x : Loan) (t : ℕ) : ℚ := 1 / (1 + x.eir) ^ t

/-- REQ-009: `EL_{s,t} = EAD_t · L_{s,t} · m_{s,t} · DF_t`. -/
def yearLoss (x : Loan) (s : Scenario) (t : ℕ) : ℚ :=
  (period x t).ead * scenarioLGD x s t * marginalPD x s t * discount x t

/-- REQ-010: `ECL_s = ∑_{t=1}^{T} EL_{s,t}`. -/
def scenarioECL (x : Loan) (s : Scenario) : ℚ :=
  ∑ t ∈ Finset.Icc 1 x.periods.length, yearLoss x s t

end Spec

/-- REQ-011: `ECL = ∑_s w_s · ECL_s`. -/
def specifiedECL (x : Loan) : ℚ :=
  (x.scenarios.map fun s => s.weight * Spec.scenarioECL x s).sum

/-- REQ-012: `ECL^portfolio = ∑_i ECL^(i)`. -/
def specifiedPortfolioECL (xs : List Loan) : ℚ := (xs.map specifiedECL).sum

/-- REQ-014: round half up to two decimals. -/
def specifiedReport (q : ℚ) : ℚ := (⌊100 * q + 1 / 2⌋ : ℚ) / 100

/-! ## Correctness properties an engine must satisfy

Stated once here and applied unchanged to every implementation. -/

/-- The general correctness property. -/
def CorrectECL (f : Loan → ℚ) : Prop := ∀ x, Valid x → f x = specifiedECL x

/-- REQ-015: ECL is never negative. -/
def NonNegativeECL (f : Loan → ℚ) : Prop := ∀ x, Valid x → 0 ≤ f x

/-- REQ-016: zero EAD in every year gives zero ECL. -/
def ZeroEAD (f : Loan → ℚ) : Prop := ∀ x, Valid x → (∀ p ∈ x.periods, p.ead = 0) → f x = 0

/-- REQ-016: zero LGD in every year gives zero ECL. -/
def ZeroLGD (f : Loan → ℚ) : Prop := ∀ x, Valid x → (∀ p ∈ x.periods, p.lgd = 0) → f x = 0

/-- REQ-016: zero PD in every year gives zero ECL. -/
def ZeroPD (f : Loan → ℚ) : Prop := ∀ x, Valid x → (∀ p ∈ x.periods, p.pd = 0) → f x = 0

/-! ## Invariants of the specification itself (REQ-015, REQ-016) -/

namespace Spec

variable {T : ℕ} {x : Loan} {s : Scenario}

theorem period_valid (hx : ∀ p ∈ x.periods, ValidPeriod p) (t : ℕ) :
    ValidPeriod (period x t) := by
  unfold period
  rw [List.getD_eq_getElem?_getD]
  by_cases h : t - 1 < x.periods.length
  · rw [List.getElem?_eq_getElem h]
    exact hx _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]
    constructor <;> simp

theorem condPD_nonneg (hx : ∀ p ∈ x.periods, ValidPeriod p) (hs : ValidScenario s) (t : ℕ) :
    0 ≤ condPD x s t :=
  le_min zero_le_one (mul_nonneg hs.pdMult_nonneg (period_valid hx t).pd_nonneg)

theorem condPD_le_one (t : ℕ) : condPD x s t ≤ 1 := min_le_left _ _

theorem scenarioLGD_nonneg (hx : ∀ p ∈ x.periods, ValidPeriod p) (hs : ValidScenario s) (t : ℕ) :
    0 ≤ scenarioLGD x s t :=
  le_min zero_le_one (mul_nonneg hs.lgdMult_nonneg (period_valid hx t).lgd_nonneg)

theorem scenarioLGD_le_one (t : ℕ) : scenarioLGD x s t ≤ 1 := min_le_left _ _

theorem survival_zero : survival x s 0 = 1 := by simp [survival]

theorem survival_succ (t : ℕ) :
    survival x s (t + 1) = survival x s t * (1 - condPD x s (t + 1)) := by
  unfold survival
  rw [Finset.prod_Icc_succ_top (by omega)]

theorem survival_nonneg (t : ℕ) : 0 ≤ survival x s t :=
  Finset.prod_nonneg fun _ _ => sub_nonneg.mpr (condPD_le_one _)

theorem survival_le_one (hx : ∀ p ∈ x.periods, ValidPeriod p) (hs : ValidScenario s) (t : ℕ) :
    survival x s t ≤ 1 := by
  induction t with
  | zero => exact survival_zero.le
  | succ n ih =>
    rw [survival_succ]
    exact (mul_le_of_le_one_right (survival_nonneg n)
      (sub_le_self _ (condPD_nonneg hx hs (n + 1)))).trans ih

theorem marginalPD_nonneg (hx : ∀ p ∈ x.periods, ValidPeriod p) (hs : ValidScenario s) (t : ℕ) :
    0 ≤ marginalPD x s t :=
  mul_nonneg (survival_nonneg _) (condPD_nonneg hx hs t)

theorem marginalPD_le_one (hx : ∀ p ∈ x.periods, ValidPeriod p) (hs : ValidScenario s) (t : ℕ) :
    marginalPD x s t ≤ 1 :=
  (mul_le_of_le_one_right (survival_nonneg _) (condPD_le_one t)).trans (survival_le_one hx hs _)

/-- REQ-015: marginal PDs over `T` years add up to `1 - S_{s,T}`. -/
theorem sum_marginalPD (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, marginalPD x s t = 1 - survival x s T := by
  induction T with
  | zero => simp [survival]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, survival_succ]
    simp only [marginalPD, Nat.add_sub_cancel]
    ring

theorem discount_pos (hr : 0 ≤ x.eir) (t : ℕ) : 0 < discount x t := by
  unfold discount; positivity

theorem discount_le_one (hr : 0 ≤ x.eir) (t : ℕ) : discount x t ≤ 1 := by
  unfold discount
  exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)

theorem yearLoss_nonneg (hr : 0 ≤ x.eir) (hx : ∀ p ∈ x.periods, ValidPeriod p)
    (hs : ValidScenario s) (t : ℕ) : 0 ≤ yearLoss x s t :=
  mul_nonneg (mul_nonneg (mul_nonneg (period_valid hx t).ead_nonneg (scenarioLGD_nonneg hx hs t))
    (marginalPD_nonneg hx hs t)) (discount_pos hr t).le

theorem scenarioECL_nonneg (hr : 0 ≤ x.eir) (hx : ∀ p ∈ x.periods, ValidPeriod p)
    (hs : ValidScenario s) : 0 ≤ scenarioECL x s :=
  Finset.sum_nonneg fun t _ => yearLoss_nonneg hr hx hs t

end Spec

theorem specifiedECL_nonneg : NonNegativeECL specifiedECL := by
  intro x hx
  apply List.sum_nonneg
  intro v hv
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (hx.scenarios_ok s hs).weight_nonneg
    (Spec.scenarioECL_nonneg hx.eir_nonneg hx.periods_ok (hx.scenarios_ok s hs))

/-- If every yearly loss is zero in every scenario, ECL is zero. -/
theorem specifiedECL_eq_zero_of_yearLoss {x : Loan}
    (h : ∀ s t, Spec.yearLoss x s t = 0) : specifiedECL x = 0 := by
  simp [specifiedECL, Spec.scenarioECL, h]

theorem Spec.period_prop {x : Loan} {P : Period → Prop} (h0 : P ⟨0, 0, 0⟩)
    (h : ∀ p ∈ x.periods, P p) (t : ℕ) : P (Spec.period x t) := by
  unfold Spec.period
  rw [List.getD_eq_getElem?_getD]
  by_cases ht : t - 1 < x.periods.length
  · rw [List.getElem?_eq_getElem ht]; exact h _ (List.getElem_mem ht)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt ht)]; exact h0

theorem specifiedECL_zeroEAD : ZeroEAD specifiedECL := fun x _ h =>
  specifiedECL_eq_zero_of_yearLoss fun s t => by
    simp [Spec.yearLoss, Spec.period_prop (P := fun p => p.ead = 0) rfl h t]

theorem specifiedECL_zeroLGD : ZeroLGD specifiedECL := fun x _ h =>
  specifiedECL_eq_zero_of_yearLoss fun s t => by
    simp [Spec.yearLoss, Spec.scenarioLGD, Spec.period_prop (P := fun p => p.lgd = 0) rfl h t]

theorem specifiedECL_zeroPD : ZeroPD specifiedECL := fun x _ h =>
  specifiedECL_eq_zero_of_yearLoss fun s t => by
    simp [Spec.yearLoss, Spec.marginalPD, Spec.condPD,
      Spec.period_prop (P := fun p => p.pd = 0) rfl h t]

/-! ## Worked examples (methodology section 10)

Expected values were calculated outside Lean by `tools/worked_examples.py`. -/

namespace Examples

def upside   : Scenario := ⟨25/100, 8/10, 9/10⟩
def base     : Scenario := ⟨50/100, 1, 1⟩
def downside : Scenario := ⟨25/100, 15/10, 12/10⟩

def exampleA : Loan :=
  ⟨5/100, [⟨1000000, 2/100, 45/100⟩, ⟨800000, 3/100, 45/100⟩], [upside, base, downside]⟩

def exampleB : Loan :=
  ⟨10/100, [⟨100000, 40/100, 90/100⟩, ⟨100000, 50/100, 90/100⟩],
    [⟨6/10, 1, 1⟩, ⟨4/10, 3, 125/100⟩]⟩

def exampleC : Loan :=
  ⟨0, [⟨10000, 10/100, 50/100⟩, ⟨10000, 20/100, 50/100⟩], [⟨1/2, 1, 1⟩, ⟨1/2, 2, 1⟩]⟩

theorem exampleA_valid : Valid exampleA := by decide +kernel
theorem exampleB_valid : Valid exampleB := by decide +kernel
theorem exampleC_valid : Valid exampleC := by decide +kernel

theorem exampleA_discount :
    Spec.discount exampleA 1 = 20/21 ∧ Spec.discount exampleA 2 = 400/441 := by decide +kernel
theorem exampleA_marginal :
    Spec.marginalPD exampleA upside 2 = 23616/1000000 ∧
    Spec.marginalPD exampleA base 2 = 294/10000 ∧
    Spec.marginalPD exampleA downside 2 = 4365/100000 := by decide +kernel
theorem exampleA_scenarios :
    Spec.scenarioECL exampleA upside = 3212352/245 ∧
    Spec.scenarioECL exampleA base = 127200/7 ∧
    Spec.scenarioECL exampleA downside = 1594080/49 := by decide +kernel
theorem exampleA_ecl : specifiedECL exampleA = 717384/35 := by decide +kernel
theorem exampleB_ecl : specifiedECL exampleB = 8396000/121 := by decide +kernel
theorem exampleC_ecl : specifiedECL exampleC = 2000 := by decide +kernel
theorem exampleD_portfolio :
    specifiedPortfolioECL [exampleA, exampleB, exampleC] = 389133464/4235 := by decide +kernel
theorem examples_reported :
    specifiedReport (specifiedECL exampleA) = 2049669/100 ∧
    specifiedReport (specifiedECL exampleB) = 6938843/100 ∧
    specifiedReport (specifiedECL exampleC) = 2000 ∧
    specifiedReport (specifiedPortfolioECL [exampleA, exampleB, exampleC]) = 9188512/100 := by
  decide +kernel

end Examples

end IFRS9
