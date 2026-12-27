/-
  Implementation_Buggy.lean: executable ECL engine, original version.

  Works on whole yearly curves with running values and accumulators.
  `Specification` is imported for the input structures only.
-/
import Specification

namespace IFRS9.Buggy

/-- Apply a scenario multiplier and cap the result at 100%. -/
def stress (multiplier value : ℚ) : ℚ :=
  let v := multiplier * value
  if 1 < v then 1 else v

/-- Conditional PD for each year under a scenario. -/
def hazardCurve (s : Scenario) (ps : List Period) : List ℚ :=
  ps.map fun p => stress s.pdMult p.pd

/-- LGD for each year under a scenario. -/
def lgdCurve (s : Scenario) (ps : List Period) : List ℚ :=
  ps.map fun p => stress s.lgdMult p.lgd

/-- Survival probability for each year, carried forward from `alive`. -/
def survivalCurve (alive : ℚ) : List ℚ → List ℚ
  | [] => []
  | h :: hs =>
    let next := alive - alive * h
    next :: survivalCurve next hs

/-- Marginal PD for each year: survival times conditional PD. -/
def marginalCurve (hazards : List ℚ) : List ℚ :=
  List.zipWith (· * ·) (survivalCurve 1 hazards) hazards

/-- Running discount factors: start at `df` and multiply by `v` each year. -/
def discountFrom (v df : ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => df :: discountFrom v (df * v) n

/-- Discount factor for each year of the horizon. -/
def discountCurve (eir : ℚ) (years : ℕ) : List ℚ :=
  discountFrom (1 / (1 + eir)) 1 years

/-- Add up exposure × LGD × marginal PD × discount factor over the years. -/
def lossLoop : List Period → List ℚ → List ℚ → List ℚ → ℚ → ℚ
  | p :: ps, l :: ls, m :: ms, d :: ds, total =>
    lossLoop ps ls ms ds (total + p.ead * l * m * d)
  | _, _, _, _, total => total

/-- Lifetime loss of a loan under one scenario. -/
def scenarioLoss (eir : ℚ) (ps : List Period) (s : Scenario) : ℚ :=
  lossLoop ps (lgdCurve s ps) (marginalCurve (hazardCurve s ps)) (discountCurve eir ps.length) 0

/-- Average of `f` over the scenarios, using the scenario weights. -/
def weightedAverage (f : Scenario → ℚ) (ss : List Scenario) : ℚ :=
  ss.foldl (fun acc s => acc + s.weight * f s) 0 / ss.foldl (fun acc s => acc + s.weight) 0

/-- Probability-weighted result over all scenarios. -/
def probabilityWeight (loss : Scenario → ℚ) (ss : List Scenario) : ℚ :=
  loss ⟨1, weightedAverage Scenario.pdMult ss, weightedAverage Scenario.lgdMult ss⟩

/-- Unrounded ECL of one loan. -/
def implementedECL (x : Loan) : ℚ :=
  probabilityWeight (scenarioLoss x.eir x.periods) x.scenarios

/-- Unrounded ECL of a portfolio. -/
def implementedPortfolioECL (xs : List Loan) : ℚ :=
  xs.foldl (fun acc x => acc + implementedECL x) 0

/-- Round half up to two decimals, using integer division. -/
def report (q : ℚ) : ℚ :=
  mkRat ((200 * q.num + q.den) / (2 * q.den)) 100

end IFRS9.Buggy
