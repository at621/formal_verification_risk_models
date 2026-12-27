/-
  AxiomAudit.lean: integrity checks. The build fails if any of them fails.

  1. Every declaration in the project depends only on Lean's three standard axioms.
     `sorry` would show up as `sorryAx`, and `native_decide` as an additional axiom.
  2. Neither engine uses the specification's calculation functions, directly or indirectly.
  3. The axioms of the main theorems are printed one by one.
-/
import Verification_Fixed

open Lean

namespace IFRS9.Audit

def projectModules : List Name :=
  [`Specification, `Implementation_Buggy, `EngineCounterexamples, `Verification,
   `Implementation_Fixed, `Verification_Fixed]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i => if projectModules.contains env.header.moduleNames[i.toNat]! then acc.push n else acc
    | none => acc
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for n in names do
    if let some (.axiomInfo _) := env.find? n then throwError "axiom declared in the project: {n}"
    if let some (.thmInfo _) := env.find? n then
      unless n.isInternal do theorems := theorems + 1
    for a in ← collectAxioms n do
      unless standardAxioms.contains a do throwError "{n} depends on {a}"
      used := used.insert a
  if theorems = 0 then throwError "audit found no theorems"
  logInfo m!"AXIOM AUDIT PASSED: {names.size} declarations checked, including {theorems} theorems. Axioms used: {used.toList}"

/-- Everything a definition refers to, directly or indirectly. -/
partial def reachable (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then reachable env rest seen else
      let next := match env.find? n with
        | some c => c.getUsedConstantsAsSet.toList
        | none => []
      reachable env (next ++ rest) (seen.insert n)

run_cmd do
  let env ← getEnv
  let forbidden (n : Name) : Bool :=
    (`IFRS9.Spec).isPrefixOf n || [``specifiedECL, ``specifiedPortfolioECL, ``specifiedReport].contains n
  -- Self-test: the check must be able to see a dependency on the specification.
  unless (reachable env [``specifiedPortfolioECL]).toList.any (· == ``Spec.survival) do
    throwError "the independence check does not work"
  for f in [``Buggy.implementedPortfolioECL, ``Buggy.report, ``Fixed.fixedPortfolioECL, ``Fixed.report] do
    let hits := (reachable env [f]).toList.filter forbidden
    unless hits.isEmpty do throwError "{f} uses the specification: {hits}"
    logInfo m!"INDEPENDENCE CHECK PASSED: {f} does not use the specification"

end IFRS9.Audit

-- The main theorem, restated so that the log shows exactly what was proved.
example : ∀ x, IFRS9.Valid x → IFRS9.Fixed.fixedECL x = IFRS9.specifiedECL x :=
  IFRS9.VerificationFixed.fixedECL_eq_specifiedECL
#check @IFRS9.VerificationFixed.fixedECL_eq_specifiedECL
#check @IFRS9.Verification.implementedECL_not_correct

section
open IFRS9.VerificationFixed
#print axioms hazardCurve_correct
#print axioms lgdCurve_correct
#print axioms survivalCurve_correct
#print axioms marginalCurve_correct
#print axioms discountCurve_correct
#print axioms scenarioLoss_correct
#print axioms probabilityWeight_correct
#print axioms fixedECL_correct_any_horizon
#print axioms fixedECL_eq_specifiedECL
#print axioms fixedECL_correct
#print axioms validity_is_needed
#print axioms portfolio_correct
#print axioms report_correct
#print axioms reported_portfolio_correct
#print axioms fixedECL_nonneg
#print axioms fixedECL_zeroEAD
#print axioms fixedECL_zeroLGD
#print axioms fixedECL_zeroPD
#print axioms stress_cap
#print axioms hazardCurve_in_unit
#print axioms lgdCurve_in_unit
#print axioms survivalCurve_in_unit
#print axioms marginalCurve_in_unit
#print axioms discountCurve_in_unit
#print axioms zero_weight_no_effect
#print axioms repaid_only_year_one
#print axioms marginalCurve_sum_correct
#print axioms counterexamples_resolved
#print axioms worked_examples
#print axioms IFRS9.Verification.implementedECL_not_correct
#print axioms IFRS9.Verification.marginalCurve_not_correct
#print axioms IFRS9.Verification.discountCurve_not_correct
#print axioms IFRS9.Verification.probabilityWeight_not_correct
end
