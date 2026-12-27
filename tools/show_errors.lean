/- Prints the errors in the original engine: values calculated by Lean, then the proved disproofs.
   Run:  bash tools/lean.sh lake env lean tools/show_errors.lean -/
import Verification_Fixed
import TestCases
open IFRS9 Counterexamples TestCases

def list (xs : List ℚ) : String := ", ".intercalate (xs.map (showDecimal 6))

/-- `required`, `original` and `corrected` are calculated by Lean; the verdicts compare exactly. -/
def entry (title input : String) (required original corrected : List ℚ) : IO Unit := do
  IO.println title
  IO.println s!"  Input:             {input}"
  IO.println s!"  Specification:     {list required}"
  IO.println s!"  Original engine:   {list original}   equal: {decide (original = required)}"
  IO.println s!"  Corrected engine:  {list corrected}   equal: {decide (corrected = required)}\n"

def base : Scenario := ⟨1/2, 1, 1⟩

#eval show IO Unit from do
  IO.println "PART 1: VALUES CALCULATED BY LEAN\n"
  entry "ERROR 1 (IVF-1, REQ-007): marginal PD, function marginalCurve"
    "conditional PD 10% in year 1 and 20% in year 2"
    [Spec.marginalPD loanMarginal base 1, Spec.marginalPD loanMarginal base 2]
    (Buggy.marginalCurve [10/100, 20/100]) (Fixed.marginalCurve [10/100, 20/100])
  entry "ERROR 2 (IVF-2, REQ-008): discount factor, function discountCurve"
    "EIR 5%, years 1 and 2"
    [Spec.discount loanDiscount 1, Spec.discount loanDiscount 2]
    (Buggy.discountCurve (5/100) 2) (Fixed.discountCurve (5/100) 2)
  entry "ERROR 3 (IVF-3, REQ-011): scenario weighting, function probabilityWeight"
    "correct scenario ECLs of loanScenario, weights 50% and 50%"
    [specifiedECL loanScenario]
    [Buggy.probabilityWeight (Spec.scenarioECL loanScenario) loanScenario.scenarios]
    [Fixed.probabilityWeight (Spec.scenarioECL loanScenario) loanScenario.scenarios]
  entry "RESULT: ECL of the methodology's Example A, all three errors together"
    "see METHODOLOGY.md, section 10"
    [specifiedECL Examples.exampleA] [Buggy.implementedECL Examples.exampleA]
    [Fixed.fixedECL Examples.exampleA]
  IO.println "PART 2: DISPROOFS ACCEPTED BY LEAN  (¬ means \"it is not true that\", ∀ means \"for every\")\n"

#check @Verification.marginalCurve_not_correct
#check @Verification.discountCurve_not_correct
#check @Verification.probabilityWeight_not_correct
#check @Verification.scenarioLoss_not_correct
#check @Verification.implementedECL_not_correct
#check @Verification.portfolio_not_correct
#check @Verification.marginalCurve_sum_not_correct

#eval IO.println "\nPART 3: PROOF ACCEPTED BY LEAN FOR THE CORRECTED ENGINE\n"
#check @VerificationFixed.fixedECL_eq_specifiedECL
