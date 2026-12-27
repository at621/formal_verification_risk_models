/- Shows that the test used in AxiomAudit.lean catches `sorry` and `native_decide`.
   The two false or unproved statements below are planted on purpose and used nowhere else. -/
import Specification
open Lean
theorem planted_sorry : (1:ℚ) = 2 := by sorry
theorem planted_native : (1:ℚ) + 1 = 2 := by native_decide
run_cmd do
  for n in [``planted_sorry, ``planted_native] do
    let bad := (← collectAxioms n).toList.filter fun a =>
      !([``propext, ``Classical.choice, ``Quot.sound].contains a)
    if bad.isEmpty then throwError "SELF-TEST FAILED: {n} was not detected"
    logInfo m!"SELF-TEST PASSED: {n} would be rejected because of {bad}"
