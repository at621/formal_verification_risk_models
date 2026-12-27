/-
  TestCases.lean: numerical testing and portfolio reconciliation.

  Reads data/synthetic_portfolio.csv, rejects any row that is not `Valid`, runs the
  specification and an implementation on every loan with exact fractions, and writes a CSV.

  Run:  lake env lean --run lean/TestCases.lean buggy         writes data/reconciliation.csv
        lake env lean --run lean/TestCases.lean fixed         writes data/reconciliation_fixed.csv
        lake env lean --run lean/TestCases.lean attribution   effect of each error on its own

  This is numerical testing. It says something about the loans in the file and nothing
  about other loans; the general statements are in the Verification files.
-/
import Specification
import Implementation_Buggy
import Implementation_Fixed
import EngineCounterexamples

namespace IFRS9.TestCases

open IFRS9.Counterexamples (engine marginalFix discountFix weightFix)

/-! ## Exact decimal input and output -/

def parseNat (s : String) : Option ℕ :=
  if s.isEmpty then none else s.toNat?

/-- Reads a plain non-negative decimal such as `0.0234` as an exact fraction. -/
def parseDecimal (s : String) : Option ℚ :=
  match s.splitOn "." with
  | [a] => (parseNat a).map fun n => (n : ℚ)
  | [a, b] => do
    let whole ← parseNat a
    let frac ← parseNat b
    return (whole : ℚ) + mkRat frac (10 ^ b.length)
  | _ => none

/-- Decimal text with `places` digits, rounded half away from zero. For display only. -/
def showDecimal (places : ℕ) (q : ℚ) : String :=
  let scaled := (2 * q.num.natAbs * 10 ^ places + q.den) / (2 * q.den)
  let digits := toString (scaled % 10 ^ places)
  let sign := if q < 0 ∧ scaled ≠ 0 then "-" else ""
  s!"{sign}{scaled / 10 ^ places}.{"".pushn '0' (places - digits.length)}{digits}"

structure Row where
  id       : String
  caseType : String
  loan     : Loan

def parseRow (line : String) : Except String Row := do
  let cells := line.splitOn ","
  let num (i : ℕ) : Except String ℚ :=
    match parseDecimal (cells.getD i "") with
    | some v => .ok v
    | none => .error s!"column {i + 1} is missing or not a number: {line}"
  if cells.length ≠ 19 then throw s!"expected 19 columns, found {cells.length}: {line}"
  let y1 : Period := ⟨← num 4, ← num 5, ← num 6⟩
  let y2 : Period := ⟨← num 7, ← num 8, ← num 9⟩
  let s1 : Scenario := ⟨← num 10, ← num 11, ← num 12⟩
  let s2 : Scenario := ⟨← num 13, ← num 14, ← num 15⟩
  let rest ← if cells.getD 16 "" = "" then pure [] else do
    let s3 : Scenario := ⟨← num 16, ← num 17, ← num 18⟩
    pure [s3]
  let loan : Loan := ⟨← num 3, [y1, y2], s1 :: s2 :: rest⟩
  if Valid loan then return ⟨cells.getD 0 "", cells.getD 2 "", loan⟩
  else throw s!"input violates REQ-001, REQ-002 or REQ-003: {line}"

/-- Inputs that violate the methodology are recognised as invalid. -/
example : ¬ Valid ⟨5/100, [⟨100, 12/10, 1/2⟩, ⟨100, 1/10, 1/2⟩], [⟨1/2, 1, 1⟩, ⟨1/2, 1, 1⟩]⟩ := by
  decide +kernel  -- PD above 100%
example : ¬ Valid ⟨5/100, [⟨100, 1/10, 1/2⟩, ⟨100, 1/10, 1/2⟩], [⟨1/2, 1, 1⟩, ⟨1/3, 1, 1⟩]⟩ := by
  decide +kernel  -- weights do not sum to 1
example : ¬ Valid ⟨5/100, [⟨100, 1/10, 1/2⟩], [⟨1/2, 1, 1⟩, ⟨1/2, 1, 1⟩]⟩ := by
  decide +kernel  -- only one year

-- The loader accepts a correct row and rejects faulty ones. Checked on every build.
def accepted (line : String) : Bool := (parseRow line).isOk
#guard accepted "T1,Test,test,0.05,100,0.02,0.45,80,0.03,0.45,0.25,0.8,0.9,0.5,1,1,0.25,1.5,1.2"
#guard accepted "T2,Test,test,0.05,100,0.02,0.45,80,0.03,0.45,0.5,0.8,0.9,0.5,1,1,,,"
#guard !accepted "T3,Test,test,0.05,100,,0.45,80,0.03,0.45,0.25,0.8,0.9,0.5,1,1,0.25,1.5,1.2"      -- PD missing
#guard !accepted "T4,Test,test,0.05,100,1.02,0.45,80,0.03,0.45,0.25,0.8,0.9,0.5,1,1,0.25,1.5,1.2"  -- PD above 1
#guard !accepted "T5,Test,test,0.05,-100,0.02,0.45,80,0.03,0.45,0.25,0.8,0.9,0.5,1,1,0.25,1.5,1.2" -- negative EAD
#guard !accepted "T6,Test,test,0.05,100,0.02,0.45,80,0.03,0.45,0.25,0.8,0.9,0.5,1,1,0.2,1.5,1.2"   -- weights 95%
#guard !accepted "T7,Test,test,0.05,100,0.02,0.45,80,0.03,0.45,1,0.8,0.9,,,,,,"                    -- one scenario

/-! ## Reconciliation -/

def absQ (q : ℚ) : ℚ := if q < 0 then -q else q

def sumBy {α : Type} (f : α → ℚ) (xs : List α) : ℚ := xs.foldl (fun a x => a + f x) 0

structure Result where
  row         : Row
  expected    : ℚ
  implemented : ℚ

def Result.diff (r : Result) : ℚ := r.implemented - r.expected
def Result.pass (r : Result) : Bool := r.diff = 0

def percent (part whole : ℚ) : String :=
  if whole = 0 then (if part = 0 then "0.000000" else "n/a") else showDecimal 6 (100 * part / whole)

/-- Differences are `implemented - expected`: absolute as an amount, relative in percent. -/
def Result.csv (r : Result) : String :=
  s!"{r.row.id},{showDecimal 8 r.expected},{showDecimal 8 r.implemented},{showDecimal 8 (absQ r.diff)},{percent (absQ r.diff) r.expected},{if r.pass then "PASS" else "FAIL"}"

def csvHeader : String :=
  "loan_id,expected_ecl,implemented_ecl,absolute_difference,relative_difference_pct,status"

def loadPortfolio : IO (List Row) := do
  let text ← IO.FS.readFile "data/synthetic_portfolio.csv"
  let lines := (text.splitOn "\n").drop 1 |>.filter (· ≠ "")
  lines.mapM fun l => IO.ofExcept (parseRow l)

def evaluate (engine : Loan → ℚ) (rows : List Row) : List Result :=
  rows.map fun r => ⟨r, specifiedECL r.loan, engine r.loan⟩

def summarise (name : String) (portfolioEngine : List Loan → ℚ) (rs : List Result) : IO Unit := do
  let loans := rs.map (·.row.loan)
  let expected := specifiedPortfolioECL loans
  let implemented := portfolioEngine loans
  let count (p : Result → Bool) := (rs.filter p).length
  IO.println s!"Engine: {name}"
  IO.println s!"Loans (all Valid):              {rs.length}"
  IO.println s!"Exact matches (PASS):           {count (·.pass)}"
  IO.println s!"Differences (FAIL):             {count (!·.pass)}"
  IO.println s!"  overstated / understated:     {count (0 < ·.diff)} / {count (·.diff < 0)}"
  IO.println s!"Specified portfolio ECL:        {showDecimal 2 expected}"
  IO.println s!"Implemented portfolio ECL:      {showDecimal 2 implemented}"
  IO.println s!"Net difference:                 {showDecimal 2 (implemented - expected)} ({percent (implemented - expected) expected}%)"
  let gross := sumBy (fun r => absQ r.diff) rs
  IO.println s!"Sum of absolute differences:    {showDecimal 2 gross} ({percent gross expected}%)"
  for tol in [1, 2, 5] do
    let ok := count fun r => decide (100 * absQ r.diff ≤ tol * r.expected)
    IO.println s!"Loans within a {tol}% tolerance:   {ok}"
  IO.println "By case type (loans, exact matches, expected, implemented):"
  for c in ["normal", "boundary", "extreme", "compensating"] do
    let g := rs.filter (·.row.caseType = c)
    IO.println s!"  {c}: {g.length}, {(g.filter (·.pass)).length}, {showDecimal 2 (sumBy (·.expected) g)}, {showDecimal 2 (sumBy (·.implemented) g)}"
  let positive := rs.filter fun r => r.pass && decide (0 < r.expected)
  IO.println s!"Exact matches with a positive ECL: {positive.length}"
  if positive.length < 20 then
    for r in positive do
      IO.println s!"  {r.row.id} ({r.row.caseType}): {showDecimal 2 r.expected}"
  IO.println ""

def reconcile (name file : String) (engine : Loan → ℚ) (portfolioEngine : List Loan → ℚ) :
    IO Unit := do
  let rs := evaluate engine (← loadPortfolio)
  IO.FS.writeFile file ("\n".intercalate (csvHeader :: rs.map Result.csv) ++ "\n")
  summarise name portfolioEngine rs

/-- Portfolio effect of each error on its own, using the validator's exchangeable engine. -/
def attribution : IO Unit := do
  let rows ← loadPortfolio
  let normal := rows.filter (·.caseType = "normal")
  let cases : List (String × (Loan → ℚ)) :=
    [("IVF-1 marginal PD only ", engine Buggy.marginalCurve discountFix weightFix),
     ("IVF-2 discounting only ", engine marginalFix Buggy.discountCurve weightFix),
     ("IVF-3 weighting only   ", engine marginalFix discountFix Buggy.probabilityWeight),
     ("all three (original)   ", Buggy.implementedECL),
     ("none (corrected)       ", Fixed.fixedECL)]
  IO.println "Effect of each error: difference from the specified ECL"
  for (label, group) in [("All loans", rows), ("Normal loans only", normal)] do
    let total := specifiedPortfolioECL (group.map (·.loan))
    IO.println s!"{label} ({group.length}), specified ECL {showDecimal 2 total}"
    for (name, f) in cases do
      let rs := evaluate f group
      let d := sumBy Result.diff rs
      IO.println s!"  {name} {showDecimal 2 d} ({percent d total}%), loans affected: {(rs.filter (!·.pass)).length}"

end IFRS9.TestCases

open IFRS9 IFRS9.TestCases in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["buggy"] =>
    reconcile "original (Implementation_Buggy)" "data/reconciliation.csv"
      Buggy.implementedECL Buggy.implementedPortfolioECL
    return 0
  | ["fixed"] =>
    reconcile "corrected (Implementation_Fixed)" "data/reconciliation_fixed.csv"
      Fixed.fixedECL Fixed.fixedPortfolioECL
    return 0
  | ["attribution"] => attribution; return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run lean/TestCases.lean buggy|fixed|attribution"
    return 1
