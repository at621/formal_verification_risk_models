"""Recalculates the expected column of a reconciliation file without Lean.
Run:  python tools/crosscheck.py data/reconciliation.csv
"""
import csv, os, sys
from fractions import Fraction as F
from math import floor
from worked_examples import ecl

def show8(q):
    n = floor(q * 10**8 + F(1, 2))
    return f"{n // 10**8}.{n % 10**8:08d}"

data = os.path.join(os.path.dirname(__file__), "..", "data", "synthetic_portfolio.csv")
want, total = {}, F(0)
for r in csv.DictReader(open(data, encoding="utf-8")):
    ps = [tuple(F(r[f"{k}_{t}"]) for k in ("ead", "pd", "lgd")) for t in (1, 2)]
    ss = [(i, F(r[f"w_{i}"]), F(r[f"pd_mult_{i}"]), F(r[f"lgd_mult_{i}"])) for i in (1, 2, 3) if r[f"w_{i}"]]
    want[r["loan_id"]] = ecl(F(r["eir"]), ps, ss); total += want[r["loan_id"]]
rows = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
bad = [r["loan_id"] for r in rows if show8(want[r["loan_id"]]) != r["expected_ecl"]]
print(f"{sys.argv[1]}: {len(rows)} loans, {len(rows) - len(bad)} expected values confirmed by Python, mismatches: {bad or 'none'}")
print(f"Specified portfolio ECL according to Python: {floor(total * 100 + F(1, 2)) / 100:.2f}")
sys.exit(1 if bad or len(rows) != len(want) else 0)
