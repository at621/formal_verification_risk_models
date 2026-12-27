"""Creates data/synthetic_portfolio.csv: 150 synthetic loans, fixed seed, no real data.
Run:  python tools/generate_portfolio.py
"""
import csv, os, random
from decimal import Decimal as D, ROUND_HALF_UP

rng = random.Random(20261227)
HEAD = ["loan_id", "segment", "case_type", "eir",
        "ead_1", "pd_1", "lgd_1", "ead_2", "pd_2", "lgd_2",
        "w_1", "pd_mult_1", "lgd_mult_1", "w_2", "pd_mult_2", "lgd_mult_2",
        "w_3", "pd_mult_3", "lgd_mult_3"]
rows = []

def q(x, places):
    return D(str(x)).quantize(D(1).scaleb(-places), rounding=ROUND_HALF_UP)

def add(segment, case, eir, y1, y2, scen):
    flat = [str(v) for s in scen for v in s]
    flat += [""] * (9 - len(flat))                 # blank third scenario = only two are used
    rows.append([f"L{len(rows) + 1:04d}", segment, case, str(eir), *map(str, y1), *map(str, y2), *flat])

WEIGHTS = [("0.30", "0.40", "0.30"), ("0.20", "0.50", "0.30"), ("0.25", "0.50", "0.25"),
           ("0.10", "0.60", "0.30"), ("0.15", "0.45", "0.40"), ("0.05", "0.70", "0.25")]
SEGMENTS = {  # EAD range, PD range, LGD range, EIR range
    "Mortgage":  ((60000, 600000),     (0.002, 0.03), (0.08, 0.30), (0.015, 0.05)),
    "Consumer":  ((1000, 40000),       (0.02, 0.15),  (0.50, 0.80), (0.06, 0.22)),
    "SME":       ((25000, 1500000),    (0.01, 0.10),  (0.30, 0.60), (0.035, 0.10)),
    "Corporate": ((1000000, 25000000), (0.001, 0.04), (0.25, 0.50), (0.02, 0.07)),
}
def normal(seg, two=False):
    e, p, l, r = SEGMENTS[seg]
    ead1 = q(rng.uniform(*e), 2); ead2 = q(float(ead1) * rng.uniform(0.6, 1.0), 2)
    pd1 = q(rng.uniform(*p), 4); pd2 = q(float(pd1) * rng.uniform(0.8, 1.6), 4)
    lgd1 = q(rng.uniform(*l), 3); lgd2 = q(min(0.95, float(lgd1) * rng.uniform(0.95, 1.1)), 3)
    up = (q(rng.uniform(0.6, 0.9), 2), q(rng.uniform(0.85, 0.98), 2))
    down = (q(rng.uniform(1.3, 2.5), 2), q(rng.uniform(1.05, 1.4), 2))
    if two:
        w = rng.choice(["0.60", "0.65", "0.70", "0.80"])
        scen = [(w, 1, 1), (D(1) - D(w), *down)]
    else:
        a, b, c = rng.choice(WEIGHTS)
        scen = [(a, *up), (b, 1, 1), (c, *down)]
    add(seg, "normal", q(rng.uniform(*r), 4), (ead1, pd1, lgd1), (ead2, pd2, lgd2), scen)

for i in range(112):
    normal(list(SEGMENTS)[i % 4], two=(i % 7 == 6))

STD = [("0.25", "0.8", "0.9"), ("0.50", 1, 1), ("0.25", "1.5", "1.2")]
SAME = [("0.25", 1, 1), ("0.50", 1, 1), ("0.25", 1, 1)]      # no macro sensitivity
Y = lambda e, p, l: (e, p, l)
B = "boundary"
add("Corporate", B, "0.05", Y(0, "0.02", "0.45"), Y(0, "0.03", "0.45"), STD)                 # zero EAD
add("Mortgage", B, "0.03", Y(250000, 0, "0.20"), Y(240000, 0, "0.20"), STD)                  # zero PD
add("Mortgage", B, "0.03", Y(250000, "0.01", 0), Y(240000, "0.01", 0), STD)                  # zero LGD
add("Consumer", B, 0, Y(5000, "0.05", "0.60"), Y(4000, "0.06", "0.60"), STD)                 # zero EIR
add("Consumer", B, 0, Y(5000, "0.05", "0.60"), Y(4000, "0.06", "0.60"), SAME)                # zero EIR, same scenarios
add("SME", B, "0.06", Y(100000, 1, "0.55"), Y(80000, 1, "0.55"), STD)                        # certain default
add("SME", B, "0.06", Y(100000, 1, "0.55"), Y(80000, "0.10", "0.55"), SAME)                  # certain default in year 1
add("SME", B, "0.06", Y(100000, 0, "0.55"), Y(80000, 1, "0.55"), SAME)                       # certain default in year 2
add("Corporate", B, "0.05", Y(1000000, "0.02", 1), Y(900000, "0.02", 1), STD)                # LGD 100%
add("Corporate", B, "0.05", Y(1000000, "0.02", "0.45"), Y(0, "0.03", "0.45"), STD)           # repaid after year 1
add("Corporate", B, "0.05", Y(0, "0.02", "0.45"), Y(1000000, "0.03", "0.45"), STD)           # drawn in year 2
add("SME", B, "0.06", Y(200000, "0.04", "0.40"), Y(150000, "0.05", "0.40"),
    [(0, "0.8", "0.9"), (1, 1, 1), (0, "2.5", "1.4")])                                       # all weight on base
add("SME", B, "0.06", Y(200000, "0.04", "0.40"), Y(150000, "0.05", "0.40"), SAME)            # same multipliers
add("SME", B, "0.06", Y(200000, "0.04", "0.40"), Y(150000, "0.05", "0.40"),
    [("0.5", 0, 1), ("0.5", 2, 1)])                                                          # one default-free scenario
add("SME", B, "0.06", Y(200000, "0.04", "0.40"), Y(150000, "0.05", "0.40"),
    [("0.5", 0, 2), ("0.5", 2, 0)])                                                          # no scenario has a loss
X = "extreme"
add("Consumer", X, 1, Y(3000, "0.60", "0.95"), Y(2500, "0.70", "0.95"), STD)                 # EIR 100%
add("Consumer", X, "0.45", Y(1500, "0.99", "0.99"), Y(1500, "0.99", "0.99"), STD)
add("Corporate", X, "0.03", Y(1000000000, "0.0003", "0.35"), Y(1000000000, "0.0003", "0.35"),
    [("0.10", "0.5", "0.8"), ("0.60", 1, 1), ("0.30", 10, "1.8")])                           # very large, severe downside
add("Corporate", X, "0.04", Y(50000000, "0.15", "0.60"), Y(45000000, "0.20", "0.60"),
    [("0.10", "0.7", "0.9"), ("0.50", 1, 1), ("0.40", 10, 2)])                               # both caps bind
add("SME", X, "0.08", Y(500000, "0.40", "0.90"), Y(400000, "0.50", "0.90"),
    [("0.60", 1, 1), ("0.40", 3, "1.25")])                                                   # both caps, two scenarios
add("Consumer", X, "0.20", Y("0.01", "0.10", "0.70"), Y("0.01", "0.10", "0.70"), STD)        # one cent
add("Mortgage", X, "0.0001", Y(400000, "0.0001", "0.01"), Y(390000, "0.0001", "0.01"), STD)  # near zero
add("Corporate", X, "0.12", Y(20000000, "0.35", "0.75"), Y(20000000, "0.45", "0.75"),
    [("0.01", "0.1", "0.5"), ("0.01", 1, 1), ("0.98", "2.8", "1.3")])                        # weight on the tail
C = "compensating"                                                                           # (1 + EIR)(1 - PD) = 1
add("Consumer", C, "0.25", Y(10000, "0.20", "0.60"), Y(8000, "0.20", "0.60"), SAME)
add("SME", C, "0.024", Y(300000, "0.0234375", "0.40"), Y(250000, "0.0234375", "0.40"), SAME)
add("Corporate", C, "0.6", Y(1000000, "0.375", "0.50"), Y(700000, "0.375", "0.50"), SAME)
while len(rows) < 150:
    normal(list(SEGMENTS)[len(rows) % 4])

out = os.path.join(os.path.dirname(__file__), "..", "data", "synthetic_portfolio.csv")
with open(out, "w", newline="", encoding="utf-8") as f:
    w = csv.writer(f, lineterminator="\n"); w.writerow(HEAD); w.writerows(rows)
from collections import Counter
print(len(rows), "loans", dict(Counter(r[2] for r in rows)))
