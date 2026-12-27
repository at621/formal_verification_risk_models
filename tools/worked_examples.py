"""Independent calculator for the worked examples in METHODOLOGY.md (section 10).

Exact rational arithmetic (fractions.Fraction), standard library only. Written before
any Lean file existed; shares no code with the specification or the implementations.
Run:  python tools/worked_examples.py
"""
from fractions import Fraction as F
from math import floor

def round2(q):                      # REQ-014, half up, for q >= 0
    return F(floor(q * 100 + F(1, 2)), 100)

def ecl(eir, periods, scenarios, show=False):
    """periods: [(EAD, PD, LGD)], scenarios: [(name, w, kappa, lambda)]"""
    total = F(0)
    for name, w, kap, lam in scenarios:
        s_ecl = F(0)
        for t in range(1, len(periods) + 1):
            surv = F(1)
            for k in range(1, t):
                surv *= 1 - min(F(1), kap * periods[k - 1][1])
            ead, pd, lgd = periods[t - 1]
            h, l = min(F(1), kap * pd), min(F(1), lam * lgd)
            mpd = surv * h
            df = 1 / (1 + eir) ** t
            el = ead * l * mpd * df
            s_ecl += el
            if show:
                print(f"  {name:9s} t={t} h={h} L={l} S(t-1)={surv} mPD={mpd} DF={df} EL={el} ~{float(el):.6f}")
        if show:
            print(f"  {name:9s} ECL_s={s_ecl} ~{float(s_ecl):.6f}")
        total += w * s_ecl
    return total

D = F  # decimal strings parse exactly
THREE = [("Upside", D("0.25"), D("0.8"), D("0.9")),
         ("Base", D("0.5"), D("1"), D("1")),
         ("Downside", D("0.25"), D("1.5"), D("1.2"))]
EX = {
 "A": (D("0.05"), [(F(1000000), D("0.02"), D("0.45")), (F(800000), D("0.03"), D("0.45"))], THREE),
 "B": (D("0.1"), [(F(100000), D("0.4"), D("0.9")), (F(100000), D("0.5"), D("0.9"))],
       [("Base", D("0.6"), F(1), F(1)), ("Severe", D("0.4"), F(3), D("1.25"))]),
 "C": (F(0), [(F(10000), D("0.1"), D("0.5")), (F(10000), D("0.2"), D("0.5"))],
       [("Base", D("0.5"), F(1), F(1)), ("Adverse", D("0.5"), F(2), F(1))]),
}
if __name__ == "__main__":
    tot = F(0)
    for k, (r, ps, ss) in EX.items():
        print("Example", k)
        e = ecl(r, ps, ss, True)
        tot += e
        print(f"  ECL = {e} ~{float(e):.8f}  reported {float(round2(e)):.2f}\n")
    print(f"Portfolio = {tot} ~{float(tot):.8f}  reported {float(round2(tot)):.2f}")
