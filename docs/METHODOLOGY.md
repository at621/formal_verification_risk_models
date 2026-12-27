# Lifetime Expected Credit Loss Methodology (illustrative)

| | |
|---|---|
| Document version | 1.0, frozen at the end of Phase 1 |
| Scope | Lifetime ECL for amortised-cost loans over a two-year horizon |
| Status | Illustrative. Not a statement of any institution's approved policy |
| Integrity | The SHA-256 hash at freeze is recorded in `logs/freeze_hashes.txt` |

Every calculation rule has a requirement ID (`REQ-nnn`). The Lean specification, the validation report and the findings refer to these IDs.

## 1. Business definitions

| Term | Definition used in this document |
|---|---|
| Exposure at Default (EAD) | Amount the lender is owed if the borrower defaults during a given year. Supplied by an upstream exposure model, one value per year. |
| Loss Given Default (LGD) | Share of the EAD that is not recovered after default. |
| Conditional PD | Probability of default during year $t$, given that the borrower has not defaulted before year $t$. |
| Survival probability | Probability that the borrower has not defaulted by the end of year $t$. |
| Marginal PD | Unconditional probability, seen from the reporting date, that default occurs during year $t$. |
| Effective Interest Rate (EIR) | Annual rate used to discount losses to the reporting date. |
| Discount factor | Present value at the reporting date of one currency unit at the end of year $t$. |
| Macroeconomic scenario | One possible economic path, described by a probability weight, a PD multiplier and an LGD multiplier. |
| Scenario ECL | Present value of expected losses if one scenario holds with certainty. |
| Probability-weighted ECL | Scenario ECLs averaged with the scenario weights. |
| Portfolio ECL | Sum of the loan ECLs. |

## 2. Accounting requirements and modelling assumptions

The two must not be confused. Only the left-hand column comes from the Standard; the paraphrases are not a substitute for its text.

| IFRS 9 requirement (paraphrased) | Reference | How this document meets it (illustrative modelling choice) |
|---|---|---|
| ECL is an unbiased, probability-weighted amount determined by evaluating a range of possible outcomes | 5.5.17(a) | Discrete scenarios with weights that sum to 1 (REQ-003, REQ-011) |
| ECL reflects the time value of money | 5.5.17(b) | Annual compounding at the EIR, losses placed at year end (REQ-008) |
| ECL uses reasonable and supportable information about past events, current conditions and forecasts | 5.5.17(c) | Macroeconomic multipliers on PD and LGD (REQ-004, REQ-005) |
| ECL is discounted to the reporting date using the EIR determined at initial recognition, or an approximation of it | B5.5.44 | A single constant EIR per loan (REQ-008) |
| Lifetime ECL is recognised when credit risk has increased significantly since initial recognition | 5.5.3 | Stage allocation is assumed to be done upstream; only lifetime ECL is calculated |

The Standard does **not** prescribe the PD × LGD × EAD decomposition, the survival formulation, multiplicative scenario adjustments, year-end default timing, the number of scenarios, or a two-year horizon. All of these are assumptions of this document.

## 3. Inputs, units and admissible ranges

### REQ-001 — Loan inputs and horizon

The horizon is $T = 2$ annual periods. Each loan supplies one EAD, one base conditional PD and one base LGD for each year $t = 1, \dots, T$, plus one EIR and a set of scenarios. The formulas below are written for general $T$.

| Symbol | Meaning | Unit |
|---|---|---|
| $T$ | Horizon | years, fixed at 2 |
| $EAD_t$ | Exposure if default occurs in year $t$ | currency |
| $PD_t$ | Base conditional PD for year $t$ | probability per year |
| $LGD_t$ | Base LGD for a default in year $t$ | fraction of EAD |
| $r$ | EIR | decimal per year (0.05 means 5%) |
| $w_s$ | Weight of scenario $s$ | probability |
| $\kappa_s$ | PD multiplier of scenario $s$ | dimensionless |
| $\lambda_s$ | LGD multiplier of scenario $s$ | dimensionless |

### REQ-002 — Admissible loan inputs

For every $t$:

$$EAD_t \ge 0, \qquad 0 \le PD_t \le 1, \qquad 0 \le LGD_t \le 1, \qquad r \ge 0$$

### REQ-003 — Admissible scenario set

There are at least two scenarios, and

$$w_s \ge 0, \qquad \kappa_s \ge 0, \qquad \lambda_s \ge 0, \qquad \sum_s w_s = 1$$

The weights must sum to exactly 1. A weight of zero is allowed.

Inputs that violate REQ-001 to REQ-003, including missing values, must be rejected before calculation. This document defines no result for them.

## 4. Time indexing

- The reporting date is $t = 0$. Year $t$ runs from the end of year $t-1$ to the end of year $t$.
- Years are numbered from 1. The first year is $t = 1$, not $t = 0$.
- A loss from a default in year $t$ is placed at the **end** of year $t$ and is therefore discounted for $t$ full years. A first-year loss is discounted for one year.
- Survival is measured at the end of a year, with $S_{s,0} = 1$. A default in year $t$ requires survival to the end of year $t-1$.

## 5. Calculation rules

### REQ-004 — Scenario conditional PD

$$h_{s,t} = \min(1,\ \kappa_s \cdot PD_t)$$

### REQ-005 — Scenario LGD

$$L_{s,t} = \min(1,\ \lambda_s \cdot LGD_t)$$

### REQ-006 — Survival probability

$$S_{s,0} = 1, \qquad S_{s,t} = \prod_{k=1}^{t} (1 - h_{s,k})$$

### REQ-007 — Marginal PD

$$m_{s,t} = S_{s,t-1} \cdot h_{s,t}$$

The survival probability is the one at the **start** of year $t$, which is the end of year $t-1$.

### REQ-008 — Discount factor

$$DF_t = \frac{1}{(1 + r)^t}$$

### REQ-009 — Discounted expected loss for one year

$$EL_{s,t} = EAD_t \cdot L_{s,t} \cdot m_{s,t} \cdot DF_t$$

### REQ-010 — Scenario lifetime ECL

$$ECL_s = \sum_{t=1}^{T} EL_{s,t}$$

### REQ-011 — Probability-weighted ECL

$$ECL = \sum_s w_s \cdot ECL_s$$

The weights are applied to the **scenario ECLs**, after each scenario has been calculated in full. ECL is not linear in the multipliers, so weighting an earlier quantity gives a different result.

### REQ-012 — Portfolio ECL

$$ECL^{\text{portfolio}} = \sum_i ECL^{(i)}$$

Each loan is counted exactly once.

## 6. Calculation sequence

1. Validate the inputs (REQ-001 to REQ-003).
2. For each scenario and year, calculate $h_{s,t}$ and $L_{s,t}$ (REQ-004, REQ-005).
3. Calculate the survival curve, then the marginal PDs (REQ-006, REQ-007).
4. Calculate the discount factors (REQ-008).
5. Calculate the yearly expected losses and add them up for each scenario (REQ-009, REQ-010).
6. Weight the scenario ECLs (REQ-011).
7. Add up the loans (REQ-012).
8. Round for reporting only (REQ-014).

An implementation may use a different order or structure if the results are identical.

## 7. Precision and rounding

### REQ-013 — Internal precision

All calculations from input to unrounded ECL use exact rational arithmetic. No intermediate value is rounded. Two results agree only if they are exactly equal; there is no tolerance.

### REQ-014 — Reporting precision

Reported amounts are rounded to two decimals, half up:

$$\text{round}_2(q) = \frac{\lfloor 100q + \tfrac12 \rfloor}{100}$$

A reported portfolio total is the rounded sum of the **unrounded** loan ECLs, not the sum of rounded ones.

## 8. Required properties and boundary conditions

### REQ-015 — Properties that hold for all admissible inputs

$$0 \le h_{s,t} \le 1, \quad 0 \le L_{s,t} \le 1, \quad 0 \le S_{s,t} \le 1, \quad 0 \le m_{s,t} \le 1, \quad 0 < DF_t \le 1$$

$$\sum_{t=1}^{T} m_{s,t} = 1 - S_{s,T}, \qquad ECL \ge 0$$

### REQ-016 — Zero conditions

ECL is exactly zero when any one of these holds for all $t$: $EAD_t = 0$, $LGD_t = 0$, or $PD_t = 0$.

### Other boundary cases

| Case | Consequence |
|---|---|
| $PD_1 = 1$ | Default in year 1 is certain; $S_{s,1} = 0$ in every scenario with $\kappa_s \ge 1$, so year 2 contributes nothing there |
| $\kappa_s \cdot PD_t > 1$ | $h_{s,t}$ is capped at 1 |
| $\lambda_s \cdot LGD_t > 1$ | $L_{s,t}$ is capped at 1 |
| $r = 0$ | All discount factors are 1 |
| $w_s = 0$ | The scenario has no effect on ECL |
| $EAD_2 = 0$ | The loan has been repaid by year 2; only year 1 contributes |

## 9. Assumptions and limitations

1. Default can happen at most once and there is no cure.
2. Losses fall at year end. Mid-year timing would give a higher ECL whenever $r > 0$ and ECL is positive.
3. EAD and EIR do not depend on the scenario.
4. Multipliers are constant over the horizon.
5. EAD, PD, LGD, multipliers and weights are taken as given. Their calibration is out of scope.
6. Stage allocation, 12-month ECL, purchased or originated credit-impaired assets, collateral modelling, prepayments and foreign currency are out of scope.
7. Two years is an illustrative horizon. Under IFRS 9 the horizon follows from the contractual period, with exceptions for some revolving facilities (5.5.19, 5.5.20).

## 10. Worked examples

The expected results were calculated by `tools/worked_examples.py`, a standalone exact-fraction script written before any Lean file. The Lean specification must reproduce them exactly.

### Example A — amortising loan, three scenarios

EIR 5%.

| Year | $EAD_t$ | $PD_t$ | $LGD_t$ |
|---|---|---|---|
| 1 | 1,000,000 | 2% | 45% |
| 2 | 800,000 | 3% | 45% |

| Scenario | $w_s$ | $\kappa_s$ | $\lambda_s$ |
|---|---|---|---|
| Upside | 0.25 | 0.8 | 0.9 |
| Base | 0.50 | 1.0 | 1.0 |
| Downside | 0.25 | 1.5 | 1.2 |

Discount factors: $DF_1 = 1/1.05 = 20/21$ and $DF_2 = 1/1.05^2 = 400/441$.

| Scenario | $t$ | $h$ | $L$ | $S_{t-1}$ | $m$ | $EL$ (exact) | $EL$ (approx.) |
|---|---|---|---|---|---|---|---|
| Upside | 1 | 0.016 | 0.405 | 1 | 0.016 | 43200/7 | 6,171.43 |
| Upside | 2 | 0.024 | 0.405 | 0.984 | 0.023616 | 1700352/245 | 6,940.21 |
| Base | 1 | 0.02 | 0.45 | 1 | 0.02 | 60000/7 | 8,571.43 |
| Base | 2 | 0.03 | 0.45 | 0.98 | 0.0294 | 9600 | 9,600.00 |
| Downside | 1 | 0.03 | 0.54 | 1 | 0.03 | 108000/7 | 15,428.57 |
| Downside | 2 | 0.045 | 0.54 | 0.97 | 0.04365 | 838080/49 | 17,103.67 |

Check of Base, year 2: $800{,}000 \times 0.45 \times 0.0294 \times 400/441 = 10{,}584 \times 400/441 = 9{,}600$.

| Scenario | $ECL_s$ (exact) | $ECL_s$ (approx.) |
|---|---|---|
| Upside | 3212352/245 | 13,111.64 |
| Base | 127200/7 | 18,171.43 |
| Downside | 1594080/49 | 32,532.24 |

**ECL = 717384/35, reported as 20,496.69.**

### Example B — capped PD and LGD, two scenarios

EIR 10%. EAD 100,000 in both years. PD 40% then 50%. LGD 90% in both years.

| Scenario | $w_s$ | $\kappa_s$ | $\lambda_s$ | $h_{s,1}$ | $h_{s,2}$ | $L_{s,t}$ | $ECL_s$ |
|---|---|---|---|---|---|---|---|
| Base | 0.6 | 1 | 1 | 0.4 | 0.5 | 0.9 | 6660000/121 |
| Severe | 0.4 | 3 | 1.25 | 1 (from 1.2) | 1 (from 1.5) | 1 (from 1.125) | 1000000/11 |

In the severe scenario default in year 1 is certain, so year 2 contributes nothing.

**ECL = 8396000/121, reported as 69,388.43.**

### Example C — zero EIR, checkable by hand

EIR 0%. EAD 10,000 in both years. PD 10% then 20%. LGD 50%. Two scenarios, each with weight 0.5 and $\lambda = 1$: Base ($\kappa = 1$) and Adverse ($\kappa = 2$).

- Base: $5{,}000 \times 0.1 + 5{,}000 \times 0.9 \times 0.2 = 500 + 900 = 1{,}400$
- Adverse: $5{,}000 \times 0.2 + 5{,}000 \times 0.8 \times 0.4 = 1{,}000 + 1{,}600 = 2{,}600$

**ECL = 0.5 × 1,400 + 0.5 × 2,600 = 2,000 exactly.**

### Example D — portfolio of A, B and C

**Portfolio ECL = 717384/35 + 8396000/121 + 2000 = 389133464/4235, reported as 91,885.12.**

## 11. Requirement index

| ID | Rule | Type |
|---|---|---|
| REQ-001 | Loan inputs and two-year horizon | Input |
| REQ-002 | Admissible loan inputs | Input |
| REQ-003 | Admissible scenario set | Input |
| REQ-004 | Scenario conditional PD with cap | Calculation |
| REQ-005 | Scenario LGD with cap | Calculation |
| REQ-006 | Survival probability | Calculation |
| REQ-007 | Marginal PD | Calculation |
| REQ-008 | Discount factor | Calculation |
| REQ-009 | Discounted yearly expected loss | Calculation |
| REQ-010 | Scenario lifetime ECL | Calculation |
| REQ-011 | Probability-weighted ECL | Calculation |
| REQ-012 | Portfolio ECL | Calculation |
| REQ-013 | Exact internal arithmetic | Precision |
| REQ-014 | Reporting rounding | Precision |
| REQ-015 | Required properties | Property |
| REQ-016 | Zero conditions | Property |
