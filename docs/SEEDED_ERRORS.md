# Seeded errors

Three logical errors were deliberately put into `Implementation_Buggy.lean` in Phase 3. This file was written together with that code and before any verification. The independent validator was not given it.

| ID | Function | Requirement violated | Seeded error | Correct version |
|---|---|---|---|---|
| SE-1 | `discountCurve` | REQ-008 | The running discount factor starts at 1, so year $t$ is discounted for $t-1$ years instead of $t$ | Start at $1/(1+r)$ |
| SE-2 | `marginalCurve` | REQ-007 | Uses survival at the **end** of the same year, $S_t \cdot h_t$ | Use survival at the start of the year, $S_{t-1} \cdot h_t$ |
| SE-3 | `probabilityWeight` | REQ-011 | Averages the scenario multipliers first and runs one average scenario | Run every scenario in full, then weight the scenario ECLs |

## Why these are realistic

- **SE-1:** counting years from 0 in code when the methodology counts from 1.
- **SE-2:** multiplying two equally long curves position by position, without shifting survival by one year.
- **SE-3:** a run-time shortcut that would only be valid if ECL were linear in the multipliers.

## Expected effect, written before verification

- **SE-1** overstates ECL by the factor $1+r$ when $r > 0$ and ECL is positive.
- **SE-2** understates every yearly loss by the factor $1-h_t$.
- **SE-3** can go either way. It has no effect if all scenarios share the same multipliers.
- SE-1 and SE-2 work in opposite directions and cancel exactly when $(1+r)(1-h_t) = 1$ in every year.

Every other function is intended to be correct.
