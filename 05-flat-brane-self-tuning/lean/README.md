# Lean proof of the one-scalar theorem

Lean 4.38.0-rc2, Mathlib commit 788cec4. `lake build` checks everything. No `sorry`, no `native_decide`; axioms: `propext`, `Classical.choice`, `Quot.sound`. About 1500 lines.

| File | Content |
|---|---|
| `Basic` | the field equations (`FlatSolution`, `Hidden`), the first-order system, uniqueness |
| `Turning` | Lemmas 1 and 2 of `one_scalar_and_convergent.md` |
| `Ends` | Lemmas 3 to 5 |
| `Null` | the counting, Sard's theorem in one variable, `hidden_null` |
| `Metric` | the main theorem `hiddenG_null` with a general metric on field space; `hidden_randall_sundrum`, which shows that the definition is not empty |

**`hiddenG_null`:** let κ > 0, J an open interval, G a positive C¹ metric on J, V ∈ C², T and f differentiable, f > 0. The set of c that can be hidden has measure zero.

The hypotheses are the equations themselves: the metric a²η + dy², two Einstein equations, the scalar equation, the two brane conditions and ∫a² finite. Bounded curvature is weakened to "H is bounded", which makes the theorem stronger.

Not in Lean: a circle as field space (lift to the universal cover), the derivation of the equations from the five-dimensional action, and everything with two or more scalars.

To run: copy this folder, install elan, then `lake exe cache get` and `lake build`.
