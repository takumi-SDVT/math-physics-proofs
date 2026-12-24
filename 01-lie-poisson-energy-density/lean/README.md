# Lean files

Lean 4.38.0-rc2 and Mathlib 788cec4 (fixed in `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`). To check everything:

```
lake exe cache get
lake build
```

There is no `sorry`. `build_output.txt` holds the `#print axioms` lines of the last build: only propext, Classical.choice and Quot.sound occur.

| File | Main theorems | Content |
|---|---|---|
| `EnergyDensity.lean` | `generated_energy` and others | The lattice without interaction (quadratic energy densities), used by the other files |
| `QuarticObstruction.lean` | `mass_term_not_generated`, `shift_products_generated` | \|q_j\|² is not generated for m ≠ 0; the shift-invariant quadratic forms are |
| `Lattice.lean` | `generated_quartic_chain` | If a vacuum n ≠ 0 exists: what is generated is exactly what is stationary at the vacuum |
| `PoissonCore.lean`, `Fischer.lean` | `generated_quadratics_and_quartic` | What all quadratic forms and the (u·u)² generate. Complete reducibility is proved here with the Fischer inner product |
| `Count.lean` | `codim_generated`, `generated_massless`, `generated_one_massless`, `generated_one_massive` | The codimension 2L; the cases m = 0 and N = 1 |
| `Extremal.lean` | `generated_eq` | The general form over a field of characteristic 0, under two hypotheses (`Setup`, `Reducible`). For simple Lie algebras these are textbook facts, but this file does not prove them |

Not proved in Lean: that S(g) and the minimal nilpotent orbit of a simple g satisfy the hypotheses of `Extremal.lean`; that M(a,b) ↦ a·b is injective for N ≥ 2L; the description by minors (Section 4 of `../proof.md`).
