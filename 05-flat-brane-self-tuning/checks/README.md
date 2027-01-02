# Checks for part 5

Python 3 with numpy, scipy and sympy. Each program takes less than about two minutes (`check_Q_arms_reader.py` about four); run `python3 NAME.py`. The expected output is in `NAME_output.txt`. The last digits of `referee_check.py` vary from one computer to another.

| Program | What it checks |
|---|---|
| `check_identity_I.py` | identity (I) of `convex_potentials.md` |
| `nonconvergent_example.py` | the good solution whose scalars do not converge, in `one_scalar_and_convergent.md` |
| `check_two_scalars.py` | the exact equations of Section 4.3 of `two_scalars.md`, and the exponents of Sections 4.6 to 4.8 |
| `check_G_offconstraint.py` | formula (6) of `smooth_potentials.md` |
| `referee_check.py` | written by the AI session that read `smooth_potentials.md`: identities, the exponential bound of Step 2, the exponents of Steps 7 and 9, formula (7) against finite differences, one example with one scalar |
| `check_H_offconstraint.py` | identity (7) of `nearly_flat.md` against finite differences |
| `check_H_two_sides.py` | the same for two different sides and a general U(φ,c) |
| `check_H_curved.py` | the same for the hyperbolic plane as field space |
| `check_H_numeric.py` | the table at the end of `nearly_flat.md`, one scalar (evidence, not proof) |
| `check_M_graph.py` | the formula ϑ = −2J dE₀ of Proposition S in `valleys_and_ridges.md`, in an example with three scalars |
| `check_MH_gemini.py` | written by Gemini in its reading: the same formula in another example, and for slices of negative curvature identity (7) and the trap in Step 4 of `nearly_flat.md` |
| `check_P_branes.py` | identity (5) of `parallel_branes.md` against finite differences, two branes |
| `check_P_reader.py` | written by the Claude session that read `parallel_branes.md`: identities (5) and (6) against finite differences, one to three further branes, one and two sides, flat and curved field space |
| `check_P_reader_remarks.py` | by the same session: Remarks 2, 3 and 5 of `parallel_branes.md` |
| `check_Q_graph.py` | F = c and identity (7) of `finite_shapes_and_far_branes.md` at exact solutions against finite differences: circles, an interval, and branching shapes |
| `check_Q_arms_reader.py` | written by the Claude session that read `finite_shapes_and_far_branes.md` (line breaks restored from a printed copy): the identity of Step 6 of Part 2 with inner branes and all three kinds of ends |
| `check_T_identity.py` | identity (5) of `no_settling_down.md` at data that are not solutions, against finite differences: six shapes |
| `check_T_split.py` | the decomposition of the field equations in Part 2, Step 1 of `no_settling_down.md`, symbolically, for a homogeneous and isotropic metric with flat space |
| `check_T_runaway.py` | Remark 4 of `no_settling_down.md`: the known solution in which the distance of two branes grows without bound |
| `check_T_circle.py` | Remark 6 of `no_settling_down.md`: a circle along which the light cones turn |
| `check_U_identity.py` | identities (7) and (8) of `no_eternal_oscillation.md`, symbolically |
| `check_U_geometric.py` | the two identities in the proof of Lemma 4 (iv) there, symbolically |
| `check_U_flow.py` | the motion of slices of Step 1 there, solved numerically in the expanding solution of Remark 3, and the same on four grids (evidence, not proof; takes a few minutes) |
| `check_U_separable.py` | Remark 9 (a) there: the solution with a³ proportional to sin(3ωt), and the one with sinh(3ωt) |

These programs check identities, constants and exponents. They do not replace the proofs.
