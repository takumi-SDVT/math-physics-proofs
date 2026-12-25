# Checks for part 5

Python 3 with numpy, scipy and sympy. Each program takes less than about two minutes; run `python3 NAME.py`. The expected output is in `NAME_output.txt`. The last digits of `referee_check.py` vary from one computer to another.

| Program | What it checks |
|---|---|
| `check_identity_I.py` | identity (I) of `convex_potentials.md` |
| `nonconvergent_example.py` | the good solution whose scalars do not converge, in `one_scalar_and_convergent.md` |
| `check_two_scalars.py` | the exact equations of Section 4.3 of `two_scalars.md`, and the exponents of Sections 4.6 to 4.8 |
| `check_G_offconstraint.py` | formula (6) of `smooth_potentials.md` |
| `referee_check.py` | written by the AI session that read `smooth_potentials.md`: identities, the exponential bound of Step 2, the exponents of Steps 7 and 9, formula (7) against finite differences, one example with one scalar |

These programs check identities, constants and exponents. They do not replace the proofs.
