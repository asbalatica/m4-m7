The Mahler measure m7 by the dual Brunault–Zudilin method
========================================================

The subscript counts variables. This m7 is the eight-summand m8 of
Jonas Matuzas, Conjecture 8 (1.47), https://doi.org/10.5281/zenodo.24247590.
References to m7-dual.tex in the source refer to the paper in preparation.
Run the following commands from m7/.

Exact finite computation
------------------------

Run in this directory with Python 3.10 or later.

    python verify.py

The standard library suffices. If installed, python-flint accelerates
the rational operations. Assertions must be enabled. The two files
111.txt and 122.txt contain the exact weights. Each record gives the
weight triple, Bernoulli degrees, shift numerators and coefficient.
Use the same coefficient for both signs, even for a self-opposite triple.

verify.py computes both sides of the moment equations. It includes
the weight-one principal value, all lower-depth terms of the Laurent
expansions, coincident centres and the zeta reductions. It checks the
Sturm coefficients and the final rational arithmetic.

To verify the data passed to Lean, run the next command with a Python
interpreter containing SageMath. SageMath 10.9 was used here.

    python sage_certificate.py

The script uses the moment and cusp routines of verify.py. It shuffles
each column separately, forms both sparse matrices over QQ, multiplies
by the two weight vectors, checks that no extra word remains and
verifies the scalar projection. Sage also checks the newspace and Sturm
bounds. The script checks every entry in lean/M7/Rows.lean and every
weight and product in lean/M7/Certificate.lean. The optional --write
mode regenerates both files. Run the Lean build again after regeneration.

Lean 4
------

Lean and mathlib are pinned to v4.33.0. On a fresh checkout, from lean/
run "lake exe cache get" to fetch the mathlib build cache. Then run

    lake build M7

The conclusion of M7.m7 is a conditional theorem. Its left side is the
integral of the logarithm over the unit seven-cube. The right side uses
the ordinary zeta series and L(f6,7) defined by its Mellin integral.
The command #print axioms reports foundational dependencies. The three
analytic hypotheses are arguments to the theorem and remain visible
in its type.

* Periods.lean defines the modular forms, Mahler measure and regularised
  integrals. FinitePart.lean proves that the seven dilation differences
  recover the constant term for an arbitrary Laurent expansion of pole
  order at most seven with an error tending to zero.
* Certificate.lean contains the weights multiplied by 16 and the
  rational tables for both moment sums. Rows.lean contains the complete
  sparse matrices after projecting onefold values. In each case rows
  0 to 31 are triples, 32 to 35 are doubles, 36 to 38 are the lower
  terms and 39 to 41 are the cusp terms. The remaining 290 and 1204
  rows must vanish after multiplication. The columns are in file order.
* Matrix.lean reads these entries as rationals. Replay.lean checks both
  products by native_decide, which trusts Lean's compiler. This is the
  only native proof step. The separate theorem M7.m7_of_checks has
  MatrixChecks as a hypothesis and needs only the standard axioms.
* Dual.lean defines the individual horizontal periods. MomentRows.Faces
  expresses the elliptic equation for each fixed column. Lean proves
  MomentRows.contract by interchanging the finite sums, checks the
  triple and double patterns and deduces both reductions.
* Mellin.lean verifies the factor interchange and Serre derivative
  algebra. MellinLaws lists the analytic pairings, integration by parts,
  modular identities after taking Mellin integrals, onefold evaluations
  and Fricke formula. These yield delta_one and delta_two in Lean.
* Walk.lean checks the two polynomial identities in the Wick rotation
  and deduces the walk reduction from WalkLaws. The latter contains the
  angular, contour, regularised Plancherel and modular integral inputs.
* M7.lean combines the reductions and cancels the zeta(3) and zeta(7)
  terms. The analytic inputs and the derivation of the matrices
  from elliptic moments are outside Lean.
