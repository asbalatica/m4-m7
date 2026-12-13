The CM-value calculation of m₄
==============================

From the repository root, use a Python environment with SageMath
and an installation of Elan.

    (cd m4/lean && lake exe cache get && lake build M4)
    python m4/lean/verify.py

The file result/m4_H_three_types_certificate.json under m4/ is the
certificate checked by the second command. The source certificate
result/m4_three_types_certificate.json is also included. To regenerate
the former from the latter, run the optional command below from the
repository root. It writes a verification report as well.

    python m4/scripts/verify_m4_H_certificate.py --write

Statement and proof
-------------------

M4.m4 in M4/Proof.lean proves, under its displayed hypotheses,

    m(1+x₁+x₂+x₃+x₄) = 675 √15 / (16 π⁵) L(f₁₅,4).

Integral.lean defines the left side on the unit hypercube. Theta.lean
defines the right side by the Dirichlet series for the Jacobi coefficients
of η(3z)³η(5z)³ + η(z)³η(15z)³. Convergence.lean proves summability.

The following files are in m4/lean/M4/.

* Integral.lean and Level.lean give the density pullback, Fricke endpoint
  change and the double integral at i/√15. The explicit q-series are in
  M4.Level. The signs in Level.double_eisenstein use the real variable y
  on the ray z = iy.

* Brown.lean, Periods.lean and Top.lean use just the four level-six cusps
  and degree two. They compute the unique completion constant, identify
  the middle coefficient on the ray and differentiate the normalized
  top coefficient. The correction is (iπ m₃/3)XY + 2m₃ log(2)Y².

* Kernels.lean, Differentiation.lean, Graphs.lean and Seven.lean handle the
  missing momentum lines, the raising equation, the cyclic polarization
  giving XY and the seven-term primitive. The twenty-orbit table gives the
  same primitive by injectivity of the raising operator.

* Levin.lean, Rows.lean and CM.lean prove the rational identities and
  combine the individual Fourier traces on the 48 points of the even
  lattice. The row certificate gives P = (40 S₀ + 90 S₁)/31. Transfer.lean
  reindexes the lattice sums, including the factors 16 and 1/32.
  Theta.lean and Proof.lean finish the oldform and L-value calculation.

* The original four-line identity is proved separately. LevinKernel.lean,
  Fibre.lean, Regulator.lean and FourLine.lean cover the rational identity,
  character orthogonality,
  the three lattice substitutions, removal of real polar terms and the
  limit from s > 0. M4.Levin.four_line_H includes the zero-twist term
  −4π²i D(μ)/v². In M4.Levin.four_line_L11 this becomes −D(μ).
  The m₄ proof uses the two degree-two variants in Levin.lean and Rows.lean.

Scope of verification
---------------------

M4.lean prints the theorem types and axiom dependencies. Term arguments
remain hypotheses even when Lean prints only its standard axioms.

1. Level.Input contains Jensen's identity and the Shinder–Vlasenko density,
   its regularity and endpoint, and the level-six modular identification
   of (Dt)f. See https://arxiv.org/pdf/1206.1454, sections 4–5. Level.Modular supplies the Fricke transformations,
   logarithmic derivative, regularity and decay.

2. Brown.RawPath and Comparison supply the primitive of Ω/2, its period
   and cusp estimates, the two Fricke actions and kernel statement of
   Eichler–Shimura, and the Eisenstein normalizations. The analytic
   existence and these properties of the Brown primitive are external.

3. Graph.Laws and LatticeLaws supply negative-weight vanishing, the
   product rule, scalar symmetries and distributions, differentiation
   of regularized Fourier expansions, and changes of variables for the
   individual graph, product and boundary terms. These include the
   finite logarithmic scale for the singular branch. The separate Levin
   theorem takes lattice duality, fibre data, absolute convergence for
   s > 0, the three-factor finite part and the local comparison of the
   two unsymmetrized regularizations as inputs.

4. Sturm60 supplies the modularity and Sturm implication at weight 3
   and level 60. SageChecks contains the finite assertions tested by
   verify.py. Sage is an external check. No Sage output is imported as
   a Lean proof term. The script uses m4/scripts/solve-m4.sage,
   m4/scripts/verify_m4_H_certificate.py and the certificate under m4/result/.
   It reads the Lean orbit table, checks the scalar polynomial identities
   and the 101 substitutions, and replays the 68 scalar distributions.
   It checks coefficients through 36 and the weight-four sign through 4.
   The identification between the Sage and Lean encodings is manual.
