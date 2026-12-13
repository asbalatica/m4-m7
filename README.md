# The Mahler measures $m_4$ and $m_7$

Together with [François Brunault](https://perso.ens-lyon.fr/francois.brunault/), we have been preparing three papers on the logarithmic Mahler measures of linear polynomials in four, five and seven variables. We denote these measures by

$$
m_n=m(1+x_1+\cdots+x_n),\qquad n=4,5,7.
$$

In the present circumstances, we have to release our Lean formalisations and SageMath certificates for $m_4$ and $m_7$ before the papers are complete. We describe [how the proofs are formalised](#how-the-proofs-are-formalised) below.

Our proofs rely on several theories with many technical details. We have therefore had to omit some of the analytic arguments from the current Lean formalisations. All the arguments will be given in the futural manuscripts.

Please feel free to contact us for further details of the proofs or for an update on the status of the manuscripts.

## The m4 and the MGF method

We have been preparing the $m_4$ paper for several months. We have devoted much of that time to developing a rigorous general theory of modular graph functions (MGFs).

We have proved the identity conjectured by Fernando Rodriguez Villegas.

$$
m_4=\frac{675\sqrt{15}}{16\pi^5}L(f_{15},4),
$$

where the weight-three cusp form of level 15 is given in terms of the Dedekind eta function by

$$
f_{15}(z)=\eta(3z)^3\eta(5z)^3+\eta(z)^3\eta(15z)^3.
$$

We start from [Shinder and Vlasenko's analysis of the Picard–Fuchs equation](https://arxiv.org/abs/1206.1454) for the four-step walk. Their modular parametrisation can express $m_4$ as a double Eisenstein integral from the CM point $\rho=i/\sqrt{15}$ to $i\infty$. Brown's equivariant completion accounts for the term $m_3=7\zeta(3)/(2\pi^2)$ and expresses $m_4$ as the value of a linear combination of MGFs at $\rho$.

At $\rho$ the elliptic curve has complex multiplication, so we have additional endomorphisms. We combine their distribution relations with variants of Levin's identity at torsion points. The resulting linear combination cancels all the double lattice sums and leaves just two single sums. A single Kronecker--Eisenstein series at $\rho$ relates the original $m_4$ to $L(f_{15},4)$.

## The m7 and the dual Brunault–Zudilin method

[Jonas Matuzas](https://doi.org/10.5281/zenodo.24247590) recently showed that the Broadhurst–Mellit conjecture on eight Bessel functions is equivalent to the following identity (Conjecture 8, equation (1.47)).

$$
m_7=\frac{154}{9\pi^4}\zeta(5)+\frac{5400}{\pi^8}L(f_6,7),
$$

where the weight-six newform of level six is

$$
f_6(z)=
\frac{\eta(2z)^9\eta(3z)^9}{\eta(z)^3\eta(6z)^3}
+\frac{\eta(z)^9\eta(6z)^9}{\eta(2z)^3\eta(3z)^3}.
$$

Matuzas reported a numerical discrepancy of less than $10^{-84}$ between the two sides. He writes $m_8$ for this measure because he counts the eight summands.

We have found a proof using [Zhou's modular parametrisations](https://arxiv.org/abs/1911.04141) and a dual variant of the [Brunault–Zudilin method](https://arxiv.org/abs/2303.15554). We begin with the eight-step planar walk. A Wick rotation and a regularised Plancherel formula for the Hankel transform allow us to apply Zhou's parametrisations. This gives two triple Eisenstein integrals between cusps, both of weights $(2,4,4)$, with Mellin indices $(1,1,1)$ and $(1,2,2)$.

Using a dual variant of Brunault--Zudilin method, we were able to reduce the $m_7$ to a difference of double integrals involving the same pair of Eisenstein series, together with zeta values. Borisov–Gunnells relations evaluate the differences. The $\zeta(3)$ and $\zeta(7)$ terms cancel, leaving the formula above.

This dual variant of the Brunault–Zudilin method was originally designed to prove all conjectural identities of [Francis Brown’s conjectural identities](https://arxiv.org/abs/1904.00179) for double Eisenstein values. These include formulas expressing double $L$-values of Eisenstein series in terms of multiple zeta values.

## AI disclosure

The authors of the $m_4$ paper conceived the main ideas and devised the proof strategy. AI tools helped to work out many of the technical details, coding and numerical verifications.

The authors of the $m_7$ paper developed the dual variant of the Brunault–Zudilin method. Its generalisations, including the extension to three variables were obtained with the help of AI. AI also help to correct some of the finite parts evaluations that arise in the proof.

For both projects, AI tools wrote the Lean code and the computational scripts. 

## Declaration

We share the same concerns expressed in [*A Severe Misalignment of AI in Mathematics*](https://www.mathandai.org/), signed by numerous Fields medallists, and in the [Leiden Declaration on Artificial Intelligence and Mathematics](https://leidendeclaration.ai/). 

We have no wish to contribute to the growing volume of hastily produced AI-generated mathematics. We would like to take the time to inspect the technical details, develope general theories and tools, convey the strategies to the readers, bring out the beautiful ideas behind the proofs. We believe that the elegance of a mathemtical work matters in its own right, and that the processes of refining a proof, a theory and a paper are themselves essential parts of doing mathematics.

## How the proofs are formalised

### Axioms used by the proofs

Lean reports exactly three axioms for [`M4.m4`](m4/lean/M4/Proof.lean) and [`M7.m7_of_checks`](m7/lean/M7.lean).

- `propext` (propositional extensionality) identifies two propositions whenever each implies the other.
- `Classical.choice` selects an element of a type given a proof that the type is nonempty.
- `Quot.sound` says that related elements have equal images in the quotient.

[`M7.m7`](m7/lean/M7.lean) uses these three axioms and two more generated by [`native_decide`](m7/lean/M7/Replay.lean). Each records that a compiled Boolean check returned `true`. These two checks rely on Lean's compiler.

| Generated axiom | Rational matrix product checked |
| --- | --- |
| `M7.matrixChecks._native.native_decide.ax_1_1` | `rows111` times `coeff1` for [584 pairs](m7/111.txt) of elliptic moments |
| `M7.matrixChecks._native.native_decide.ax_1_2` | `rows122` times `coeff2` for [911 pairs](m7/122.txt) of elliptic moments |

Each product must give the prescribed triple, double, lower and cusp coefficients, with zero in every remaining row. [Sage](m7/sage_certificate.py) reconstructs the matrices and checks the products independently. To avoid relying on native evaluation, `M7.m7_of_checks` takes the two product identities as a single argument, [`MatrixChecks`](m7/lean/M7/Matrix.lean).

Neither project declares any further axioms. None of the three proofs uses a `sorry` placeholder (`sorryAx`).

### The proof of the four-variable identity

We prove the analytic lemmas in the paper on $m_4$ and use their statements as explicit arguments in Lean.

Let $\mathcal G$ denote the linear combination of modular graph functions defined in [`Graph.primitive`](m4/lean/M4/Graphs.lean). At the CM point $\rho=i/\sqrt{15}$ we obtain two identities.

$$
m_4=\frac{6}{5\sqrt{15}\,\pi^5}\operatorname{Re}\mathcal G(\rho),
\qquad
\operatorname{Re}\mathcal G(\rho)=\frac{16875}{32}L(f_{15},4).
$$

For the first equality, we apply [Brown's completion](m4/lean/M4/Brown.lean) to the [double Eisenstein integral](m4/lean/M4/Level.lean). At $\rho$ the logarithm of the modular unit vanishes, so the mixed product drops out. This gives the first equality in [`mahler_primitive`](m4/lean/M4/Proof.lean).

For the second equality, we [reduce the graph value to two single lattice sums](m4/lean/M4/Proof.lean) and identify their combination by a harmonic theta series identity. The [Sturm bound at level 60](m4/lean/M4/Theta.lean) reduces that identity to equality of the coefficients through degree 36. Summing the corresponding Dirichlet series gives [`primitive_L`](m4/lean/M4/Proof.lean). Substitution into the first equality proves [`M4.m4`](m4/lean/M4/Proof.lean).

[Sage](m4/lean/verify.py) checks the theta coefficients as well as the 101 substitutions and 68 scalar distribution relations used in the lattice reduction. The Lean argument `SageChecks` records these finite statements.

### The proof of the seven-variable identity

We prove the analytic lemmas in the paper on $m_7$ and use their statements as explicit arguments in Lean.

Let $T_1$ and $T_2$ denote the [triple Eisenstein integrals](m7/lean/M7/Periods.lean) with Mellin indices $(1,1,1)$ and $(1,2,2)$, respectively. The [eight-step walk calculation](m7/lean/M7/Walk.lean) gives

$$
m_7=8960\pi(T_1-8T_2)+\frac{7\zeta(5)}{2\pi^4}+\frac{45\zeta(7)}{4\pi^6}.
$$

To evaluate $T_1-8T_2$, we [combine the elliptic moment identities](m7/lean/M7/Dual.lean) with the weights in [111.txt](m7/111.txt) and [122.txt](m7/122.txt). Each triple reduces to a difference of two double Eisenstein integrals and explicit zeta values. We evaluate the differences by [Mellin transformation](m7/lean/M7/Mellin.lean). The $\zeta(3)$ terms cancel in $T_1$, and the [two evaluations](m7/lean/M7.lean) give

$$
T_1-8T_2=\frac{135}{224\pi^9}L(f_6,7)
+\frac{7\zeta(5)}{4608\pi^5}-\frac{9\zeta(7)}{7168\pi^7}.
$$

Substituting into the walk formula cancels the $\zeta(7)$ terms and proves [`M7.m7`](m7/lean/M7.lean).

[Sage](m7/sage_certificate.py) constructs the two rational matrices from the elliptic moments. [Lean](m7/lean/M7/Replay.lean) checks both matrix products, including the cancellation of every unwanted term.

## Reproducing the checks

Both projects pin Lean and mathlib to version 4.33.0. From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
(cd m4/lean && lake exe cache get && lake build M4)
(cd m7/lean && lake exe cache get && lake build M7)
```

The builds print the main theorem types and the axiom lists for all three proofs. The commands are in [M4.lean](m4/lean/M4.lean) and [M7.lean](m7/lean/M7.lean).

Run the certificate checks from the same root with Python in a SageMath environment. We used SageMath 10.9. Keep Python assertions enabled.

```sh
python m4/lean/verify.py
python m7/sage_certificate.py
python m7/verify.py
```

The last command also works with standard Python 3.10 or later. See the [four-variable notes](m4/lean/README.txt) and [seven-variable notes](m7/README.txt) for a guide to the Lean modules used in each proof.
