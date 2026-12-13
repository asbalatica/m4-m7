import M4.Level
import M4.Periods
import M4.Top
import M4.Rows
import M4.Seven
import M4.Transfer
import M4.Convergence

/-!
# The level-15 Mahler measure

The proof separates finite computations (SageChecks), analytic inputs and
the Lean deductions. The theorem has no additional global axioms.
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace M4

/-- The finite assertions supplied by the Sage verifier. -/
structure SageChecks : Prop where
  seven : Graph.SevenCheck
  primitive : Graph.TableCheck
  matrix : CM.Certificate
  coefficients : ∀ n ≤ 36, coeffMatch n

variable {F : Type} [AddCommGroup F] [Module ℂ F]

def endpoint : Graph.Upper := ⟨rho, by simpa [rho] using v_pos⟩

/-- Normalizations of the two Eisenstein series and the differential
equation for the top coefficient of the Brown form. -/
structure Comparison (a : Axis) (d : Density) (k : Brown.Quad) (g : Graph.Data F) where
  G₄ : Graph.Upper → ℂ
  E : Graph.Upper → ℂ
  weightFour : ∀ τ, G₄ τ = 3 / (4 * (π : ℂ)^4) * Graph.D₄ (g.single τ) 4 0
  limitFormula : ∀ τ, E τ = -(3 * (τ.val.im : ℂ) / π) * Graph.D₂ (g.single τ) 1 1
  axis : E endpoint = a.E v
  /-- The local continuation of K-c with the conjugate variable frozen. -/
  germ : Graph.Upper → ℂ → Brown.Quad
  omega : ∀ τ, Brown.Omega (germ τ) τ.val (G₄ τ) (E τ)
  atEndpoint : germ endpoint rho = k - Brown.correction d.m₃
  raising : ∀ τ, g.D g.brown τ =
    Brown.raise τ.val (fun t => Brown.normalized (conj τ.val) t (germ τ t))
  top : g.atCM g.brown = Brown.normalized (conj rho) rho (germ endpoint rho)
  product : g.atCM g.product =
    Graph.D₄ (g.single endpoint) 3 1 * Graph.D₂ (g.single endpoint) 1 1

variable {a : Axis} {d : Density} {k : Brown.Quad} {p : Brown.Periods}
  {g : Graph.Data F} {z : CM.Values}

theorem normalized_derivative (b : Comparison a d k g) (τ : Graph.Upper) :
    g.D g.brown τ = 3 * Graph.D₄ (g.single τ) 4 0 * Graph.D₂ (g.single τ) 1 1 := by
  have hy : (τ.val.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.property.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [b.raising, Brown.top_derivative τ.property (b.omega τ), b.weightFour, b.limitFormula]
  field_simp
  ring

/-- The mixed product disappears precisely at the unit endpoint. -/
theorem brown_at_CM (check : SageChecks) (s : SV a d) (h : AxisLaws a)
    (b : Comparison a d k g) (l : Graph.Laws g) :
    Brown.top (k - Brown.correction d.m₃) =
      (1 / (10 * (π : ℂ)^4)) * g.atCM (Graph.primitive g) := by
  have hz := b.limitFormula endpoint
  rw [b.axis, endpoint_unit s h] at hz
  have hn : -(3 * (endpoint.val.im : ℂ) / π) ≠ 0 := by
    have h₁ : (endpoint.val.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr endpoint.property.ne'
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) h₁)
      (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
  rw [Complex.ofReal_zero] at hz
  have hp : g.atCM g.product = 0 := by
    rw [b.product, (mul_eq_zero.mp hz.symm).resolve_left hn, mul_zero]
  have e := b.top
  rw [b.atEndpoint, Brown.normalized_rho, Graph.identify_seven l check.seven (normalized_derivative b),
    Graph.seven_eq_twenty l check.seven check.primitive, map_add, map_smul, hp,
    smul_zero, add_zero] at e
  have hv : (v : ℂ)^2 = 1/15 := by rw [← Complex.ofReal_pow, v_sq]; norm_num
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [e, hv]
  field_simp
  ring

theorem mahler_primitive (check : SageChecks) (s : SV a d) (h : AxisLaws a)
    (path : Brown.PathData a d p k) (b : Comparison a d k g) (l : Graph.Laws g) :
    mahler = 6 / (5 * √15 * π^5) * (g.atCM (Graph.primitive g)).re := by
  rw [Brown.CM s h path, brown_at_CM check s h b l]
  have hc : 1 / (10 * (π : ℂ)^4) = ((1 / (10 * π^4) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, v]
  field_simp
  ring

/-- Analytic inputs for the CM lattice. Each trace law concerns individual
summands. The three four-line identities are proved in Rows. -/
structure LatticeLaws (g : Graph.Data F) (z : CM.Values) : Prop where
  symmetry : CM.Symmetry z
  distribution : CM.Distribution z
  reflection : ∀ i j, Nonempty (CM.ReflectionTrace z i j)
  fourier : ∀ t i j, CM.Admissible t i j → Nonempty (CM.FourierTrace z t i j)
  graphs : Transfer.GraphExpansion g z
  singles : Transfer.SingleExpansion z

theorem primitive_lattice (cert : CM.Certificate) (h : LatticeLaws g z) :
    (g.atCM (Graph.primitive g)).re = 5/31 * (4*A + 9*B) := by
  have he := CM.reduce z cert h.symmetry h.distribution h.reflection h.fourier
  have hs := Transfer.single_pair h.singles
  rw [Transfer.primitive_at_CM h.graphs, he]
  have r₀ : (40/31 : ℂ) = ((40/31 : ℝ) : ℂ) := by norm_num
  have r₁ : (90/31 : ℂ) = ((90/31 : ℝ) : ℂ) := by norm_num
  have r₂ : (16 : ℂ) = ((16 : ℝ) : ℂ) := by norm_num
  rw [r₀, r₁, r₂, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, hs.1, hs.2]
  ring

theorem primitive_L (cert : SageChecks) (sturm : Sturm60)
    (h : LatticeLaws g z) :
    (g.atCM (Graph.primitive g)).re = 16875 / 32 * L15 := by
  rw [primitive_lattice cert.matrix h, L_lattice convergence (sturm cert.coefficients)]
  ring

/-- Rodriguez–Villegas's m₄ identity via the CM value at i/√15.
The hypotheses are the analytic facts and finite certificates listed above. -/
theorem m4 {K : ℂ → Brown.Quad} {density : ℝ → ℝ}
    (cert : SageChecks) (sturm : Sturm60) (s : Level.Input density) (h : Level.Modular)
    (path : Brown.RawPath Level.axis (Level.density density) K p)
    (b : Comparison Level.axis (Level.density density) (K rho) g)
    (l : Graph.Laws g) (cm : LatticeLaws g z) :
    mahler = 675 * √15 / (16 * π^5) * L15 := by
  have axis := Level.laws h
  rw [mahler_primitive cert (Level.inputs s) axis (Brown.path_data path axis) b l,
    primitive_L cert sturm cm]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  ring

end M4
