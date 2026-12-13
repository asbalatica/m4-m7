import M4.Integral

/-!
# Explicit level-six functions on the ray

Here q is the nome of (1+iy)/2. For the two Eisenstein series the
four arguments q²,q⁶,q,q³ correspond to iy,3iy,(1+iy)/2,(1+3iy)/2.
Only positive heights are used.
-/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace M4.Level

def nome (y : ℝ) := -Real.exp (-π*y)
def euler (q : ℝ) := ∏' n : ℕ, (1-q^(n+1))
def lambert (k : ℕ) (q : ℝ) :=
  ∑' n : ℕ, ((n+1:ℕ):ℝ)^k * q^(n+1) / (1-q^(n+1))

def E₂ (q : ℝ) := 1 - 24 * lambert 1 q
def E₄ (q : ℝ) := 1 + 240 * lambert 3 q

def G₂ (y : ℝ) :=
  let q := nome y
  (-E₂ (q^2))/4 + E₂ q/8 - 3*E₂ (q^6)/4 + 3*E₂ (q^3)/8

def G₄ (y : ℝ) :=
  let q := nome y
  (E₄ (q^2) - 9*E₄ (q^6) - E₄ q + 9*E₄ (q^3))/120

def t (y : ℝ) :=
  let q := nome y
  (-q) * (euler (q^2)*euler (q^6)/(euler q*euler (q^3)))^6

def f (y : ℝ) :=
  let q := nome y
  (euler q*euler (q^3))^4 / (euler (q^2)*euler (q^6))^2

def E (y : ℝ) := -Real.log (64*t y)
def smyth : ℝ := 7 * (∑' n : ℕ, 1/((n+1:ℕ):ℝ)^3) / (2*π^2)
def density (a : ℝ → ℝ) : Density :=
  ⟨smyth, a, fun y => 64*t y, fun y => -deriv t y / π, f⟩

def integrand (y : ℝ) := 6*y*G₄ y*E y

/-- Normalize the antiderivative to zero at infinity. This definition
precedes the comparison with Brown's middle coefficient. -/
def axis : Axis :=
  ⟨G₄,G₂,E,fun y => (∫ t' in Ioi v, integrand t') - ∫ t' in v..y, integrand t'⟩

/-- The change of variables and the density inputs from §§4–5,
together with the level-six weight-four identity. -/
structure Input (a : ℝ → ℝ) : Prop where
  jensen : mahler = smyth - (density a).J 1 / 2
  endpoint : 64*t (5*v) = 1
  atCusp : Tendsto (fun y => 64*t y) atTop (𝓝 0)
  bounds : ∀ y ≥ 5*v, 64*t y ∈ Ioc 0 1
  measurable : StronglyMeasurable (density a).integrand
  integrable : IntegrableOn (density a).integrand (Icc 0 1)
  continuous : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousAt a r
  formula : ∀ y ≥ 5*v, a (64*t y) = 3*y / (8*π) * f y
  diff : ∀ y ≥ 5*v, DifferentiableAt ℝ t y
  eisenstein : ∀ y ≥ 5*v, G₄ y = 2 * (-deriv t y / π) * f y

/-- The modular transformations, the logarithmic derivative of the
unit and the estimates on the ray. -/
structure Modular : Prop where
  odd₄ : ∀ y > 0, G₄ (fricke y) = -9*y^4*G₄ y
  evenE : ∀ y > 0, E (fricke y) = E y
  dE : ∀ y > 0, HasDerivAt E (-2*π*G₂ y) y
  continuous₂ : ContinuousOn G₂ (Ioi 0)
  continuous₄ : ContinuousOn G₄ (Ioi 0)
  decay : IntegrableOn integrand (Ioi v)

variable {a : ℝ → ℝ}

theorem inputs (s : Input a) : SV axis (density a) := by
  refine ⟨s.jensen, s.endpoint, s.atCusp, s.bounds, s.measurable, s.integrable,
    s.continuous, s.formula, ?_, fun _ _ => rfl, s.eisenstein⟩
  intro y hy
  change HasDerivAt (fun t' => 64*t t') (-64*π*(-deriv t y / π)) y
  convert! (s.diff y hy).hasDerivAt.const_mul 64 using 1
  field_simp

theorem laws (h : Modular) : AxisLaws axis := by
  have he : ContinuousOn E (Ioi 0) := fun y hy => (h.dE y hy).continuousAt.continuousWithinAt
  have hi : ContinuousOn integrand (Ioi 0) :=
    (((continuousOn_const.mul continuousOn_id).mul h.continuous₄).mul he)
  refine ⟨h.odd₄, h.evenE, h.dE, ?_, h.continuous₂, ?_, h.decay⟩
  · intro y hy
    have sub : uIcc v y ⊆ Ioi (0:ℝ) := fun r hr =>
      lt_of_lt_of_le (lt_min v_pos hy) hr.1
    exact (intervalIntegral.integral_hasDerivAt_right
      (hi.mono sub).intervalIntegrable (hi.stronglyMeasurableAtFilter isOpen_Ioi y hy)
      (hi.continuousAt (Ioi_mem_nhds hy))).const_sub _
  · simpa [axis] using (intervalIntegral_tendsto_integral_Ioi v h.decay tendsto_id).const_sub
      (∫ t' in Ioi v, integrand t')

/-- The actual CM integral in equation (sv-double), with z=iy. -/
theorem double_eisenstein (s : Input a) (h : Modular) :
    mahler = smyth + ∫ y in Ioi v, -12*π*y*G₄ y * ∫ t' in v..y, G₂ t' :=
  mahler_double_integral (inputs s) (laws h)

end M4.Level
