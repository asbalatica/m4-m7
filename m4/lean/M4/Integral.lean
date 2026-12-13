import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Shinder–Vlasenko integral and its CM endpoint

All functions on the imaginary axis use the real parameter y, with w = iy.
The pullback z = (1+w)/2 has μ' = -64π Dt and G₄(w) = **+** 2(Dt)f(z).
This uses the orientation in result/mahler_level12/level12.tex.
Here K denotes (3i/π)[XY]K in the polynomial notation of the paper.
-/

noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace M4

/-- Probability Haar coordinates, with each angle measured in turns. -/
def mahler : ℝ :=
  ∫ t in Icc (0 : Fin 4 → ℝ) 1, Real.log ‖(1 : ℂ) +
    ∑ j : Fin 4, Complex.exp (2 * π * (t j : ℂ) * Complex.I)‖

def v : ℝ := 1 / √15
def rho : ℂ := (v : ℂ) * Complex.I

theorem v_pos : 0 < v := by unfold v; positivity
theorem v_sq : v^2 = 1/15 := by
  rw [v, div_pow, Real.sq_sqrt (by norm_num), one_pow]

def fricke (y : ℝ) := 1 / (3*y)

theorem fricke_endpoints : fricke v = 5*v ∧ fricke (5*v) = v := by
  have hv := v_pos
  unfold fricke
  constructor <;> rw [div_eq_iff (by positivity)] <;> nlinarith only [v_sq]

/-- The real restrictions of G₄, G₂, the modular unit logarithm ℰ₂ and
the middle coefficient of Brown's tangential primitive. -/
structure Axis where
  G₄ : ℝ → ℝ
  G₂ : ℝ → ℝ
  E : ℝ → ℝ
  K : ℝ → ℝ

def outer (a : Axis) (y : ℝ) := 6 * y * a.G₄ y * a.E y
def doubleIntegrand (a : Axis) (y : ℝ) :=
  -12 * π * y * a.G₄ y * ∫ t in v..y, a.G₂ t

/-- Restrictions of the modular transformations, differential equations
and cusp estimates. No endpoint evaluation is assumed. -/
structure AxisLaws (a : Axis) : Prop where
  odd₄ : ∀ y > 0, a.G₄ (fricke y) = -9*y^4*a.G₄ y
  evenE : ∀ y > 0, a.E (fricke y) = a.E y
  dE : ∀ y > 0, HasDerivAt a.E (-2 * π * a.G₂ y) y
  dK : ∀ y > 0, HasDerivAt a.K (-outer a y) y
  continuous₂ : ContinuousOn a.G₂ (Ioi 0)
  atCusp : Tendsto a.K atTop (𝓝 0)
  decay : IntegrableOn (outer a) (Ioi v)

/-- Shinder–Vlasenko, §§4–5. J(s) is the primitive ∫₀ˢ a*(μ) log μ dμ.
Using the primitive needs only its derivative on the parametrized ray.
The field m₃ stores Smyth's constant, shared with the cusp calculation. -/
structure Density where
  m₃ : ℝ
  density : ℝ → ℝ
  μ : ℝ → ℝ
  Dt : ℝ → ℝ
  f : ℝ → ℝ

def Density.integrand (d : Density) (u : ℝ) := d.density u * Real.log u
def Density.J (d : Density) (s : ℝ) := ∫ u in (0 : ℝ)..s, d.integrand u

structure SV (a : Axis) (d : Density) : Prop where
  jensen : mahler = d.m₃ - d.J 1 / 2
  endpoint : d.μ (5*v) = 1
  atCusp : Tendsto d.μ atTop (𝓝 0)
  bounds : ∀ y ≥ 5*v, d.μ y ∈ Ioc 0 1
  measurable : StronglyMeasurable d.integrand
  integrable : IntegrableOn d.integrand (Icc 0 1)
  continuous : ∀ t ∈ Ioc (0 : ℝ) 1, ContinuousAt d.density t
  density : ∀ y ≥ 5*v, d.density (d.μ y) = 3*y / (8*π) * d.f y
  param : ∀ y ≥ 5*v, HasDerivAt d.μ (-64 * π * d.Dt y) y
  unit : ∀ y ≥ 5*v, a.E y = -log (d.μ y)
  eisenstein : ∀ y ≥ 5*v, a.G₄ y = 2 * d.Dt y * d.f y

variable {a : Axis} {d : Density}

theorem SV.atZero (s : SV a d) : Tendsto (d.J ∘ d.μ) atTop (𝓝 0) := by
  have hi : IntegrableOn d.integrand (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact s.integrable
  have hc : ContinuousWithinAt d.J (uIcc 0 1) 0 :=
    intervalIntegral.continuousOn_primitive_interval hi _ left_mem_uIcc
  have ht : Tendsto d.μ atTop (𝓝[uIcc 0 1] 0) := by
    rw [uIcc_of_le zero_le_one, tendsto_nhdsWithin_iff]
    refine ⟨s.atCusp, ?_⟩
    filter_upwards [eventually_ge_atTop (5*v)] with t h
    exact Ioc_subset_Icc_self (s.bounds t h)
  have e := hc.tendsto.comp ht
  rwa [show d.J 0 = 0 by simp [Density.J]] at e

theorem SV.fundamental (s : SV a d) {y : ℝ} (hy : 5*v ≤ y) :
    HasDerivAt d.J (3*y / (8*π) * d.f y * log (d.μ y)) (d.μ y) := by
  have hm := s.bounds y hy
  have hi : IntegrableOn d.integrand (uIcc 0 (d.μ y)) := by
    rw [uIcc_of_le hm.1.le]
    exact s.integrable.mono_set (Icc_subset_Icc_right hm.2)
  rw [← s.density y hy]
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    s.measurable.stronglyMeasurableAtFilter
    ((s.continuous _ hm).mul (Real.continuousAt_log hm.1.ne'))

private theorem stationary {F : ℝ → ℝ} {l r : ℝ} (h : l ≤ r)
    (hd : ∀ y ∈ Icc l r, HasDerivAt F 0 y) : F r = F l := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := l) (b := r) (f := F) (f' := fun _ => 0)
    (by rw [uIcc_of_le h]; exact hd) intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using hi.symm)

theorem endpoint_unit (s : SV a d) (h : AxisLaws a) : a.E v = 0 := by
  rw [← h.evenE v v_pos, fricke_endpoints.1, s.unit _ le_rfl, s.endpoint, log_one, neg_zero]

/-- The Fricke-invariant one-form has zero integral from ρ to 5ρ. -/
theorem move_endpoint (h : AxisLaws a) : a.K (5*v) = a.K v := by
  have hv := v_pos
  have he := stationary (F := fun y => a.K (fricke y) - a.K y)
      (l := v) (r := 5*v) (by linarith) (by
    intro y hy
    have hy0 := lt_of_lt_of_le hv hy.1
    have hw : HasDerivAt fricke (-3 / (3*y)^2) y := by
      unfold fricke
      convert! (hasDerivAt_const y (1 : ℝ)).div ((hasDerivAt_id' y).const_mul 3)
        (by positivity) using 1
      ring
    have ht := ((h.dK (fricke y) (by unfold fricke; positivity)).comp y hw).sub (h.dK y hy0)
    convert! ht using 1
    simp only [outer, h.odd₄ y hy0, h.evenE y hy0]
    unfold fricke
    field_simp
    ring)
  rw [fricke_endpoints.1, fricke_endpoints.2] at he
  linarith

theorem density_pullback (s : SV a d) (h : AxisLaws a) {y : ℝ} (hy : 5*v ≤ y) :
    HasDerivAt (fun t => d.J (d.μ t) / 2 + a.K t) 0 y := by
  have hy0 : 0 < y := lt_of_lt_of_le (by have := v_pos; positivity) hy
  have hd := (((s.fundamental hy).comp y (s.param y hy)).div_const 2).add (h.dK y hy0)
  convert! hd using 1
  rw [outer, s.unit y hy, s.eisenstein y hy]
  field_simp
  ring

theorem mahler_K (s : SV a d) (h : AxisLaws a) : mahler = d.m₃ + a.K v := by
  let F := fun t => d.J (d.μ t) / 2 + a.K t
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F, Function.comp_def] using (s.atZero.div_const 2).add h.atCusp
  have he : F =ᶠ[atTop] fun _ => F (5*v) := by
    filter_upwards [eventually_ge_atTop (5*v)] with b hb
    exact stationary hb fun _ hx => density_pullback s h hx.1
  have hz : F (5*v) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) ht
  dsimp [F] at hz
  rw [s.endpoint, move_endpoint h] at hz
  rw [s.jensen]
  linarith

/-- On the imaginary axis dℰ₂ = -2π G₂ dy. -/
theorem inner_integral (s : SV a d) (h : AxisLaws a) {y : ℝ} (hy : v ≤ y) :
    -2 * π * (∫ t in v..y, a.G₂ t) = a.E y := by
  have sub : uIcc v y ⊆ Ioi (0 : ℝ) := by
    rw [uIcc_of_le hy]
    exact fun _ hx => lt_of_lt_of_le v_pos hx.1
  have hi := (h.continuous₂.mono sub).intervalIntegrable (μ := volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := a.E) (f' := fun t => -2 * π * a.G₂ t)
    (fun t ht => h.dE t (sub ht)) (hi.const_mul _)
  simpa [intervalIntegral.integral_const_mul, endpoint_unit s h] using he

theorem K_as_double_integral (s : SV a d) (h : AxisLaws a) :
    a.K v = ∫ y in Ioi v, doubleIntegrand a y := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := a.K) (f' := fun y => -outer a y) (a := v)
    (h.dK v v_pos).continuousAt.continuousWithinAt
    (fun y hy => h.dK y (lt_trans v_pos hy)) h.decay.neg h.atCusp
  rw [integral_neg, zero_sub, neg_inj] at he
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  unfold doubleIntegrand outer
  rw [← inner_integral s h (le_of_lt hy)]
  ring

theorem mahler_double_integral (s : SV a d) (h : AxisLaws a) :
    mahler = d.m₃ + ∫ y in Ioi v, doubleIntegrand a y := by
  rw [mahler_K s h, K_as_double_integral s h]

end M4
