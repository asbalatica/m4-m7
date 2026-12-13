import M4.Brown

/-!
# From the uncorrected Brown integral to the period equations

Only the four cusp restrictions, the prescribed sign and the limits
at infinity and zero in the level-six calculation are used here.
-/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace M4.Brown

variable {K : ℂ → Quad} {p : Periods}
def T₂ (z : ℂ) := z + 2
def W₃ (z : ℂ) := -1 / (3*z)
def U₆ (z : ℂ) := z / (1-6*z)
def ray (y : ℝ) := (y : ℂ) * Complex.I

/-- These constants come from integrating the equivariant closed form.
The Fricke defect uses +K because the form is Fricke odd. -/
structure Defects (K : ℂ → Quad) (p : Periods) : Prop where
  t : ∀ z : ℂ, 0 < z.im → T (K (T₂ z)) = K z + p.t
  u : ∀ z : ℂ, 0 < z.im → U (K (U₆ z)) = K z + p.u
  w : ∀ z : ℂ, 0 < z.im → W (K (W₃ z)) = p.w - K z

private theorem rho_im : 0 < rho.im := by simpa [rho] using v_pos

theorem fricke_constant (h : Defects K p) : W p.w = p.w := by
  have h₁ : 0 < (W₃ rho).im := by
    have hv := v_pos
    simp [W₃, rho, Complex.div_im, Complex.normSq_apply]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have e := h.w (W₃ rho) h₁
  have nz : rho ≠ 0 := fun e => by have := rho_im; simp [e] at this
  rw [show W₃ (W₃ rho) = rho by unfold W₃; field_simp] at e
  have eq := congrArg W e
  have sub (x y : Quad) : W (x-y) = W x - W y := by
    simp [W, Prod.ext_iff]
    exact ⟨by ring, by ring, by ring⟩
  rw [fricke_involution, sub, h.w _ rho_im] at eq
  exact sub_eq_zero.mp (by
    calc W p.w - p.w = (W p.w - (p.w - K rho)) - K rho := by abel
         _ = 0 := by rw [← eq, sub_self])

theorem rel (h : Defects K p) : T p.w - p.t = W p.u + p.w := by
  have hu : W₃ (T₂ rho) = U₆ (W₃ rho) := by
    have nz : rho ≠ 0 := fun e => by have := rho_im; simp [e] at this
    unfold W₃ T₂ U₆
    rw [show 1 - 6 * (-1 / (3*rho)) = (rho+2)/rho by field_simp; ring]
    rw [div_div_eq_mul_div]
    simp only [div_eq_mul_inv, mul_inv]
    field_simp
  have h₁ : 0 < (W₃ rho).im := by
    have hv := v_pos
    simp [W₃, rho, Complex.div_im, Complex.normSq_apply]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have h₂ : 0 < (T₂ rho).im := by simpa [T₂] using rho_im
  have sub (x y : Quad) : T (x-y) = T x - T y := by
    simp [T, slash, Prod.ext_iff]
    constructor <;> ring
  have add (x y : Quad) : W (x+y) = W x + W y := by
    simp [W, Prod.ext_iff]
    exact ⟨by ring, by ring, by ring⟩
  have e := fricke_translation (K (W₃ (T₂ rho)))
  rw [h.w _ h₂, sub, h.t _ rho_im, hu, h.u _ h₁, add, h.w _ rho_im] at e
  calc T p.w - p.t = T p.w - (K rho + p.t) + K rho := by abel
       _ = _ := by rw [e]; abel

/-- Constant term of the primitive on the horizontal line at infinity. -/
def leading (m y x : ℝ) : Quad :=
  (0, 0, Complex.I * π * (m : ℂ)/3 * (x - Complex.I*y))

/-- Cusp estimates and the [Y²] exact differential on the imaginary axis. -/
structure Limits (K : ℂ → Quad) (m : ℝ) where
  left : Tendsto (fun y => K (ray y) - leading m y 0) atTop (𝓝 0)
  right : Tendsto (fun y => T (K (T₂ (ray y))) - leading m y 2) atTop (𝓝 0)
  boundaryProduct : ℝ → ℂ
  decay : Tendsto boundaryProduct atTop (𝓝 0)
  exactDifferential : ∀ y > 0, (K (W₃ (ray y))).2.2 =
    (boundaryProduct y - ((2*(m : ℂ)/3) * (-6 * Real.log 2))) / 2

theorem y_boundary {m : ℝ} (h : Defects K p) (c : Limits K m) :
    p.w.2.2 = -(1/2 : ℂ) * ((2*(m : ℂ)/3) * (-6 * Real.log 2)) := by
  let B := (2*(m : ℂ)/3) * (-6 * Real.log 2)
  have he : Tendsto (fun y => (K (ray y)).1) atTop (𝓝 0) := by
    simpa [leading, Function.comp_def] using (continuous_fst.tendsto (0 : Quad)).comp c.left
  have ht : Tendsto (fun _ : ℝ => p.w.2.2) atTop (𝓝 ((0:ℂ)/3 + (0-B)/2)) := by
    refine ((he.div_const 3).add ((c.decay.sub_const B).div_const 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have h₁ : 0 < (W₃ (ray y)).im := by
      simp [W₃, ray, Complex.div_im, Complex.normSq_apply]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
    have e := h.w (W₃ (ray y)) h₁
    have nz : ray y ≠ 0 := by simp [ray,hy.ne']
    rw [show W₃ (W₃ (ray y)) = ray y by unfold W₃; field_simp] at e
    have e' := congrArg (fun q : Quad => q.2.2) e
    change (K (ray y)).1/3 = p.w.2.2 - (K (W₃ (ray y))).2.2 at e'
    rw [c.exactDifferential y hy] at e'
    exact (sub_eq_iff_eq_add.mp e'.symm).symm
  rw [tendsto_nhds_unique tendsto_const_nhds ht]
  unfold B
  ring

theorem cusp_data {m : ℝ} (h : Defects K p) (c : Limits K m) :
    CuspData p m := by
  refine ⟨?_, fricke_constant h, y_boundary h c⟩
  let δ : Quad := (0, 0, Complex.I * π * (2*(m : ℂ)/3))
  have ht : Tendsto (fun _ : ℝ => p.t - δ) atTop (𝓝 0) := by
    have e := c.right.sub c.left
    rw [sub_zero] at e
    refine e.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have w : leading m y 2 = leading m y 0 + δ := by
      simp [leading, δ, Prod.ext_iff]; ring
    rw [h.t _ (by simpa [ray] using hy), w]
    abel
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

private theorem real_sub (x y : Quad) : realPart (x-y) = realPart x - realPart y := by
  simp [realPart]

private theorem real_T (x : Quad) : realPart (T x) = T (realPart x) := by
  norm_num [realPart,T,slash,Prod.ext_iff,Complex.mul_re,Complex.mul_im]

private theorem real_U (x : Quad) : realPart (U x) = U (realPart x) := by
  norm_num [realPart,U,slash,Prod.ext_iff,Complex.mul_re,Complex.mul_im]

/-- The c₂ column in the level-six cusp table. -/
def c₂ : Cusp → ℂ
  | .infinity => -1/2
  | .zero => -1/6
  | .third => 1
  | .one => 1/3

/-- X² coefficient of half the horizontal integral of Ω, retaining
the linear terms from both real-analytic Eisenstein series. -/
def horizontal (s : Cusp) (y : ℝ) : ℂ :=
  let (width,c₁,b) := cuspTable s
  Complex.I * π * width *
    (c₁ * (-2*π*c₂ s*y + b) - (-2*π*c₁*y) * c₂ s)

def CuspEstimates (p : Periods) : Prop :=
  ∀ s, Tendsto (fun y => restriction p s - horizontal s y) atTop (𝓝 0)

theorem cusp_periods (h : CuspEstimates p) : CuspPeriods p := by
  intro s
  let z := Complex.I * π * (cuspTable s).1 * (cuspTable s).2.2 * (cuspTable s).2.1
  have e : Tendsto (fun _ : ℝ => restriction p s - z) atTop (𝓝 0) := by
    refine (h s).congr' ?_
    filter_upwards with y
    simp only [horizontal,z]
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds e)

/-- On z = iy, the XY coefficient of ℰ₁ vanishes. The first term
of Ω/2 has middle coefficient ½ (-2π G₄)(-2iy) ℰ₂. -/
def Vertical (a : Axis) (K : ℂ → Quad) : Prop :=
  ∀ y > 0, HasDerivAt (fun t => (K (ray t)).2.1.im)
    ((-2 * π * a.G₄ y)*(-2*y)*a.E y/2) y

theorem middle {a : Axis} {m : ℝ} (l : Limits K m) (h : AxisLaws a) (b : Vertical a K) :
    a.K v = -(3 / π) * (K rho).2.1.im := by
  have e : Tendsto (fun y => (K (ray y)).2.1.im) atTop (𝓝 0) := by
    have hc : Continuous (fun q : Quad => q.2.1.im) :=
      Complex.continuous_im.comp (continuous_fst.comp continuous_snd)
    simpa [Function.comp_def, leading] using (hc.tendsto 0).comp l.left
  let g := fun y => -(3 / π) * (K (ray y)).2.1.im
  have h0 : Tendsto g atTop (𝓝 0) := by simpa [g] using e.const_mul (-(3 / π))
  have hg (y : ℝ) (hy : 0 < y) : HasDerivAt g (-outer a y) y := by
    convert! (b y hy).const_mul (-(3 / π)) using 1
    unfold outer
    field_simp
    ring
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto (f := g) (f' := fun y => -outer a y)
    (a := v) (hg v v_pos).continuousAt.continuousWithinAt
    (fun y hy => hg y (lt_trans v_pos hy)) h.decay.neg h0
  have eq' := integral_Ioi_of_hasDerivAt_of_tendsto (f := a.K) (f' := fun y => -outer a y)
    (a := v) (h.dK v v_pos).continuousAt.continuousWithinAt
    (fun y hy => h.dK y (lt_trans v_pos hy)) h.decay.neg h.atCusp
  exact sub_right_inj.mp (eq'.symm.trans eq)

/-- At ρ and its translates the real defect of K is the same constant,
since ℰ₂ vanishes throughout that orbit. -/
structure RawPath (a : Axis) (d : Density) (K : ℂ → Quad) (p : Periods) where
  defects : Defects K p
  periods : CuspEstimates p
  es : EichlerShimura p
  limits : Limits K d.m₃
  vertical : Vertical a K
  realT : a.E v = 0 → realPart (K (T₂ rho)) = realPart (K rho)
  realU : a.E v = 0 → realPart (K (U₆ rho)) = realPart (K rho)

theorem path_data {a : Axis} {d : Density} (b : RawPath a d K p) (h : AxisLaws a) :
    PathData a d p (K rho) := by
  refine ⟨cusp_periods b.periods, ⟨b.es⟩, rel b.defects, cusp_data b.defects b.limits, middle b.limits h b.vertical, ?_⟩
  intro c hc hz
  constructor
  · have e : T (K (T₂ rho) - c) = K rho - c := by
      have sub (x y : Quad) : T (x-y) = T x - T y := by
        simp [T, slash, Prod.ext_iff]
        constructor <;> ring
      rw [sub, b.defects.t _ rho_im,
        ← sub_eq_zero.mp (show p.t + c - T c = 0 from hc.1)]
      abel
    have r := congrArg realPart e
    rw [real_T, real_sub, b.realT hz, ← real_sub] at r
    exact r
  · have e : U (K (U₆ rho) - c) = K rho - c := by
      have sub (x y : Quad) : U (x-y) = U x - U y := by
        simp [U, slash, Prod.ext_iff]
        constructor <;> ring
      rw [sub, b.defects.u _ rho_im,
        ← sub_eq_zero.mp (show p.u + c - U c = 0 from hc.2.1)]
      abel
    have r := congrArg realPart e
    rw [real_U, real_sub, b.realU hz, ← real_sub] at r
    exact r

end M4.Brown
