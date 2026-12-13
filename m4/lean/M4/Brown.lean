import M4.Integral
import Mathlib.Tactic.LinearCombination

/-!
# Equivariant completion in degree two

We use the four cusp restrictions in m4-integral-input.tex, followed
by the Fricke-equivariant Eichler–Shimura isomorphism in weight four.
T denotes the translation by two. The periods t,u,r,s correspond to
∞, 0, -1 and -1/3, and w is the Fricke constant. The Fricke signs force
the parabolic class to vanish.
-/
noncomputable section
open Real
namespace M4.Brown

/-- Coefficients of x X² + y XY + z Y². -/
abbrev Quad := ℂ × ℂ × ℂ

def slash (a b c d : ℂ) (q : Quad) : Quad :=
  let (x,y,z) := q
  (x*a^2+y*a*c+z*c^2, 2*x*a*b+y*(a*d+b*c)+2*z*c*d, x*b^2+y*b*d+z*d^2)

def T := slash 1 2 0 1
def U := slash 1 0 (-6) 1
def R := slash 4 3 (-3) (-2)
def V := slash 4 1 (-9) (-2)
def W (q : Quad) : Quad := (3*q.2.2, -q.2.1, q.1/3)

theorem fricke_involution (q : Quad) : W (W q) = q := by
  ext1 <;> simp [W]
  all_goals try ring

theorem fricke_translation (q : Quad) : T (W q) = W (U q) := by
  simp only [T, W, U, slash, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- Constant defects K|g-K for g=T,U,R,V, and K|W+K for W. -/
structure Periods where
  t : Quad
  u : Quad
  r : Quad
  s : Quad
  w : Quad

def shift (p : Periods) (c : Quad) : Periods :=
  ⟨p.t + c - T c, p.u + c - U c, p.r + c - R c, p.s + c - V c, p.w - c - W c⟩

def Equivariant (q : Periods) : Prop :=
  q.t = 0 ∧ q.u = 0 ∧ q.r = 0 ∧ q.s = 0

inductive Cusp where
  | infinity | zero | third | one

/-- Width, constant term of G₄, and constant term of ℰ₂. -/
def cuspTable : Cusp → ℂ × ℂ × ℂ
  | .infinity => (2, 0, -6 * Real.log 2)
  | .zero => (6, 0, -6 * Real.log 2)
  | .third => (1, 1, 0)
  | .one => (3, -1/9, 0)

/-- [X²] after applying the scaling matrix at the given cusp. -/
def restriction (p : Periods) : Cusp → ℂ
  | .infinity => p.t.1
  | .zero => p.u.2.2
  | .third => p.s.1 - 3*p.s.2.1 + 9*p.s.2.2
  | .one => p.r.1 - p.r.2.1 + p.r.2.2

def Parabolic (p : Periods) := ∀ s, restriction p s = 0

/-- The finite part of the horizontal integral in the cusp coinvariants. -/
def CuspPeriods (p : Periods) := ∀ s,
  let (h,c,b) := cuspTable s
  restriction p s = Complex.I * π * h * b * c

theorem parabolic {p : Periods} (hp : CuspPeriods p) : Parabolic p := by
  intro s
  rw [hp s]
  cases s <;> simp

/-- The two components of the parabolic class in the basis of the
level-six eta product and its conjugate. The sign of the form Ω gives
anti-invariance. The generator of S₄ is Fricke even. -/
structure EichlerShimura (p : Periods) where
  period : ℂ × ℂ
  fricke : ℂ × ℂ
  anti : Parabolic p → fricke = -period
  even : Parabolic p → fricke = period
  kernel : Parabolic p → period = 0 → ∃ c, Equivariant (shift p c)

theorem coboundary {p : Periods} (hp : CuspPeriods p) (e : EichlerShimura p) :
    ∃ c, Equivariant (shift p c) := by
  have h := parabolic hp
  apply e.kernel h
  have eq := (e.even h).symm.trans (e.anti h)
  simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at eq ⊢
  exact ⟨by linear_combination eq.1 / 2, by linear_combination eq.2 / 2⟩

/-- Invariant constants are already killed by the two unipotents. -/
theorem no_constants {c : Quad} (h : T c = c) (k : U c = c) : c = 0 := by
  simp [T, U, slash, Prod.ext_iff] at h k ⊢
  exact ⟨h.1, by linear_combination h.2 / 2 - 2*h.1, k.2⟩

theorem uniqueness {p : Periods} {c d : Quad} (hc : Equivariant (shift p c))
    (hd : Equivariant (shift p d)) : c = d := by
  have ht : T (c-d) = T c - T d := by
    simp [T, slash, Prod.ext_iff]
    constructor <;> ring
  have hu : U (c-d) = U c - U d := by
    simp [U, slash, Prod.ext_iff]
    constructor <;> ring
  apply sub_eq_zero.mp
  apply no_constants
  · rw [ht, ← sub_eq_zero.mp (show p.t + c - T c = 0 from hc.1),
      ← sub_eq_zero.mp (show p.t + d - T d = 0 from hd.1), add_sub_add_left_eq_sub]
  · rw [hu, ← sub_eq_zero.mp (show p.u + c - U c = 0 from hc.2.1),
      ← sub_eq_zero.mp (show p.u + d - U d = 0 from hd.2.1), add_sub_add_left_eq_sub]



/-- The imaginary XY coefficient is π m₃ / 3. The Y² coefficient is
the finite part of -½ ℰ₁ ℰ₂ at infinity, with zero contribution at 0. -/
def correction (m : ℝ) : Quad :=
  (0, Complex.I * π * m / 3, 2 * (m : ℂ) * Real.log 2)

/-- Cusp data before solving for the correction. The leading Y² coefficient
of ℰ₁ is 2m₃/3 and the constant term of ℰ₂ is -6 log 2. -/
structure CuspData (p : Periods) (m : ℝ) : Prop where
  translation : p.t = (0, 0, Complex.I * π * (2*(m : ℂ)/3))
  symmetric : W p.w = p.w
  boundary : p.w.2.2 = -(1/2 : ℂ) * ((2*(m : ℂ)/3) * (-6 * Real.log 2))

/-- For an equivariant M = K-c, the constant M|W + M is invariant
under T and W, hence under U as well. -/
theorem fricke_zero {p : Periods} {c : Quad} (hc : Equivariant (shift p c))
    (h : T p.w - p.t = W p.u + p.w) (hw : W p.w = p.w) :
    (shift p c).w = 0 := by
  have ht : T (shift p c).w = (shift p c).w := by
    have he : T (shift p c).w - (shift p c).t = W (shift p c).u + (shift p c).w := by
      simp only [shift, T, W, U, slash, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.ext_iff] at h ⊢
      exact ⟨by linear_combination h.1, by linear_combination h.2.1,
        by linear_combination h.2.2⟩
    rw [hc.1, hc.2.1, show W 0 = 0 by simp [W, Prod.ext_iff], sub_zero, zero_add] at he
    exact he
  have hw' : W (shift p c).w = (shift p c).w := by
    have sub (x y : Quad) : W (x-y) = W x - W y := by
      simp [W, Prod.ext_iff]
      exact ⟨by ring, by ring, by ring⟩
    change W (p.w-c-W c) = p.w-c-W c
    rw [sub, sub, hw, fricke_involution]
    abel
  apply no_constants ht
  rw [← fricke_involution (U _), ← fricke_translation, hw', ht, hw']

theorem completion {p : Periods} {m : ℝ} (hp : CuspPeriods p) (e : EichlerShimura p)
    (rel : T p.w - p.t = W p.u + p.w) (b : CuspData p m) :
    Equivariant (shift p (correction m)) ∧ (shift p (correction m)).w = 0 := by
  obtain ⟨c, hc⟩ := coboundary hp e
  have hw := fricke_zero hc rel b.symmetric
  have t : p.t + c - T c = 0 := hc.1
  have w : p.w - c - W c = 0 := hw
  have hx : c = correction m := by
    simp only [T, W, slash, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, b.translation, b.boundary, correction] at t w ⊢
    exact ⟨by linear_combination -t.2.1/4,
      by linear_combination (t.2.1 - t.2.2)/2,
      by linear_combination -w.2.2 + t.2.1/12⟩
  rw [← hx]
  exact ⟨hc, hw⟩

theorem unique_completion {p : Periods} (hp : CuspPeriods p) (e : EichlerShimura p) :
    ∃! c, Equivariant (shift p c) := by
  obtain ⟨c, hc⟩ := coboundary hp e
  exact ⟨c, hc, fun _ h' => uniqueness h' hc⟩

def realPart (q : Quad) : Quad := (q.1.re, q.2.1.re, q.2.2.re)

/-- Evaluate M(X,1) at X = ρ̄ and divide by (ρ̄ - ρ)². -/
def top (q : Quad) : ℂ :=
  ((v : ℂ)^2*q.1 + Complex.I*v*q.2.1 - q.2.2) / (4*(v : ℂ)^2)

theorem extract_top (q : Quad) (hz : realPart q = 0) :
    -(3 / π) * q.2.1.im = 12 * v / π * (top q).re := by
  simp [realPart, Prod.ext_iff] at hz
  have hv := v_pos
  have den : (4 : ℂ)*(v : ℂ)^2 = ((4*v^2 : ℝ) : ℂ) := by push_cast; rfl
  rw [top, den, Complex.div_ofReal_re]
  simp [hz.1, hz.2.2, ← Complex.ofReal_pow]
  field_simp
  ring

/-- Analytic data from the closed Brown form. The last hypothesis expresses
that the constant Re M - ℰ₁ℰ₂/2 is invariant. At ℰ₂(ρ)=0 only Re M remains. -/
structure PathData (a : Axis) (d : Density) (p : Periods) (k : Quad) : Prop where
  par : CuspPeriods p
  es : Nonempty (EichlerShimura p)
  rel : T p.w - p.t = W p.u + p.w
  cusps : CuspData p d.m₃
  middle : a.K v = -(3 / π) * k.2.1.im
  invariant : ∀ c, Equivariant (shift p c) → a.E v = 0 →
    T (realPart (k-c)) = realPart (k-c) ∧ U (realPart (k-c)) = realPart (k-c)

theorem CM {a : Axis} {d : Density} {p : Periods} {k : Quad}
    (s : SV a d) (h : AxisLaws a) (b : PathData a d p k) :
    mahler = 12*v / π * (top (k - correction d.m₃)).re := by
  obtain ⟨e⟩ := b.es
  have he := (completion b.par e b.rel b.cusps).1
  have hi := b.invariant _ he (endpoint_unit s h)
  rw [← extract_top _ (no_constants hi.1 hi.2), mahler_double_integral s h,
    ← K_as_double_integral s h, b.middle]
  simp [correction]
  field_simp
  ring

end M4.Brown
