import M4.Regulator

/-!
# Levin's four-line identity for H(1;x,y)

We sum the rational identity on the whole lattice, then take the
right limit. Each omitted line has zero weight for every s > 0.
The finite part at the simultaneous zero twist is retained.
-/
noncomputable section
open scoped ComplexConjugate
open Real Filter Topology
namespace M4.Levin

variable {E : Type} [AddCommGroup E] [DecidableEq E] {u : ℂ}
  {d : Regulator E u} {x y : E} {Y Z : Finset E}

def val₄ (d : Regulator E u) (s : ℝ) (a b : E) := skew (d.value true s a b)

private theorem compare (d : Regulator E u) (a b : E) :
    d.H a b = d.four a b + ((u-conj u)/(N u*N (1-u)) * d.C (d.M a+b) -
      errorTerm d a b) := by rw [Regulator.four, sub_add_cancel]

/-- Sum, project onto the annihilators and change variables before
applying the rational identity. The three factors compensate for
m^(-s/2), (mn)^(-s/2) and n^(-s/2), respectively. -/
theorem cancel_pos (hu : u ≠ 0) (hv : 1-u ≠ 0) (t : Fibres d.M u x y Y Z)
    {s : ℝ} (hs : 0 < s) :
    val₄ d s x y +
    factor (u^2) s * (∑ a ∈ Y, val₄ d s (-a) (-x)) +
    factor ((u*(1-u))^2) s * (∑ a ∈ Y, ∑ b ∈ Z, val₄ d s (b-a) (-b)) +
    factor ((1-u)^2) s * (∑ b ∈ Z, val₄ d s b (-x-b)) = 0 := by
  let f := d.freq
  have hy : HasSum (f.yy d.v s x Y) (∑ a ∈ Y, val₄ d s (-a) (-x)) := by
    simp_rw [show f.yy d.v s x Y = _ from funext (f.expandY d.v s x Y)]
    exact hasSum_sum fun a _ => d.four_series s hs (-a) (-x)
  have hb : HasSum (f.yz d.v s Y Z) (∑ a ∈ Y, ∑ b ∈ Z, val₄ d s (b-a) (-b)) := by
    simp_rw [show f.yz d.v s Y Z = _ from funext (f.expandYZ d.v s Y Z)]
    exact hasSum_sum fun a _ => hasSum_sum fun b _ => d.four_series s hs (b-a) (-b)
  have hz : HasSum (f.zz d.v s x Z) (∑ b ∈ Z, val₄ d s b (-x-b)) := by
    simp_rw [show f.zz d.v s x Z = _ from funext (f.expandZ d.v s x Z)]
    exact hasSum_sum fun b _ => d.four_series s hs b (-x-b)
  have sy := ((f.injY hu).hasSum_iff (f.supportY d.v s t)).mpr hy
  have sb := ((f.injYZ hu hv).hasSum_iff (f.supportYZ d.v s t)).mpr hb
  have sz := ((f.injZ hv).hasSum_iff (f.supportZ d.v s t)).mpr hz
  have h := (((d.four_series s hs x y).add (sy.mul_left (factor (u^2) s))).add
    (sb.mul_left (factor ((u*(1-u))^2) s))).add (sz.mul_left (factor ((1-u)^2) s))
  apply h.unique
  apply hasSum_zero.congr_fun
  intro r
  change f.term d.v s x y r + _ + _ + _ = (0 : ℂ)
  simp only [Function.comp_apply, f.reindexY d.v s t hu, f.reindexYZ d.v s t hu hv,
    f.reindexZ d.v s t hv, Frequencies.common, Frequencies.term]
  linear_combination f.χ x r.1 * f.χ (-y) r.2 * weighted hu hv d.v hs r.1 r.2

theorem cancel (hu : u ≠ 0) (hv : 1-u ≠ 0) (t : Fibres d.M u x y Y Z) :
    d.four x y + (∑ a ∈ Y, d.four (-a) (-x)) +
    (∑ a ∈ Y, ∑ b ∈ Z, d.four (b-a) (-b)) + (∑ b ∈ Z, d.four b (-x-b)) = 0 := by
  have sy := tendsto_finsetSum Y fun a _ => d.limit hu hv (-a) (-x)
  have sb := tendsto_finsetSum Y fun a _ => tendsto_finsetSum Z fun b _ => d.limit hu hv (b-a) (-b)
  have sz := tendsto_finsetSum Z fun b _ => d.limit hu hv b (-x-b)
  have m := (rescale_limit _ (pow_ne_zero 2 hu)).mul sy
  have mn := (rescale_limit _ (pow_ne_zero 2 (mul_ne_zero hu hv))).mul sb
  have n := (rescale_limit _ (pow_ne_zero 2 hv)).mul sz
  simp only [one_mul] at m mn n
  refine tendsto_nhds_unique ((((d.limit hu hv x y).add m).add mn).add n) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (cancel_pos (d := d) hu hv t hs).symm

variable (d x y Y Z)

private theorem error_ite (a b : E) :
    errorTerm d a b = if a = 0 ∧ b = 0 then errorTerm d 0 0 else 0 := by
  split_ifs with h
  · rw [h.1, h.2]
  · simp [errorTerm, origin, h]

private theorem error_ys (t : Fibres d.M u x y Y Z) :
    (∑ r ∈ Y, errorTerm d (-r) (-x)) = errorTerm d x y := by
  have e (r : E) : errorTerm d (-r) (-x) =
      if r = 0 then (if x = 0 then errorTerm d 0 0 else 0) else 0 := by
    rw [error_ite, ite_and]
    simp
  rw [error_ite d x y]
  simp only [e, Finset.sum_ite_eq', t.memY, map_zero]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy,Ne.symm]

private theorem error_zs (t : Fibres d.M u x y Y Z) :
    (∑ s ∈ Z, errorTerm d s (-x-s)) = errorTerm d x y := by
  have e (s : E) : (s = 0 ∧ -x-s = 0) ↔ s = 0 ∧ x = 0 := by
    by_cases hs : s = 0 <;> simp [hs]
  have f (s : E) : errorTerm d s (-x-s) =
      if s = 0 then (if x = 0 then errorTerm d 0 0 else 0) else 0 := by
    rw [error_ite]
    simp only [e, ite_and]
  rw [error_ite d x y]
  simp only [f, Finset.sum_ite_eq', t.memZ, map_zero, sub_zero]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy,Ne.symm]

private theorem error_both (t : Fibres d.M u x y Y Z) :
    (∑ r ∈ Y, ∑ s ∈ Z, errorTerm d (s-r) (-s)) = errorTerm d x y := by
  have e (s r : E) : (s-r = 0 ∧ -s = 0) ↔ s = 0 ∧ r = 0 := by
    by_cases hs : s = 0 <;> simp [hs]
  have f (r s : E) : errorTerm d (s-r) (-s) =
      if r = 0 then (if s = 0 then errorTerm d 0 0 else 0) else 0 := by
    rw [error_ite]
    simp only [e, and_comm (a := s = 0) (b := r = 0), ite_and]
  rw [error_ite d x y]
  simp only [f, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.sum_const_zero,
    t.memY, t.memZ, map_zero, sub_zero]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx,hy,Ne.symm]

/-- The four-line identity, including the Bloch–Wigner correction when
both twists vanish. No value is discarded at an exceptional twist. -/
theorem four_line_H (hu : u ≠ 0) (hv : 1-u ≠ 0) (t : Fibres d.M u x y Y Z) :
    d.H x y - (∑ r ∈ Y, d.H x r) + (∑ r ∈ Y, ∑ s ∈ Z, d.H (-s) r)
      - (∑ s ∈ Z, d.H (-s) (-x)) =
    (u-conj u) * (d.C x + (d.C y : ℂ)/N u + (d.C (x+y) : ℂ)/N (1-u) +
      (d.C (d.M x+y) : ℂ)/(N u*N (1-u))) - 4 * errorTerm d x y := by
  let b := (u-conj u)/(N u*N (1-u))
  have h₁ (r : E) (hr : r ∈ Y) :
      -d.H x r = d.four (-r) (-x) + (b*d.C (x+y) - errorTerm d (-r) (-x)) := by
    rw [← d.swap, compare d, map_neg, (t.memY _).mp hr,
      show -y + -x = -(x+y) by abel, d.even]
  have h₂ (r : E) (hr : r ∈ Y) (s : E) (hs : s ∈ Z) :
      d.H (-s) r = d.four (s-r) (-s) + (b*d.C x - errorTerm d (s-r) (-s)) := by
    have e : d.M (s-r) + -s = x := by
      rw [map_sub, (t.memY _).mp hr, sub_eq_iff_eq_add.mp ((t.memZ _).mp hs)]
      abel
    rw [← d.cycle, neg_neg, compare d, e]
  have h₃ (s : E) (hs : s ∈ Z) :
      -d.H (-s) (-x) = d.four s (-x-s) + (b*d.C y - errorTerm d s (-x-s)) := by
    have e : d.M s + (-x-s) = y := by
      rw [sub_eq_iff_eq_add.mp ((t.memZ _).mp hs)]
      abel
    have e' : d.H s (-x-s) = -d.H (-s) (-x) := by
      rw [← d.swap (-s) (-x), neg_neg, neg_neg, ← d.cycle x s, ← d.cycle (-x-s) x,
        show -(-x-s)-x = s by abel]
    rw [← e', compare d, e]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    Finset.sum_congr rfl h₁, Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (h₂ r hr)),
    Finset.sum_congr rfl h₃, compare d x y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    t.cardY, t.cardZ, error_ys d x y Y Z t, error_zs d x y Y Z t,
    error_both d x y Y Z t]
  have zero := cancel (d := d) hu hv t
  unfold b
  have hm := N_ne hu
  have hn := N_ne hv
  linear_combination (norm := (field_simp; ring)) zero

/-- Levin's normalization of the regularized value ℒ₁,₁(a,-b,0). -/
def L11 (a b : E) := ((d.v : ℂ)^2/(4*π^2*Complex.I)) * d.H a b

theorem four_line_L11 (hu : u ≠ 0) (hv : 1-u ≠ 0) (hy : 0 < d.v)
    (t : Fibres d.M u x y Y Z) :
    L11 d x y - (∑ r ∈ Y, L11 d x r) + (∑ r ∈ Y, ∑ s ∈ Z, L11 d (-s) r)
      - (∑ s ∈ Z, L11 d (-s) (-x)) =
    ((d.v : ℂ)^2/(4*π^2*Complex.I)) * ((u-conj u) *
      (d.C x + (d.C y : ℂ)/N u + (d.C (x+y) : ℂ)/N (1-u) +
      (d.C (d.M x+y) : ℂ)/(N u*N (1-u)))) - origin x y d.D := by
  simp only [L11, ← Finset.mul_sum, ← mul_sub, ← mul_add]
  rw [four_line_H d x y Y Z hu hv t, mul_sub]
  congr 1
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have h : (d.v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  unfold errorTerm
  push_cast
  field_simp

end M4.Levin
