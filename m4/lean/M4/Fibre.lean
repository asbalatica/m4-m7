import M4.LevinKernel

/-!
# Levin's three lattice substitutions

A and B multiply frequencies by μ and 1-μ. The only duality used
outside their images is that a character nontrivial on a kernel
can be detected by translation by a member of that kernel.
-/
noncomputable section
open scoped ComplexConjugate
namespace M4.Levin

variable {E : Type} [AddCommGroup E] {u : ℂ} {M : E →+ E}

structure Frequencies (M : E →+ E) (u : ℂ) where
  L : AddSubgroup ℂ
  A : L →+ L
  B : L →+ L
  mulA : ∀ p, (A p : ℂ) = u * (p : ℂ)
  mulB : ∀ p, (B p : ℂ) = (1-u) * (p : ℂ)
  χ : E → L → ℂ
  left : ∀ a b p, χ (a+b) p = χ a p * χ b p
  right : ∀ a p q, χ a (p+q) = χ a p * χ a q
  neg : ∀ a p, χ (-a) p = χ a (-p)
  star : ∀ a p, conj (χ a p) = χ a (-p)
  adjA : ∀ a p, χ a (A p) = χ (M a) p
  adjB : ∀ a p, χ a (B p) = χ (a-M a) p
  dualA : ∀ p ∉ Set.range A, ∃ a, M a = 0 ∧ χ (-a) p ≠ 1
  dualB : ∀ p ∉ Set.range B, ∃ a, M a - a = 0 ∧ χ (-a) p ≠ 1

structure Fibres (M : E →+ E) (u : ℂ) (x y : E) (Y Z : Finset E) : Prop where
  memY : ∀ t, t ∈ Y ↔ M t = y
  memZ : ∀ t, t ∈ Z ↔ M t - t = x+y
  cardY : (Y.card : ℂ) = N u
  cardZ : (Z.card : ℂ) = N (1-u)

namespace Frequencies
variable (f : Frequencies M u) {x y : E} {Y Z : Finset E}

abbrev Pair := f.L × f.L

theorem injA (h : u ≠ 0) : Function.Injective f.A := by
  intro p q e
  apply Subtype.ext
  apply mul_left_cancel₀ h
  rw [← f.mulA, ← f.mulA, e]

theorem injB (h : 1-u ≠ 0) : Function.Injective f.B := by
  intro p q e
  apply Subtype.ext
  apply mul_left_cancel₀ h
  rw [← f.mulB, ← f.mulB, e]

private theorem orth (T : Finset E) (p : f.L) (a : E) (ha : f.χ (-a) p ≠ 1)
    (ht : ∀ r, r+a ∈ T ↔ r ∈ T) :
    (∑ r ∈ T, f.χ (-r) p) = 0 := by
  have e : (∑ r ∈ T, f.χ (-r) p) * f.χ (-a) p = ∑ r ∈ T, f.χ (-r) p := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun r _ => r+a) (fun r hr => (ht r).mpr hr)
      (fun _ _ _ _ h => add_right_cancel h) ?_ ?_
    · exact fun r hr => ⟨r-a, (ht _).mp (by simpa), sub_add_cancel r a⟩
    · intro r _
      rw [neg_add, f.left]
  exact (mul_eq_zero.mp (by rw [mul_sub, e, mul_one, sub_self] :
    (∑ r ∈ T, f.χ (-r) p) * (f.χ (-a) p - 1) = 0)).resolve_right (sub_ne_zero.mpr ha)

theorem offY (t : Fibres M u x y Y Z) (p : f.L) (hp : p ∉ Set.range f.A) :
    (∑ r ∈ Y, f.χ (-r) p) = 0 := by
  obtain ⟨a,h,e⟩ := f.dualA _ hp
  exact f.orth Y p a e (by simp [t.memY,h])

theorem offZ (t : Fibres M u x y Y Z) (p : f.L) (hp : p ∉ Set.range f.B) :
    (∑ r ∈ Z, f.χ (-r) p) = 0 := by
  obtain ⟨a,h,e⟩ := f.dualB _ hp
  exact f.orth Z p a e (by simp [t.memZ, sub_eq_zero.mp h])

theorem onY (t : Fibres M u x y Y Z) (p : f.L) :
    (∑ r ∈ Y, f.χ (-r) (f.A p)) = N u * f.χ (-y) p := by
  have e (r : E) (hr : r ∈ Y) : f.χ (-r) (f.A p) = f.χ (-y) p := by
    rw [f.adjA, map_neg, (t.memY r).mp hr]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, t.cardY]

theorem onZ (t : Fibres M u x y Y Z) (p : f.L) :
    (∑ r ∈ Z, f.χ (-r) (f.B p)) = N (1-u) * f.χ (x+y) p := by
  have e (r : E) (hr : r ∈ Z) : f.χ (-r) (f.B p) = f.χ (x+y) p := by
    rw [f.adjB, map_neg, neg_sub_neg, (t.memZ r).mp hr]
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, t.cardZ]

def subY (r : f.Pair) : f.Pair := (f.A r.2, r.1)
def subYZ (r : f.Pair) : f.Pair := (f.A (r.1+r.2), -f.A (r.1+r.2)-f.B r.1)
def subZ (r : f.Pair) : f.Pair := (f.B r.2-(r.1+r.2), r.1+r.2)

theorem injY (hu : u ≠ 0) : Function.Injective f.subY := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  exact Prod.ext (congrArg Prod.snd e) (f.injA hu (congrArg Prod.fst e))

theorem injYZ (hu : u ≠ 0) (hv : 1-u ≠ 0) : Function.Injective f.subYZ := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  simp only [subYZ, Prod.mk.injEq] at e
  have ac := f.injB hv (sub_right_inj.mp (e.1 ▸ e.2 : -f.A (c+d) - f.B a = -f.A (c+d) - f.B c))
  subst c
  exact Prod.ext rfl (add_left_cancel (f.injA hu e.1))

theorem injZ (hv : 1-u ≠ 0) : Function.Injective f.subZ := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  simp only [subZ, Prod.mk.injEq] at e
  have bd := f.injB hv (sub_left_inj.mp (e.2 ▸ e.1 : f.B b - (c+d) = f.B d - (c+d)))
  subst d
  exact Prod.ext (add_right_cancel e.2) rfl

def term (v s : ℝ) (x y : E) (r : f.Pair) :=
  f.χ x r.1 * f.χ (-y) r.2 * wt v s u r.1 r.2 * R r.1 r.2

def yz (v s : ℝ) (Y Z : Finset E) (r : f.Pair) :=
  (∑ a ∈ Y, f.χ (-a) r.1) * (∑ b ∈ Z, f.χ (-b) (-r.1-r.2)) *
    wt v s u r.1 r.2 * R r.1 r.2

def zz (v s : ℝ) (x : E) (Z : Finset E) (r : f.Pair) :=
  f.χ x r.2 * (∑ b ∈ Z, f.χ (-b) (-r.1-r.2)) * wt v s u r.1 r.2 * R r.1 r.2

theorem expandYZ (v s : ℝ) (Y Z : Finset E) (r : f.Pair) :
    f.yz v s Y Z r = ∑ a ∈ Y, ∑ b ∈ Z, f.term v s (b-a) (-b) r := by
  simp only [yz, term, Finset.sum_mul, Finset.mul_sum, neg_neg,
    ← f.neg, sub_eq_add_neg, f.left, f.right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem expandZ (v s : ℝ) (x : E) (Z : Finset E) (r : f.Pair) :
    f.zz v s x Z r = ∑ b ∈ Z, f.term v s b (-x-b) r := by
  simp only [zz, term, Finset.sum_mul, Finset.mul_sum, ← neg_add', ← f.neg, neg_neg,
    f.left, f.right]
  apply Finset.sum_congr rfl
  intro b _
  ring

variable (v s : ℝ)
def yy (x : E) (Y : Finset E) (r : f.Pair) :=
  (∑ a ∈ Y, f.χ (-a) r.1) * f.χ x r.2 * wt v s u r.1 r.2 * R r.1 r.2

theorem expandY (x : E) (Y : Finset E) (r : f.Pair) :
    f.yy v s x Y r = ∑ a ∈ Y, f.term v s (-a) (-x) r := by
  simp only [yy, term, Finset.sum_mul, neg_neg]

variable (t : Fibres M u x y Y Z)
include t
theorem supportY (r : f.Pair) (h : r ∉ Set.range f.subY) : f.yy v s x Y r = 0 := by
  have hp : r.1 ∉ Set.range f.A := by
    rintro ⟨a,e⟩
    exact h ⟨(r.2,a), Prod.ext e rfl⟩
  rw [yy, f.offY t _ hp]
  ring

theorem supportYZ (r : f.Pair) (h : r ∉ Set.range f.subYZ) : f.yz v s Y Z r = 0 := by
  by_cases hp : r.1 ∈ Set.range f.A
  · obtain ⟨a,ea⟩ := hp
    have hb : -r.1-r.2 ∉ Set.range f.B := by
      rintro ⟨b,eb⟩
      apply h
      refine ⟨(b,a-b), ?_⟩
      simp [subYZ, ea, eb]
    rw [yz, f.offZ t _ hb]
    ring
  rw [yz, f.offY t _ hp]
  ring

theorem supportZ (r : f.Pair) (h : r ∉ Set.range f.subZ) : f.zz v s x Z r = 0 := by
  have hb : -r.1-r.2 ∉ Set.range f.B := by
    rintro ⟨b,eb⟩
    apply h
    refine ⟨(r.2+b,-b), ?_⟩
    simp [subZ, eb]
  rw [zz, f.offZ t _ hb]
  ring

omit t in
theorem plus (a b : E) (p : f.L) :
    f.χ (-b) p * f.χ (a+b) p = f.χ a p := by rw [← f.left, show -b + (a+b) = a by abel]

def common (x y : E) (r : f.Pair) :=
  f.χ x r.1 * f.χ (-y) r.2 * wt v s u r.1 r.2

theorem reindexY (hu : u ≠ 0) (r : f.Pair) :
    factor (u^2) s * f.yy v s x Y (f.subY r) =
      f.common v s x y r * (-N u * R r.1 (u*r.2)) := by
  simp only [yy, subY, f.onY t, f.mulA, common]
  have h := rescale v s (u := u) (a := u*r.2) (b := r.1) (p := r.1) (q := r.2)
    (pow_ne_zero 2 hu) (by unfold vol; ring)
  rw [R_swap]
  linear_combination -N u * f.χ x r.1 * f.χ (-y) r.2 * R r.1 (u*r.2) * h

theorem reindexYZ (hu : u ≠ 0) (hv : 1-u ≠ 0) (r : f.Pair) :
    factor ((u*(1-u))^2) s * f.yz v s Y Z (f.subYZ r) =
      f.common v s x y r * (N u*N (1-u) * R ((1-u)*r.1) (u*(r.1+r.2))) := by
  have eq : -f.A (r.1+r.2) - (-f.A (r.1+r.2) - f.B r.1) = f.B r.1 := by abel
  simp only [yz, subYZ, eq, f.onY t, f.onZ t, AddSubgroup.coe_sub, AddSubgroup.coe_neg,
    f.mulA, f.mulB, AddSubgroup.coe_add, common]
  rw [f.right, R_cycle]
  simp only [show -(u*((r.1:ℂ)+r.2))-(-(u*((r.1:ℂ)+r.2))-(1-u)*r.1) = (1-u)*r.1 by ring]
  have h := rescale v s (u := u) (a := u*(r.1+r.2)) (b := -(u*(r.1+r.2))-(1-u)*r.1)
    (p := r.1) (q := r.2) (pow_ne_zero 2 (mul_ne_zero hu hv)) (by unfold vol; ring)
  rw [← h, ← f.plus x y r.1]
  ring

theorem reindexZ (hv : 1-u ≠ 0) (r : f.Pair) :
    factor ((1-u)^2) s * f.zz v s x Z (f.subZ r) =
      f.common v s x y r * (-N (1-u) * R (-(1-u)*r.2) (r.1+r.2)) := by
  have eq : -(f.B r.2-(r.1+r.2))-(r.1+r.2) = f.B (-r.2) := by rw [map_neg]; abel
  simp only [zz, subZ, eq, f.onZ t, AddSubgroup.coe_sub, f.mulB, AddSubgroup.coe_add, common]
  rw [f.right, ← f.neg, R_swap, R_cycle]
  simp only [show -((r.1:ℂ)+r.2)-((1-u)*(r.2:ℂ)-(r.1+r.2)) = -(1-u)*r.2 by ring]
  have h := rescale v s (u := u) (a := (1-u)*r.2-(r.1+r.2)) (b := r.1+r.2)
    (p := r.1) (q := r.2) (pow_ne_zero 2 hv) (by unfold vol; ring)
  rw [← h, ← show f.χ x r.2 * f.χ (-(x+y)) r.2 = f.χ (-y) r.2 by
    rw [← f.left, show x + -(x+y) = -y by abel]]
  ring

end Frequencies
end M4.Levin
