import M4.CM
import M4.Integral
import M4.Theta

/-!
# The two distribution factors

The even lattice is m+n ≡ 0 mod 2. Adding the translate by 1/2
contributes the character (-1)^m. The joint projection therefore selects
exactly 2Λ. The two-variable graph has four copies and the single series
has two. Both kernels are homogeneous of degree -6.
-/

noncomputable section
open scoped ComplexConjugate
namespace M4.Transfer
open Graph Kernel

abbrev Lattice := ℤ × ℤ
abbrev Pair := Lattice × Lattice

def dbl (a : Lattice) : Lattice := (2*a.1,2*a.2)
def twice (r : Pair) : Pair := (dbl r.1, dbl r.2)
def mom (a : Lattice) : ℂ := (a.1 : ℂ)*rho + a.2

/-- The completed graph and its antisymmetric part at a common character. -/
def completedK (p q : ℂ) :=
  raw p q + (6*dx 4 2 p q - dy 4 2 p q - 3*dz 4 2 p q)/4
def wk (p q : ℂ) := (completedK p q - completedK (-p-q) q)/2

theorem completed_scale (p q : ℂ) :
    completedK (2*p) (2*q) = completedK p q / 64 := by
  have e : -(2*p)-2*q = 2*(-p-q) := by ring
  simp only [completedK, raw, dx, dy, dz, e, diag, map_mul, map_ofNat, mul_pow,
    mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
  split_ifs <;> simp only [div_eq_mul_inv, mul_inv] <;> ring

theorem wk_scale (p q : ℂ) : wk (2*p) (2*q) = wk p q / 64 := by
  rw [wk, show -(2*p)-2*q = 2*(-p-q) by ring, completed_scale, completed_scale, wk]
  ring

/-- Character of x/D in sixths coordinates, with D=1 or 2. -/
def phase (D : ℂ) (x : Pt) (a : Lattice) :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((x.1.val : ℂ)*a.2 - (x.2.val : ℂ)*a.1) / (6*D))

def term (D : ℂ) (x y : Pt) (r : Pair) :=
  phase D x r.1 * phase D y r.2 * wk (mom r.1) (mom r.2)

theorem term_scale (x y : Pt) (r : Pair) : term 2 x y (twice r) = term 1 x y r / 64 := by
  have hm (a : Lattice) : mom (dbl a) = 2*mom a := by
    simp [mom, dbl]
    ring
  have he (a : Lattice) (z : Pt) : phase 2 z (dbl a) = phase 1 z a := by
    simp [phase, dbl]
    congr 1
    ring
  simp only [term, twice, hm, he, wk_scale]
  ring

def sign (shift : Bool) (p : Lattice) : ℂ :=
  if (p.1+p.2)%2 = 0 then (if shift && p.1%2 != 0 then -1 else 1) else 0

def branch (x y : Pt) (i j : Bool) (r : Pair) :=
  sign i r.1 * sign j r.2 * term 2 x y r

def point (x : Pt) (i : Bool) : CM.A :=
  if i then CM.half x + (0,6) else CM.half x

def member (x : Pt) : Prop := x.1 = 0 ∨ x.1 = 3

/-- Fourier expansions of the same graph on the original and even lattices. -/
structure Expansion (x y : Pt) (a : ℂ) (d : CM.Values) : Prop where
  full : HasSum (term 1 x y) a
  even : ∀ i j, HasSum (branch x y i j) (CM.W d (point x i) (point y j))

private theorem dbl_inj : Function.Injective dbl := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [dbl] at h
  exact Prod.ext h.1 h.2

private theorem project (p : Lattice) :
    sign false p + sign true p ≠ 0 → ∃ a, dbl a = p := by
  intro h
  have e : p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
    by_contra hn
    apply h
    simp [sign]
    split_ifs <;> first | ring1 | omega
  exact ⟨(p.1/2,p.2/2), Prod.ext (by simp only [dbl]; omega) (by simp only [dbl]; omega)⟩

theorem graph_transfer {x y : Pt} {a : ℂ} {d : CM.Values}
    (h : Expansion x y a d) : a = 16 * CM.liftW d x y := by
  let f := fun r : Pair => (sign false r.1 + sign true r.1) *
    (sign false r.2 + sign true r.2) * term 2 x y r
  have hf : HasSum f (CM.liftW d x y) := by
    convert! (((h.even false false).add (h.even true false)).add
      (h.even false true)).add (h.even true true) using 1
    funext r
    simp only [f, branch]
    ring
  have ht : Function.Injective twice := fun _ _ e =>
    Prod.ext (dbl_inj (congrArg Prod.fst e)) (dbl_inj (congrArg Prod.snd e))
  have hs : Function.support f ⊆ Set.range twice := by
    intro r hr
    have hn : f r ≠ 0 := hr
    obtain ⟨i,hi⟩ := project r.1 (by intro e; simp [f,e] at hn)
    obtain ⟨j,hj⟩ := project r.2 (by intro e; simp [f,e] at hn)
    exact ⟨(i,j), Prod.ext hi hj⟩
  have he (r : Pair) : f (twice r) = term 1 x y r / 16 := by
    have sg (i : Bool) (p : Lattice) : sign i (dbl p) = 1 := by
      simp [sign, dbl, ← mul_add]
    unfold f
    rw [term_scale]
    simp only [twice, sg]
    ring
  have eq := hf.tsum_eq
  rw [← ht.tsum_eq hs, funext he, tsum_div_const, h.full.tsum_eq] at eq
  rw [← eq]
  ring

/-- Real parts of the z₀,z₃ and z₁,z₄ sums, respectively.
For z₁ we use cos(πm/3) = -cos(2π(m+3)/6) when m is odd. -/
def twist (third : Bool) (m : ℕ) : ℝ :=
  if third then (if m%2 = 0 then chi (m/2) else -chi ((m+3)/2)) else 1

def singleTerm (third shift : Bool) (p : Index) : ℝ :=
  if (p.1+p.2)%2 = 0 then
    (if shift && p.1%2 != 0 then -1 else 1) * twist third p.1 * G 1 p
  else 0

def horizontal (third shift : Bool) : CM.A :=
  (0, (if third then 2 else 0) + (if shift then 6 else 0))

def SingleExpansion (d : CM.Values) : Prop :=
  ∀ i j, HasSum (singleTerm i j) (d.c 4 2 (horizontal i j)).re

def sn (third : Bool) (p : Index) := (if third then chi p.1 else 1) * G 1 p

theorem single_transfer {d : CM.Values} (h : SingleExpansion d) (i : Bool) :
    (d.c 4 2 (horizontal i false)).re + (d.c 4 2 (horizontal i true)).re =
      (∑' p, sn i p) / 32 := by
  let j : Index → Index := fun p => (2*p.1,2*p.2)
  let f := fun p => singleTerm i false p + singleTerm i true p
  have hj : Function.Injective j := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simpa [j] using he
  have hs : Function.support f ⊆ Set.range j := by
    intro p hp
    have hn : f p ≠ 0 := hp
    have ee : p.1 % 2 = 0 ∧ p.2 % 2 = 0 := by
      by_contra hn'
      apply hn
      simp [f, singleTerm]
      split_ifs <;> first | ring1 | omega
    exact ⟨(p.1/2,p.2/2), Prod.ext (by dsimp [j]; omega) (by dsimp [j]; omega)⟩
  have he (p : Index) : f (j p) = sn i p / 32 := by
    have hg : G 1 (j p) = G 1 p / 64 := by
      simp [j, G, signs, mult]
      rw [show (2 * (p.2 : ℝ))^2 + 15⁻¹*(2*(p.1 : ℝ))^2 =
        4*((p.2 : ℝ)^2 + 15⁻¹*(p.1 : ℝ)^2) by ring, mul_pow (4 : ℝ) _ 4]
      simp only [div_eq_mul_inv, mul_inv]
      split_ifs <;> ring
    simp only [f, singleTerm, hg, sn]
    cases i <;> simp [j, twist, ← mul_add] <;> ring
  have eq : (∑' p, f p) = _ := ((h i false).add (h i true)).tsum_eq
  rw [← eq, ← hj.tsum_eq hs, funext he, tsum_div_const]

theorem single_pair {d : CM.Values} (h : SingleExpansion d) :
    (CM.S₀ d).re = A / 32 ∧ (CM.S₁ d).re = B / 32 := by
  constructor
  · simpa [CM.S₀, horizontal, sn, A] using single_transfer h false
  · simpa [CM.S₁, horizontal, sn, B] using single_transfer h true



variable {F : Type} [AddCommGroup F] [Module ℂ F]

def GraphExpansion (g : Graph.Data F) (d : CM.Values) : Prop :=
  ∀ x y, member x → member y →
    Expansion x y (g.atCM (Graph.asym (Graph.completed g) x y)) d

private theorem neg_mem {x : Pt} (h : member x) : member (-x) := by
  revert x
  unfold member
  decide

private theorem J_mem {x : Pt} (h : member x) : member (J x) := by
  revert x
  unfold member
  decide

private theorem on_table (r : ℤ × Pt × Pt) (hr : r ∈ table) :
    member r.2.1 ∧ member r.2.2 := by
  have e : ∀ s ∈ table, (s.2.1.1 = 0 ∨ s.2.1.1 = 3) ∧
      (s.2.2.1 = 0 ∨ s.2.2.1 = 3) := by decide
  exact e r hr

theorem primitive_at_CM {g : Graph.Data F} {d : CM.Values} (h : GraphExpansion g d) :
    g.atCM (Graph.primitive g) = 16 * CM.P d := by
  rw [Graph.primitive, avg_map, CM.P]
  unfold avg
  rw [← smul_eq_mul, List.smul_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  obtain ⟨hx, hy⟩ := on_table r hr
  simp only [orbit, smul_eq_mul]
  rw [graph_transfer (h _ _ hx hy), graph_transfer (h _ _ (neg_mem hx) (neg_mem hy)),
      graph_transfer (h _ _ (J_mem hx) (J_mem hy)),
      graph_transfer (h _ _ (neg_mem (J_mem hx)) (neg_mem (J_mem hy)))]
  ring

end M4.Transfer
