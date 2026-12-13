import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The harmonic theta calculation at ρ = i/√15

Only nonnegative indices are used. The multiplicities count both signs,
with each axis counted just once. In all the Dirichlet series the term at
zero is zero by the field convention for division by zero.
-/
noncomputable section
namespace M4

abbrev Index := ℕ × ℕ

/-- Jacobi's expansion of η(az)³η(bz)³, where 8 divides a+b. -/
def etaPair (a b k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
    if a * (2*i+1)^2 + b * (2*j+1)^2 = 8*k then
      (-1 : ℝ)^(i+j) * (2*i+1 : ℕ) * (2*j+1 : ℕ)
    else 0

def f15 (k : ℕ) : ℝ := etaPair 3 5 k + etaPair 1 15 k

def dirichlet (a : ℕ → ℝ) (k : ℕ) : ℝ := a k / (k : ℝ)^4
def L15 : ℝ := ∑' k, dirichlet f15 k

def old (d : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ := if d ∣ k then a (k/d) else 0

theorem old_hasSum (a : ℕ → ℝ) {s : ℝ} (h : HasSum (dirichlet a) s)
    (d : ℕ) (hd : 0 < d) :
    HasSum (dirichlet (old d a)) (s / (d : ℝ)^4) := by
  have hin : Function.Injective (fun k : ℕ => d*k) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hd e
  refine (hin.hasSum_iff ?_).mp ?_
  · intro k hk
    have hnd : ¬ d ∣ k := fun ⟨l, hl⟩ => hk ⟨l, hl.symm⟩
    simp [dirichlet, old, hnd]
  · convert! h.div_const ((d : ℝ)^4) using 1
    funext k
    simp [dirichlet, old, Nat.mul_div_cancel_left _ hd, mul_pow,
      div_eq_mul_inv, mul_comm, mul_left_comm]

def mult (m : ℕ) : ℝ := if m = 0 then 1 else 2
def signs (p : Index) := mult p.1 * mult p.2

def Q (a b : ℕ) (p : Index) : ℕ := a*p.1^2 + b*p.2^2
def harmonic (a b : ℕ) (p : Index) : ℝ :=
  signs p * (b * (p.2 : ℝ)^2 - a * (p.1 : ℝ)^2) / 2
def theta (a b k : ℕ) : ℝ :=
  ∑' p : {p : Index // Q a b p = k}, harmonic a b p
def moment (a b : ℕ) (p : Index) : ℝ := harmonic a b p / (Q a b p : ℝ)^4

theorem group_by_norm (a b : ℕ) (h : Summable (moment a b)) :
    HasSum (dirichlet (theta a b)) (∑' p, moment a b p) := by
  convert! h.hasSum.tsum_fiberwise (Q a b) using 1
  funext k
  change (∑' p : {p : Index // Q a b p = k}, harmonic a b p) / (k : ℝ)^4 =
    ∑' p : {p : Index // Q a b p = k}, moment a b p
  rw [← tsum_div_const]
  exact tsum_congr fun p => by rw [moment, p.property]

/-- The modularity and Sturm input for weight 3, level 60, character χ₋₁₅.
The finite premise is checked separately by the Sage certificate. -/
def coeffMatch (k : ℕ) : Prop :=
  theta 15 1 k + theta 3 5 k = f15 k - old 2 f15 k + 8 * old 4 f15 k

def Sturm60 : Prop := (∀ k ≤ 36, coeffMatch k) → ∀ k, coeffMatch k

structure Convergence : Prop where
  eta : Summable (dirichlet f15)
  first : Summable (moment 15 1)
  second : Summable (moment 3 5)

theorem theta_L (h : Convergence) (he : ∀ k, coeffMatch k) :
    (∑' p, moment 15 1 p) + (∑' p, moment 3 5 p) = 31 / 32 * L15 := by
  have h0 : HasSum (dirichlet f15) L15 := h.eta.hasSum
  have h2 := old_hasSum _ h0 2 (by decide)
  have h4 := old_hasSum _ h0 4 (by decide)
  have hl := (group_by_norm 15 1 h.first).add (group_by_norm 3 5 h.second)
  have hr := (h0.sub h2).add (h4.mul_left 8)
  have e : (fun n => dirichlet (theta 15 1) n + dirichlet (theta 3 5) n) =
      (fun n => dirichlet f15 n - dirichlet (old 2 f15) n + 8 * dirichlet (old 4 f15) n) := by
    funext k
    simp only [dirichlet, ← add_div, show theta 15 1 k + theta 3 5 k = _ from he k]
    ring
  rw [e] at hl
  rw [hl.unique hr]
  norm_num
  ring

/-- Real part of the scalar MGF kernel 1/(p⁴ p̄²) at τ = it/√15. -/
def G (t : ℕ) (p : Index) : ℝ :=
  let u := (t : ℝ)^2 / 15 * (p.1 : ℝ)^2
  signs p * ((p.2 : ℝ)^2 - u) / ((p.2 : ℝ)^2 + u)^4

theorem first_kernel (p : Index) :
    G 1 p = -6750 * moment 15 1 p.swap := by
  rcases p with ⟨m,n⟩
  simp [G, moment, harmonic, signs, Q]
  rw [show (n : ℝ)^2 + 15⁻¹ * (m : ℝ)^2 = (15 * (n : ℝ)^2 + (m : ℝ)^2) / 15 by ring,
    div_pow, div_div_eq_mul_div]
  ring

theorem second_kernel (p : Index) :
    G 3 p = 250 * moment 3 5 p := by
  simp [G, moment, harmonic, Q]
  rw [show (p.2 : ℝ)^2 + 3^2 / 15 * (p.1 : ℝ)^2 =
      (3 * (p.1 : ℝ)^2 + 5 * (p.2 : ℝ)^2) / 5 by ring,
    div_pow, div_div_eq_mul_div]
  ring

/-- The real part of the order-three character at z₂. -/
def chi (m : ℕ) : ℝ := if 3 ∣ m then 1 else -1/2

def A : ℝ := ∑' p, G 1 p
def B : ℝ := ∑' p : Index, chi p.1 * G 1 p
def C : ℝ := ∑' p, G 3 p

theorem sum_A (h : Convergence) : HasSum (G 1) (-6750 * ∑' p, moment 15 1 p) := by
  have e := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h.first.hasSum
  rw [funext first_kernel]
  exact e.mul_left (-6750)

theorem sum_C (h : Convergence) : HasSum (G 3) (250 * ∑' p, moment 3 5 p) := by
  rw [funext second_kernel]
  exact h.second.hasSum.mul_left _

theorem select_three (h : Convergence) :
    HasSum (fun p : Index => if 3 ∣ p.1 then G 1 p else 0) C := by
  let j : Index → Index := fun p => (3*p.1, p.2)
  have hj : Function.Injective j := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp only [j, Prod.mk.injEq] at e
    exact Prod.ext (by dsimp; omega) e.2
  refine (hj.hasSum_iff ?_).mp ?_
  · intro p hp
    have hn : ¬ 3 ∣ p.1 := by
      rintro ⟨x,hx⟩
      exact hp ⟨(x,p.2), Prod.ext hx.symm rfl⟩
    simp [hn]
  · have e : (fun p : Index => if 3 ∣ p.1 then G 1 p else 0) ∘ j = G 3 := by
      funext p
      simp [j, G, signs, mult]
      ring_nf
    rw [e]
    exact (sum_C h).summable.hasSum

theorem sum_B (h : Convergence) :
    HasSum (fun p : Index => chi p.1 * G 1 p) ((3*C - A)/2) := by
  have ha : HasSum (G 1) A := (sum_A h).summable.hasSum
  convert! (((select_three h).mul_left 3).sub ha).div_const 2 using 1
  funext p
  simp only [chi]
  split <;> ring

theorem character_three (h : Convergence) : 3 * C = A + 2 * B := by
  unfold B
  rw [(sum_B h).tsum_eq]
  ring

theorem L_lattice (h : Convergence) (he : ∀ k, coeffMatch k) :
    L15 = 32 / 104625 * (4 * A + 9 * B) := by
  have ha : A = _ := (sum_A h).tsum_eq
  have hc : C = _ := (sum_C h).tsum_eq
  linarith only [theta_L h he, ha, hc, character_three h]

end M4
