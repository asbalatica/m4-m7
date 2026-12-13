import M7.Periods
import M7.Matrix

/-! The finite signed sums in Sections 2 and 3. The Sage matrix product
supplies the rational arrays. Their interpretation as period identities is
an explicit hypothesis. All coefficient comparisons below use the kernel. -/
noncomputable section
open Real Set MeasureTheory
namespace M7
open Certificate

def weights : Fin 4 → ℚ := ![1, -3, 3, -1]

def target (_a : Fin 2) (b c : Fin 4) : ℚ := 3/4 * weights b * weights c

theorem triple_check :
    (∀ a b c, triples1 a b c = target a b c) ∧
    (∀ a b c, triples2 a b c = target a b c) := by
  decide +kernel

def tripleSum (t : Triple ℝ) (coeff : Triple ℚ) : ℝ :=
  ∑ a, ∑ b, ∑ c, (coeff a b c : ℝ) * t a b c

def pairSum (p : Pair ℝ) (d : Pair ℚ) : ℝ :=
  (d 0 0 : ℝ) * p 0 0 + (d 0 1 : ℝ) * p 0 1 +
  (d 1 0 : ℝ) * p 1 0 + (d 1 1 : ℝ) * p 1 1

def difference (p : Pair ℝ) : ℝ :=
  (3*p 0 0 + p 0 1) - (3*p 1 0 + p 1 1)

def scalar (v : Fin 3 → ℚ) : ℝ :=
  (v 0 : ℝ)*(zeta 3/π^3) + (v 1 : ℝ)*(zeta 5/π^5) + (v 2 : ℝ)*(zeta 7/π^7)

theorem double_check (p : Pair ℝ) :
    pairSum p doubles1 = -(3/4) * difference p ∧
    pairSum p doubles2 = -(3/8) * difference p := by
  constructor <;> norm_num [pairSum, doubles1, doubles2, difference] <;> ring

theorem cusp_check :
    scalar cusp1 - scalar lower1 = (zeta 3/π^3)/3024 + (zeta 7/π^7)/512 ∧
    scalar cusp2 - scalar lower2 = -3*(zeta 5/π^5)/8192 := by
  have a : cusp1 2 = 1/512 := by decide +kernel
  have b : cusp2 2 = 0 := by decide +kernel
  have c : lower1 2 = 0 := by decide +kernel
  have d : lower2 2 = 0 := by decide +kernel
  simp only [scalar, a, b, c, d]
  constructor <;> norm_num [cusp1, lower1, cusp2, lower2] <;> ring

/-- The even horizontal Eisenstein series at residue a modulo 6. -/
def horizontal (k a : ℕ) (c t : ℝ) : ℝ :=
  c - ∑' m : ℕ, ∑' l : ℕ, 2*Real.cos (2*π*((m:ℝ)+1)*a/6) *
    ((l:ℝ)+1)^(k-1) * Real.exp (-2*π*t*((m:ℝ)+1)*((l:ℝ)+1))

def E₂ (a : Fin 2) := horizontal 2 (2*a.val+1) (1/12)
def E₄ (b : Fin 4) := horizontal 4 b.val (-1/120)
def E₆ (a : Fin 2) := horizontal 6 (2*a.val+1) (1/252)

/-- The leading term of the inner two-letter tail is c*t^(r+s)/(r+s). -/
def twoTail (f g : ℝ → ℝ) (cf cg : ℝ) (r s : ℕ) (v : ℝ) : ℝ :=
  let c := cf*cg/s
  (∫ t in Ioi v, t^(r-1)*(f t * tail g cg s t + c*t^s)) + c*v^(r+s)/(r+s)

/-- The first index selects a=1,3. The next two select b,c=0,1,2,3. -/
def triple (n : ℕ) (a : Fin 2) (b c : Fin 4) : ℝ :=
  let p : ℝ := (1/12)*(-1/120)*(-1/120)/n/((n:ℝ)+n)
  fp (fun δ => (∫ t in Ioi δ, E₂ a t *
      twoTail (E₄ b) (E₄ c) (-1/120) (-1/120) n n t - p*t^(n+n)) -
    p*δ^(n+n+1)/(n+n+1 : ℝ))

/-- The rows correspond to (1,2n) and (n+1,n), the columns to a=1,3. -/
def pair (n : ℕ) (b a : Fin 2) : ℝ :=
  let r := 1+b.val*n
  fp (twoTail (E₄ 2) (E₆ a) (-1/120) (1/252) r (2*n+1-r))

section Contraction

variable {N : ℕ}

/-- Entries common to neither target, including products of periods and
unevaluated cotangent constants, have their own coordinates. -/
def extraSum {M : ℕ} (v : Fin M → ℝ) (a : Fin M → ℚ) :=
  ∑ k, (a k : ℝ) * v k

/-- The equation for each pair of shifts, after taking imaginary parts.
The extra coordinates have the order recorded by the Sage export. -/
def MomentRows.Faces {M : ℕ} (r : MomentRows N M) (n : ℕ) (sign : ℝ) : Prop :=
  ∃ value : Fin M → ℝ, ∀ i,
    sign*(tripleSum (triple n) (r.tr i) + pairSum (pair n) (r.db i)) +
      scalar (r.lo i) + extraSum value (r.rest i) = scalar (r.cs i)

private theorem weighted (q u : Fin N → ℚ) (x : ℝ) :
    ∑ i, (q i : ℝ)*((u i : ℝ)*x) = ((∑ i, q i * u i : ℚ) : ℝ) * x := by
  push_cast
  rw [Finset.sum_mul]
  simp only [mul_assoc]

private theorem weightScalar (q : Fin N → ℚ) (l : Fin N → Fin 3 → ℚ)
    (v : Fin 3 → ℚ) (h : ∀ j, ∑ i, q i * l i j = v j) :
    ∑ i, (q i : ℝ) * scalar (l i) = scalar v := by
  simp only [scalar, mul_add, Finset.sum_add_distrib]
  rw [weighted q (fun i => l i 0), weighted q (fun i => l i 1),
      weighted q (fun i => l i 2), h, h, h]

theorem MomentRows.contract {n M : ℕ} {s : ℝ} {q : Fin N → ℚ}
    {t : Triple ℚ} {d : Pair ℚ} {c z : Fin 3 → ℚ}
    (r : MomentRows N M) (faces : r.Faces n s) (checks : r.Checked q t d c z) :
    s*(tripleSum (triple n) t + pairSum (pair n) d) + scalar c = scalar z := by
  obtain ⟨value, hf⟩ := faces
  obtain ⟨ht, hd, hl, hc, hr⟩ := checks
  have tr : ∑ i, (q i : ℝ)*tripleSum (triple n) (r.tr i) =
      tripleSum (triple n) t := by
    simp only [tripleSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [weighted q (fun i => r.tr i a b k), ht]
  have db : ∑ i, (q i : ℝ)*pairSum (pair n) (r.db i) = pairSum (pair n) d := by
    simp only [pairSum, mul_add, Finset.sum_add_distrib]
    rw [weighted q (fun i => r.db i 0 0), weighted q (fun i => r.db i 0 1),
        weighted q (fun i => r.db i 1 0), weighted q (fun i => r.db i 1 1),
        hd, hd, hd, hd]
  have noRest : ∑ i, (q i : ℝ)*extraSum value (r.rest i) = 0 := by
    simp only [extraSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [weighted q (fun i => r.rest i j), hr]
    simp
  have eq : ∑ i, (s*((q i:ℝ)*tripleSum (triple n) (r.tr i)) +
      s*((q i:ℝ)*pairSum (pair n) (r.db i)) + (q i:ℝ)*scalar (r.lo i) +
      (q i:ℝ)*extraSum value (r.rest i)) = ∑ i, (q i:ℝ)*scalar (r.cs i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hf i]
    ring
  simp only [Finset.sum_add_distrib] at eq
  rw [← Finset.mul_sum, ← Finset.mul_sum, tr, db, noRest,
      weightScalar q r.lo c hl, weightScalar q r.cs z hc,
      add_zero, ← mul_add] at eq
  exact eq

end Contraction

/-- The minus sign for index 111 is Im(i^3), the plus sign is Im(i^5). -/
structure FaceIdentities : Prop where
  expandT : ∀ n ∈ ({1, 2} : Set ℕ), tripleSum (triple n) target = T n
  expandD : ∀ n ∈ ({1, 2} : Set ℕ), difference (pair n) = delta n
  first : rows111.Faces 1 (-1)
  second : rows122.Faces 2 1

theorem dual (h : FaceIdentities) (e : MatrixChecks) :
    T 1 = 3/4 * delta 1 - (zeta 3/π^3)/3024 - (zeta 7/π^7)/512 ∧
    T 2 = 3/8 * delta 2 - 3*(zeta 5/π^5)/8192 := by
  have t₁ : triples1 = target := funext fun a => funext fun b => funext (triple_check.1 a b)
  have t₂ : triples2 = target := funext fun a => funext fun b => funext (triple_check.2 a b)
  have a := rows111.contract h.first e.1
  have b := rows122.contract h.second e.2
  rw [t₁, h.expandT 1 (by simp), (double_check _).1, h.expandD 1 (by simp)] at a
  rw [t₂, h.expandT 2 (by simp), (double_check _).2, h.expandD 2 (by simp)] at b
  constructor
  · linarith only [a, cusp_check.1]
  · linarith only [b, cusp_check.2]

end M7
