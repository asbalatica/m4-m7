import M4.Graphs
import M4.Levin

/-!
# CM arithmetic on the even lattice

A point (i,j) represents 3i(1+ρ)/24 + j/12. Thus i is the first
coordinate in the Sage data divided by three. All preimages are
enumerated before averaging. An admissibility check uses the full degrees.
-/
noncomputable section
open Real
open scoped ComplexConjugate
namespace M4.CM

abbrev A := Fin 4 × Fin 12

def beta : ℂ := (1 + Complex.I * √15)/2

theorem beta_sq : beta^2 = beta - 4 := by
  have h : ((√15 : ℝ) : ℂ)^2 = 15 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold beta
  linear_combination ((√15 : ℝ) : ℂ)^2 / 4 * Complex.I_sq - h/4

def mulBeta (x : A) : A :=
  (⟨(5*x.2.val)%4, Nat.mod_lt _ (by decide)⟩, 5*x.2)

def bar (x : A) : A :=
  (-x.1, ⟨(3*x.1.val + x.2.val)%12, Nat.mod_lt _ (by decide)⟩)

inductive Kind where
  | negOne | negBeta | barBeta
  deriving DecidableEq

def mu : Kind → ℂ
  | .negOne => -1
  | .negBeta => -beta
  | .barBeta => 1-beta

def M (k : Kind) (x : A) : A :=
  match k with
  | .negOne => -x
  | .negBeta => mulBeta x - x
  | .barBeta => mulBeta x

def degM : Kind → ℕ
  | .negOne => 1
  | _ => 4

def degN : Kind → ℕ
  | .negBeta => 6
  | _ => 4

theorem regular (k : Kind) : mu k ≠ 0 ∧ 1 - mu k ≠ 0 := by
  have h₀ : beta ≠ 0 := by intro h; have e := beta_sq; rw [h] at e; norm_num at e
  have h₁ : 1-beta ≠ 0 := by
    intro h
    have e := beta_sq
    rw [← sub_eq_zero.mp h] at e
    norm_num at e
  have h₂ : 1+beta ≠ 0 := by
    intro h
    have e := beta_sq
    rw [eq_neg_of_add_eq_zero_right h] at e
    norm_num at e
  cases k <;> norm_num [mu, h₀, h₁, h₂]

def fibre (f : A → A) (y : A) := Finset.univ.filter fun x => f x = y
def Y (k : Kind) (y : A) := fibre (M k) y
def Z (k : Kind) (x y : A) := fibre (fun t => M k t - t) (y-x)
def Admissible (k : Kind) (x y : A) : Prop :=
  (Y k y).card = degM k ∧ (Z k x y).card = degN k

structure Values where
  g : A → A → ℂ
  c : ℕ → ℕ → A → ℂ
  /-- π/(2 Im ρ) times log of the degree. -/
  ell : ℕ → ℂ

variable (d : Values)

def hat (x y : A) :=
  d.g x y + (6*d.c 4 2 x - d.c 4 2 y - 3*d.c 4 2 (x-y))/4

def W (x y : A) := (hat d x y - hat d x (x-y))/2

def prodA (x y : A) := d.c 3 1 x * d.c 1 1 y
def prodB (x y : A) := d.c 2 1 x * d.c 2 1 y

def reflect (x y : A) :=
  (d.c 3 1 (x-y) - d.c 3 1 x) * d.c 1 1 y +
  (d.c 3 1 y - d.c 3 1 x) * d.c 1 1 (x-y) + prodB d (x-y) y

/-- Regularized changes of variables at a common character on E⁺. -/
structure ReflectionTrace (x y : A) where
  sum : Kernel.Symbol →ₗ[ℂ] ℂ
  g₁ : sum Kernel.raw = d.g x y
  g₂ : sum (fun p q => Kernel.raw (-p-q) q) = d.g x (x-y)
  X : sum (Kernel.dx 4 2) = d.c 4 2 x
  Y : sum (Kernel.dy 4 2) = d.c 4 2 y
  Z : sum (Kernel.dz 4 2) = d.c 4 2 (x-y)
  a : sum Kernel.reflectA =
    (d.c 3 1 (x-y) - d.c 3 1 x) * d.c 1 1 y +
    (d.c 3 1 y - d.c 3 1 x) * d.c 1 1 (x-y)
  b : sum Kernel.reflectB = prodB d (x-y) y

theorem reflection (x y : A) (h : ReflectionTrace d x y) :
    hat d x y + hat d x (x-y) = reflect d x y := by
  have e := congrArg h.sum Kernel.reflection
  simp only [map_add, map_sub, map_smul, smul_eq_mul, h.g₁, h.g₂, h.X, h.Y, h.Z, h.a, h.b] at e
  simp only [hat, reflect, sub_sub_cancel]
  linear_combination e

theorem raw_in_terms_of_W (x y : A) (h : ReflectionTrace d x y) :
    d.g x y = W d x y + reflect d x y / 2 -
      (6*d.c 4 2 x - d.c 4 2 y - 3*d.c 4 2 (x-y))/4 := by
  rw [← reflection d x y h, W, hat]
  ring

/-- Symmetries used by parity reduction and by the real projection. -/
structure Symmetry : Prop where
  parity : ∀ x y, d.g (-x) (-y) = d.g x y
  star : ∀ x y, d.g (bar x) (bar y) = conj (d.g x y)
  scalarParity : ∀ i j x, d.c i j (-x) = (-1 : ℂ)^(i+j) * d.c i j x
  scalarStar : ∀ i j x, d.c i j (bar x) = conj (d.c i j x)
  logReal : ∀ n, conj (d.ell n) = d.ell n
  logFour : d.ell 4 = 2*d.ell 2
  logSix : d.ell 6 = d.ell 2 + d.ell 3
  origin : d.c 1 1 0 = 0

inductive Iso where
  | two | b | bc | plus | plusc

def scale : Iso → ℂ
  | .two => 2
  | .b => beta
  | .bc => 1-beta
  | .plus => 1+beta
  | .plusc => 2-beta

def act (l : Iso) (x : A) : A :=
  match l with
  | .two => x+x
  | .b => mulBeta x
  | .bc => x - mulBeta x
  | .plus => x + mulBeta x
  | .plusc => x + x - mulBeta x

def weights (i j : ℕ) : Prop :=
  (i,j) = (3,1) ∨ (i,j) = (1,1) ∨ (i,j) = (2,1) ∨ (i,j) = (4,2)

/-- Scalar traces including the finite logarithm when the image is zero.
The value c₁₁(0) is a zero placeholder after subtracting the common pole. -/
def Distribution : Prop :=
  ∀ i j, weights i j → ∀ (l : Iso) (x : A),
    let ker := fibre (act l) 0
    let t := act l x
    (∑ u ∈ ker, d.c i j (x+u)) =
      if (i,j) = (1,1) ∧ t = 0 then -d.ell ker.card
      else (ker.card : ℂ) / ((conj (scale l))^i * (scale l)^j) * d.c i j t

/-- Full translations of the two half-points into E⁺. -/
def half (x : Graph.Pt) : A :=
  (⟨(2*x.1.val/3)%4, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.2.val+12-x.1.val)%12, Nat.mod_lt _ (by decide)⟩)

def liftW (x y : Graph.Pt) : ℂ :=
  let a := half x
  let b := half y
  let e : A := (0,6)
  W d a b + W d (a+e) b + W d a (b+e) + W d (a+e) (b+e)

def P : ℂ := Graph.avg (liftW d)
def S₀ : ℂ := d.c 4 2 (0,0) + d.c 4 2 (0,6)
def S₁ : ℂ := d.c 4 2 (0,2) + d.c 4 2 (0,8)

end M4.CM
