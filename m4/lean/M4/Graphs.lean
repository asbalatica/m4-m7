import M4.Differentiation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-!
# The primitive on the sixth torsion

The abstract space F is the space of moderate-growth forms of weight
(4,2) on Γ(6). D is the Maass raising operator. Injectivity is the
negative-weight vanishing principle applied to the conjugate of y⁴ f.
The formulation uses only the linear operations on this space.
-/
noncomputable section
open Real
namespace M4.Graph
open Kernel

abbrev Pt := Fin 6 × Fin 6
def z (i : Fin 6) : Pt := (0,i)
def w (i : Fin 6) : Pt := (3,i)
def J (x : Pt) : Pt := (4*x.1+3*x.2, 3*x.1+4*x.2)

def table : List (ℤ × Pt × Pt) :=
  [(4,z 0,z 1), (-40,z 1,w 4), (9,z 0,z 2), (-24,z 1,w 5),
   (8,z 0,z 3), (9,z 2,z 0), (-2,z 0,w 1), (4,z 2,z 1),
   (44,z 1,z 0), (9,z 2,z 2), (-24,z 1,z 1), (24,z 2,z 3),
   (-12,z 1,z 2), (2,z 2,w 1), (-24,z 1,w 0), (8,z 3,z 0),
   (8,z 1,w 2), (-8,z 3,w 0), (48,z 1,w 3), (-24,z 3,w 1)]

variable {F : Type} [AddCommGroup F] [Module ℂ F]

def orbit (f : Pt → Pt → F) (x y : Pt) : F :=
  (4⁻¹ : ℂ) • (f x y + f (-x) (-y) + f (J x) (J y) + f (-J x) (-J y))

def avg (f : Pt → Pt → F) : F :=
  (table.map fun r => (r.1 : ℂ) • orbit f r.2.1 r.2.2).sum

theorem avg_map {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : F →ₗ[ℂ] V) (f : Pt → Pt → F) :
    L (avg f) = avg (fun x y => L (f x y)) := by
  simp [avg, orbit, map_list_sum, List.map_map, Function.comp_def]

def asym (f : Pt → Pt → F) (x y : Pt) : F := (2⁻¹ : ℂ) • (f x y - f x (x-y))

/-- Single series at a fixed parameter, with differences combined before
evaluating a singular term. The choice at (1,1,0) drops out. -/
abbrev Scalars := ℕ → ℕ → Pt → ℂ

def D₄ (c : Scalars) (i j : ℕ) :=
  7*c i j (z 0) + 24*c i j (w 1) + 21*c i j (z 2) + 8*c i j (w 3)
def D₂ (c : Scalars) (i j : ℕ) := c i j (w 1) - c i j (w 0) - c i j (z 3)

def derivative (c : Scalars) (x y : Pt) :=
  3 * (c 4 0 (x-y) - c 4 0 x) * c 1 1 y +
  2 * c 3 0 (x-y) * c 2 1 y +
  c 2 0 (x-y) * (c 3 1 y - c 3 1 x)

/-- Parity and the two E[2] distribution relations used by the Sage
derivative calculation, written without choosing any free generators. -/
def ScalarLaws (c : Scalars) : Prop :=
  ∀ i j : ℕ, 2 ≤ i+j → i+j ≤ 4 →
    (∀ x, c i j (-x) = (-1 : ℂ)^(i+j) * c i j x) ∧
    c i j (z 1) + c i j (z 4) + c i j (w 1) + c i j (w 4) =
      4 / (2 : ℂ)^(i+j) * c i j (z 2) ∧
    (i+j = 4 → c i j (z 0) + c i j (z 3) + c i j (w 0) + c i j (w 3) =
      c i j (z 0) / 4)

/-- Finite identity verified by verify_primitive in verify_m4_H_certificate.py.
The factor 1/2 and both product types are retained. -/
def TableCheck : Prop :=
  ∀ c : Scalars, ScalarLaws c →
    avg (asym (derivative c)) =
      (3 * D₄ c 4 0 * D₂ c 1 1 - D₄ c 3 1 * D₂ c 2 0) / 2

abbrev Upper := {τ : ℂ // 0 < τ.im}

/-- For each twist the regularized Fourier sum on the span of the
kernels may be extended linearly to all symbols. Only the values
below are used. The last three equations are changes of variables
in separated products, with the same regularization on every term. -/
structure RaisingTrace (c : Scalars) (x y : Pt) (g s : ℂ) where
  sum : Symbol →ₗ[ℂ] ℂ
  diff : sum (fun p q => deriv (varyingGraph p q) 0) = g
  diffSingle : sum (fun p q => if q = 0 then deriv (varyingSingle p) 0 else 0) = s
  lineX : sum (dx 5 1) = c 5 1 x
  lineY : sum (dy 5 1) = c 5 1 y
  lineZ : sum (dz 5 1) = c 5 1 (x-y)
  first : sum p40 = (c 4 0 (x-y) - c 4 0 x) * c 1 1 y
  second : sum p30 = c 3 0 (x-y) * c 2 1 y
  third : sum p20 = c 2 0 (x-y) * (c 3 1 y - c 3 1 x)

theorem raw_derivative {c : Scalars} {x y : Pt} {g s : ℂ}
    (h : RaisingTrace c x y g s) :
    g + 6*c 5 1 x - c 5 1 y - 3*c 5 1 (x-y) = derivative c x y := by
  have e := congrArg h.sum raising
  rw [← graph_deriv] at e
  simp only [map_add, map_sub, map_smul, smul_eq_mul, h.diff, h.lineX, h.lineY,
    h.lineZ, h.first, h.second, h.third] at e
  rw [e, derivative]
  ring

structure Data (F : Type) [AddCommGroup F] [Module ℂ F] where
  D : F →ₗ[ℂ] (Upper → ℂ)
  atCM : F →ₗ[ℂ] ℂ
  single : Upper → Scalars
  rawGraph : Pt → Pt → F
  single42 : Pt → F
  product : F
  /-- The normalized form 2π⁴ M₂₀/(3y²). -/
  brown : F

def completed (g : Data F) (x y : Pt) :=
  g.rawGraph x y + (4⁻¹ : ℂ) • ((6 : ℂ) • g.single42 x -
    g.single42 y - (3 : ℂ) • g.single42 (x-y))

/-- W(x,y) = -H(X²;x,-y)/2. -/
def primitive (g : Data F) := avg (asym (completed g))

structure Laws (g : Data F) : Prop where
  injective : Function.Injective g.D
  scalar : ∀ τ, ScalarLaws (g.single τ)
  fourier : ∀ τ x y, Nonempty (RaisingTrace (g.single τ) x y
    (g.D (g.rawGraph x y) τ) (g.D (g.single42 x) τ))
  leibniz : ∀ τ, g.D g.product τ =
    3*D₄ (g.single τ) 4 0 * D₂ (g.single τ) 1 1 +
    D₄ (g.single τ) 3 1 * D₂ (g.single τ) 2 0

variable {g : Data F}

theorem raise42 (h : Laws g) (x : Pt) (τ : Upper) :
    g.D (g.single42 x) τ = 4*g.single τ 5 1 x := by
  obtain ⟨t⟩ := h.fourier τ x 0
  rw [← t.diffSingle, single_deriv, map_smul, t.lineX, smul_eq_mul]

theorem completed_derivative (h : Laws g) (τ : Upper) (x y : Pt) :
    g.D (completed g x y) τ = derivative (g.single τ) x y := by
  obtain ⟨t⟩ := h.fourier τ x y
  simp only [completed, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, raise42 h]
  rw [← raw_derivative t]
  ring

theorem source (h : Laws g) (check : TableCheck) (τ : Upper) :
    g.D (primitive g) τ =
    (3 * D₄ (g.single τ) 4 0 * D₂ (g.single τ) 1 1 -
      D₄ (g.single τ) 3 1 * D₂ (g.single τ) 2 0) / 2 := by
  let L := (LinearMap.proj τ : (Upper → ℂ) →ₗ[ℂ] ℂ).comp g.D
  change L (avg _) = _
  rw [avg_map, ← check _ (h.scalar τ)]
  congr 1
  funext x y
  simp only [asym, map_sub, map_smul]
  change (2⁻¹ : ℂ) • (g.D (completed g x y) τ - g.D (completed g x (x-y)) τ) = _
  rw [completed_derivative h, completed_derivative h]

end M4.Graph
