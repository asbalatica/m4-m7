import M4.Graphs

/-!
# The seven terms of the level-six primitive

Only the three degree-two arguments of H enter. X² and Y² are
expressed using W. We compute XY by polarization of the cyclic terms.
-/
noncomputable section
namespace M4.Graph
variable {F : Type} [AddCommGroup F] [Module ℂ F]

/-- The seven terms in equation m4-seven-H. Each orbit is a mean,
so the factor -1/3 times twelve elements becomes -4. -/
def seven (X₂ XY Y₂ : Pt → Pt → F) : F :=
  (-4 : ℂ) • ((5 : ℂ) • orbit X₂ (z 1) (w 3)
    + orbit XY (z 1) (w 1)
    + (3 : ℂ) • orbit XY (z 2) (z 1)
    + orbit XY (w 3) (z 3)
    + (4 : ℂ) • orbit Y₂ (z 1) (z 5)
    + orbit Y₂ (z 3) (z 3)
    + (3 : ℂ) • orbit Y₂ (z 3) (w 2))

def Xarg (w : Pt → Pt → F) (x y : Pt) := (-2 : ℂ) • w x (-y)
def Yarg (w : Pt → Pt → F) (x y : Pt) := -Xarg w y x

def bracketX (c : Scalars) (x y : Pt) := 3*c 4 0 x*c 1 1 y - c 3 1 x*c 2 0 y
def bracketXY (c : Scalars) (x y : Pt) := c 3 0 x*c 2 1 y - c 3 0 y*c 2 1 x

/-- XY, (-X-Y)X and Y(-X-Y), respectively. -/
def mixedDerivative (c : Scalars) (x y : Pt) :=
  let t := -x-y
  bracketXY c x y - bracketX c y t - bracketXY c y t
    - bracketXY c t x + bracketX c x t

def SevenCheck : Prop :=
  ∀ c : Scalars, ScalarLaws c →
    let w := asym (derivative c)
    seven (Xarg w) (mixedDerivative c) (Yarg w) =
      (3 * D₄ c 4 0 * D₂ c 1 1 - D₄ c 3 1 * D₂ c 2 0) / 2

/-- Polarize the X² argument using the cyclic permutation (x,y,t) ↦ (t,x,y).
The square (X+Y)² is the X² term at (t,x). -/
def polarize (w : Pt → Pt → F) (x y : Pt) :=
  (2⁻¹ : ℂ) • (Xarg w (-x-y) x - Xarg w x y + Xarg w y x)

def sevenPrimitive (g : Data F) :=
  let w := asym (completed g)
  seven (Xarg w) (polarize w) (Yarg w)

/-- All weight-two terms are differences before evaluation at zero. -/
theorem X_derivative {c : Scalars} (h : ScalarLaws c) (x y : Pt) :
    let t := -x-y
    Xarg (asym (derivative c)) x y =
    bracketX c x y + bracketX c y t + 2*bracketXY c y t -
      bracketX c t y - bracketX c x t := by
  have e (i j : ℕ) (lo : 2 ≤ i+j) (hi : i+j ≤ 4) (a : Pt) :=
    (h i j lo hi).1 a
  simp only [Xarg, asym, derivative, bracketX, bracketXY, smul_eq_mul,
    show x - -y = -(-x-y) by abel, show x - -(-x-y) = -y by abel]
  simp only [e 4 0 (by decide) (by decide), e 3 0 (by decide) (by decide),
    e 2 0 (by decide) (by decide), e 1 1 (by decide) (by decide),
    e 2 1 (by decide) (by decide), e 3 1 (by decide) (by decide)]
  ring

theorem XY_derivative {c : Scalars} (h : ScalarLaws c) (x y : Pt) :
    polarize (asym (derivative c)) x y = mixedDerivative c x y := by
  simp only [polarize, smul_eq_mul, X_derivative h, mixedDerivative,
    show -(-x-y)-x = y by abel, show -y-x = -x-y by abel, bracketXY]
  ring

private theorem orbit_eval (L : F →ₗ[ℂ] ℂ) (f : Pt → Pt → F) (x y : Pt) :
    L (orbit f x y) = orbit (fun i j => L (f i j)) x y := by
  simp only [orbit, map_add, map_smul]

variable {g : Data F}

theorem seven_source (h : Laws g) (check : SevenCheck) (τ : Upper) :
    g.D (sevenPrimitive g) τ =
    (3 * D₄ (g.single τ) 4 0 * D₂ (g.single τ) 1 1 -
      D₄ (g.single τ) 3 1 * D₂ (g.single τ) 2 0) / 2 := by
  let L := (LinearMap.proj τ : (Upper → ℂ) →ₗ[ℂ] ℂ).comp g.D
  have e (i j) : L (asym (completed g) i j) = asym (derivative (g.single τ)) i j := by
    simp only [asym, map_smul, map_sub]
    change (2⁻¹ : ℂ) • (g.D (completed g i j) τ - g.D (completed g i (i-j)) τ) = _
    rw [completed_derivative h, completed_derivative h]
  have e' (i j) : L (polarize (asym (completed g)) i j) =
      mixedDerivative (g.single τ) i j := by
    rw [← XY_derivative (h.scalar τ)]
    simp only [polarize, Xarg, map_smul, map_sub, map_add, e]
  change L (sevenPrimitive g) = _
  rw [← check _ (h.scalar τ)]
  simp only [sevenPrimitive, seven, map_add, map_smul, orbit_eval, Yarg, Xarg, map_neg, e, e']
  rfl

/-- Equality of the seven-term primitive and the twenty-orbit expression. -/
theorem seven_eq_twenty (h : Laws g)
    (s : SevenCheck) (t : TableCheck) : sevenPrimitive g = primitive g := by
  apply h.injective
  funext τ
  rw [seven_source h s, source h t]

theorem identify_seven (h : Laws g) (s : SevenCheck)
    (brownD : ∀ τ, g.D g.brown τ = 3 * D₄ (g.single τ) 4 0 * D₂ (g.single τ) 1 1) :
    g.brown = sevenPrimitive g + (2⁻¹ : ℂ) • g.product := by
  apply h.injective
  funext τ
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, seven_source h s,
    h.leibniz, brownD]
  ring

end M4.Graph
