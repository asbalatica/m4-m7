import M7.Periods

/-! The Mellin calculation in Section 4. All function arguments are real
heights. The symbols m₋ and J use the same subtraction at the lower cusp. -/
noncomputable section
open Real Set MeasureTheory
namespace M7

def X (t : ℝ) := g₂ t - g₂ (3*t)/3
def Y (t : ℝ) := -g₄ t + g₄ (2*t)/2 + g₄ (3*t) - g₄ (6*t)/2
def U (t : ℝ) := g₂ t - g₂ (3*t)/9
def V (t : ℝ) := -g₂ t + g₂ (2*t)/8 + g₂ (3*t)/9 - g₂ (6*t)/72
def beta : ℝ := -65/72
def W (t : ℝ) := 26/27*V t - beta*U t
def D (f : ℝ → ℝ) (t : ℝ) := -(deriv f t)/(2*π)

def negM (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  fp (fun δ => ∫ t in Ioi δ, f t / t^(j+1))

def S (j : ℕ) (t : ℝ) : ℝ :=
  ∑' m : ℕ, ∑' l : ℕ, ((m : ℝ)+1)^(3-j) / ((l : ℝ)+1)^j *
    Real.exp (-2*π*t*((m : ℝ)+1)*((l : ℝ)+1))
def primitive (j : ℕ) (t : ℝ) := S j t - 3/(3:ℝ)^j * S j (3*t)
def J (n j : ℕ) := fp (fun δ =>
  ∫ t in Ioi δ, t^(2*n-j) * H t * primitive j t)

/-- The involution on the last pair of zeta factors in Lemma 4.1. -/
theorem mellin_factors (n j z : ℤ) (Z : ℤ → ℝ) :
    let b := 5 - 2*n + j
    let k := 6 - 2*n
    Z (z+j-3)*Z (z+j)*(Z (b+z)*Z (b+z-5)) =
      Z (z+j-3)*Z (z+j-2*n)*(Z (b+z)*Z (b+z-k+1)) := by
  dsimp
  rw [show 5-2*n+j+z-5 = z+j-2*n by ring,
      show 5-2*n+j+z-(6-2*n)+1 = z+j by ring]
  ring

/-- The two Serre derivatives on a weight-two form. The inputs g, dg,
E, w, dw, ddw denote the values of g₂, Dg₂, E₄, W, DW, D²W. -/
theorem serre_identity (g dg E w dw ddw : ℝ) (h : dg = -2*g^2 + E/288) :
    dg*w - g*dw - ddw/12 =
      E*w/216 - (ddw + 4*dg*w + 4*g*dw + 8*g*(dw+4*g*w))/12 := by
  rw [h]
  ring

/-- Analytic input at the level of individual Mellin integrals. These
are the shuffle and pairings, modular identities after applying Mellin,
integration by parts, the Fricke transformation and onefold evaluations. -/
structure MellinLaws : Prop where
  shuffle1 : delta 1 = J 1 2 / (4*π^2)
  shuffle2 : delta 2 = 2/3 * (-1/120) * (65*zeta 5/(6*(2*π)^5)) +
    J 2 2 / (2*π^2) + J 2 3 / (4*π^3)
  pair12 : J 1 2 = -(negM (X*Y) 1 - (-1/36)*negM Y 1)
  pair22 : J 2 2 = negM (D U * V) 1 + beta/(4*π)*negM (D U) 2
  pair23 : J 2 3 = negM (U*V) 2 - (-1/27)*negM V 2 + beta/(4*π)*negM U 3
  sturm1 : negM (X*Y) 1 + negM (D Y) 1/9 =
    (2*negM g₆ 1 - negM f₆ 1)/504
  sturm2 : negM (D U * V) 1 - negM (U * D V) 1 - negM (D (D W)) 1/12 =
    negM f₆ 1/2592
  partsY : negM (D Y) 1 = -negM Y 2/π
  partsU : negM (D U) 2 = -3/(2*π)*negM U 3
  partsUV : negM (U*V) 2 = -π*(negM (D U * V) 1 + negM (U * D V) 1)
  partsW : negM (D (D W)) 1 = 6/(2*π)^2*(26/27*negM V 3 - beta*negM U 3)
  y1 : negM Y 1 = 0
  y2 : negM Y 2 = -8*negM g₄ 2
  v2 : negM V 2 = 0
  v3 : negM V 3 = 0
  u3 : negM U 3 = -2*negM g₂ 3
  g2 : negM g₂ 3 = -zeta 5/(120*π)
  g4 : negM g₄ 2 = zeta 3/504
  g6 : negM g₆ 1 = -15*zeta 7/(16*π^5)
  fricke : negM f₆ 1 = 6^4 * (∫ t in Ioi (0 : ℝ), t^6 * f₆ t)

theorem fricke_value (h : MellinLaws) :
    negM f₆ 1 = 6^4 * 720 * L₇/(2*π)^7 := by
  have hp := pi_pos.ne'
  rw [h.fricke, L₇]
  field_simp

theorem delta_one (h : MellinLaws) :
    delta 1 = 405/112*(L₇/π^9) + (zeta 3/π^3)/2268 + 5*(zeta 7/π^7)/5376 := by
  have xy : negM (X*Y) 1 = (2*negM g₆ 1 - negM f₆ 1)/504 - negM (D Y) 1/9 :=
    eq_sub_of_add_eq h.sturm1
  rw [h.shuffle1, h.pair12, h.y1, xy, h.partsY, h.y2, h.g4, h.g6, fricke_value h]
  ring

theorem delta_two (h : MellinLaws) :
    delta 2 = 45/64*(L₇/π^9) + 13*(zeta 5/π^5)/27648 := by
  have uv : negM (D U * V) 1 =
      negM f₆ 1/2592 + negM (D (D W)) 1/12 + negM (U * D V) 1 := by
    linarith only [h.sturm2]
  rw [h.shuffle2, h.pair22, h.pair23, h.partsUV, uv, h.partsW,
    h.partsU, h.v2, h.v3, h.u3, h.g2, fricke_value h, beta]
  have hp := pi_pos.ne'
  field_simp
  ring

end M7
