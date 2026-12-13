import M7.FinitePart
import M7.Dual
import M7.Mellin
import M7.Walk
import M7.Replay

/-! Theorem 1.1 of m7-dual.tex, conditional on the explicitly listed
analytic inputs. See README.txt for their correspondence with the paper. -/
noncomputable section
open Real
namespace M7

theorem triple_values (faces : FaceIdentities) (m : MellinLaws) (e : MatrixChecks) :
    T 1 = 1215/448*(L₇/π^9) - 9/7168*(zeta 7/π^7) ∧
    T 2 = 135/512*(L₇/π^9) - 7/36864*(zeta 5/π^5) := by
  obtain ⟨one, two⟩ := dual faces e
  constructor
  · rw [one, delta_one m]
    ring
  · rw [two, delta_two m]
    ring

theorem m7_of_checks (w : WalkLaws) (faces : FaceIdentities) (m : MellinLaws)
    (e : MatrixChecks) :
    mahler = 154/(9*π^4) * zeta 5 + 5400/π^8 * L₇ := by
  have hp := pi_pos.ne'
  obtain ⟨t₁,t₂⟩ := triple_values faces m e
  rw [walk w, t₁, t₂]
  field_simp
  ring

theorem m7 (w : WalkLaws) (faces : FaceIdentities) (m : MellinLaws) :
    mahler = 154/(9*π^4) * zeta 5 + 5400/π^8 * L₇ :=
  m7_of_checks w faces m matrixChecks

#check m7
#print axioms m7
#print axioms m7_of_checks
#print axioms fp_laurent
#print axioms triple_check

end M7
