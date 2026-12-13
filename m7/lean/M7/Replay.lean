import M7.Matrix

/-! The only use of native evaluation. M7.m7_of_checks takes MatrixChecks as an
explicit argument for users who prefer to check the products with Sage. -/
namespace M7

theorem matrixChecks : MatrixChecks := by
  unfold MatrixChecks MomentRows.Checked
  constructor <;> native_decide

end M7
