import SynchronousBinary.Tsirelson.ResponsePhysical

/-! Physical response coefficients in the summation coordinates of §12. -/
noncomputable section
set_option autoImplicit false
namespace SynchronousBinary.Tsirelson.Response.Phys
open scoped Matrix.Norms.Frobenius

def response {d : ℕ} (H : V d →L[ℝ] V d) (g : Fin d → V d) (i j : Fin d) : ℝ :=
  dual d (g i) (Ring.inverse H (g j))

end SynchronousBinary.Tsirelson.Response.Phys
