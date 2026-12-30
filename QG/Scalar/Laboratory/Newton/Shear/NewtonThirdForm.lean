import QG.Spectral.Compact
import QG.Spectral.Powers

/-! Graph and imaginary-form bounds after retaining the third Newton variation. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- The retained third variation adds its order-16 graph bound and costs
one squared incident norm in the imaginary form. -/
theorem newton_third_form {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p h M A B : ℝ} (hh : 0 < h) {v y q u : H.E}
    (hy : Graph (E.power p) v y) (hq : E.graphBound 16 q A)
    (form : ∀ w, Graph (E.power (p+p)) v w → |(⟪w, q⟫_ℂ).im| ≤ h * M * ‖y‖^2)
    (hu : E.graphBound 16 u B) (hp : E.graphBound p u ‖y‖) :
    E.graphBound 16 (q+u) (A+B) ∧
      ∀ w, Graph (E.power (p+p)) v w → |(⟪w, q+u⟫_ℂ).im| ≤ h * (M+h⁻¹) * ‖y‖^2 := by
  constructor
  · obtain ⟨a, ha, hNa⟩ := hq
    obtain ⟨b, hb, hNb⟩ := hu
    exact ⟨a + b, graphMem.mpr ((E.power 16).graph.add_mem (graphMem.mp ha) (graphMem.mp hb)),
      (norm_add_le _ _).trans (add_le_add hNa hNb)⟩
  · intro w hw
    obtain ⟨z, hz, hNz⟩ := hp
    have hyw : Graph (E.power p) y w := (powerProduct hE hy p w).mpr hw
    have hPair := symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E p)) hyw hz
    have hThird : |(⟪w, u⟫_ℂ).im| ≤ ‖y‖^2 := by
      rw [hPair]
      calc
        _ ≤ ‖⟪y, z⟫_ℂ‖ := Complex.abs_im_le_norm _
        _ ≤ ‖y‖ * ‖z‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_left hNz (norm_nonneg _)
        _ = ‖y‖^2 := (pow_two _).symm
    rw [inner_add_right, Complex.add_im]
    calc
      _ ≤ |(⟪w, q⟫_ℂ).im| + |(⟪w, u⟫_ℂ).im| := abs_add_le _ _
      _ ≤ h * M * ‖y‖^2 + ‖y‖^2 := add_le_add (form w hw) hThird
      _ = h * (M+h⁻¹) * ‖y‖^2 := by
        rw [mul_add, mul_inv_cancel₀ hh.ne', add_mul, one_mul]

end QG.Scalar.Laboratory
