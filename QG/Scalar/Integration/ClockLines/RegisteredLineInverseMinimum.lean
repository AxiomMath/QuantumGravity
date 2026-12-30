import QG.ScalarModel.Amplitudes
import QG.Spectral.Forms
import QG.Spectral.Weights

/-! The squared-distance variational identity for the first inverse power. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

set_option autoImplicit false

variable {H : Hilbert} (C : Spectrum H)

private theorem lineInverse_operatorGraph (hC : C.nonnegative) (v : H.E) :
    Graph C.operator (inversePower C 1 v) (v - inversePower C 1 v) := by
  let z := inversePower C 1 v
  apply (powerOne C z (v - z)).mp
  rw [sub_add_cancel]
  exact (inversePowerGraph hC zero_le_one z v).mpr rfl

/-- The first inverse power takes every vector into the root domain. -/
theorem lineInverse_root (hC : C.nonnegative) (v : H.E) :
    inversePower C 1 v ∈ C.root.domain :=
  operatorToRoot hC (lineInverse_operatorGraph C hC v).choose

/-- The first inverse power minimizes squared distance plus the first moment
on the root domain, with the exact squared norm of the form error. -/
theorem lineInverse_minimum (hC : C.nonnegative) (v : H.E) (u : C.root.domain) :
    let z : C.root.domain := ⟨inversePower C 1 v, lineInverse_root C hC v⟩
    ‖(u : H.E) - v‖ ^ 2 + rawMean C u =
      ‖(z : H.E) - v‖ ^ 2 + rawMean C z +
        ‖(u : H.E) - (z : H.E)‖ ^ 2 + ‖C.root (u - z)‖ ^ 2 := by
  let z : C.root.domain := ⟨inversePower C 1 v, lineInverse_root C hC v⟩
  change ‖(u : H.E) - v‖ ^ 2 + rawMean C u =
    ‖(z : H.E) - v‖ ^ 2 + rawMean C z + ‖(u : H.E) - (z : H.E)‖ ^ 2 + ‖C.root (u - z)‖ ^ 2
  have hMean (w : C.root.domain) : rawMean C (w : H.E) = ‖C.root w‖ ^ 2 :=
    (rootMoment hC (show Graph C.root (w : H.E) (C.root w) from ⟨w.property, rfl⟩)).symm
  have hOp : Graph C.operator (z : H.E) (v - (z : H.E)) := lineInverse_operatorGraph C hC v
  have hPair : ⟪((u - z : C.root.domain) : H.E), v - (z : H.E)⟫_ℂ =
      ⟪C.root (u - z), C.root z⟫_ℂ :=
    (formOperatorPair hC (u - z).property hOp).mp ⟨_, _, ⟨(u - z).property, rfl⟩, ⟨z.property, rfl⟩, rfl⟩
  have hCross : (⟪((u - z : C.root.domain) : H.E), (z : H.E) - v⟫_ℂ).re =
      -(⟪C.root (u - z), C.root z⟫_ℂ).re := by
    rw [show (z : H.E) - v = -(v - (z : H.E)) by abel, inner_neg_right, hPair, Complex.neg_re]
  have hSplit : (u : H.E) - v = ((u - z : C.root.domain) : H.E) + ((z : H.E) - v) := by
    change (u : H.E) - v = ((u : H.E) - (z : H.E)) + ((z : H.E) - v)
    abel
  have hRootSplit : C.root u = C.root (u - z) + C.root z := by
    rw [LinearPMap.map_sub, sub_add_cancel]
  rw [hMean u, hMean z, hSplit, hRootSplit, norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
  simp only [Submodule.coe_sub] at hCross
  simp only [RCLike.re_to_complex, Submodule.coe_sub, hCross]
  ring

end QG.Scalar.Integration.RegisteredClockBlocks
