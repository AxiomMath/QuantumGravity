import QG.Scalar.Fields.Occupation.OccupiedMixedRow

/-! A sharper plane majorant applies directly to the existing mixed splitter. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields Fields.OccupiedSandwich
open private cubicMixedSplitter cubicMixedKernel cubicMixedKernel_measurable
  cubicMixedMajorant_memLp cubicMixedKernel_le from QG.Scalar.Fields.Occupation.OccupiedMixedRow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Both constructions read the same almost-everywhere multiplier on the
original plane with the unchanged spectator measure. -/
theorem slow_splitter_norm_of_majorant (c : Constants) (cut : ShearCut) (k m : ℕ)
    (a : Spins 3) {M : Space3 → ℝ} (hM : MemLp M 2 volume)
    (hBound : ∀ q : Space3 × Space3,
      ‖cubicLabMixed c cut k (cubicMixedPlane q) a‖ ≤ ‖M q.1‖) :
    ‖cubicMixedSplitter c cut k m a‖ ≤ Real.sqrt (∫ q, ‖M q‖ ^ 2) := by
  have hK := cubicMixedKernel_measurable c cut k m a
  have hsharp (p : (Space3 × Space3) × Modes m) :
      ‖cubicMixedKernel c cut k m a p‖ ≤ ‖M p.1.1‖ := hBound p.1
  have he : cubicMixedSplitter c cut k m a = rareReturn_splitBlock (dm m) hK hM hsharp := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (rareReturn_splitBlock_ae (dm m) hK (cubicMixedMajorant_memLp c cut)
      (cubicMixedKernel_le c cut k m a) f).trans
        (rareReturn_splitBlock_ae (dm m) hK hM hsharp f).symm
  rw [he]
  exact rareReturn_splitBlock_norm (dm m) hK hM hsharp

end QG.Scalar.Integration.RegisteredSplitting
