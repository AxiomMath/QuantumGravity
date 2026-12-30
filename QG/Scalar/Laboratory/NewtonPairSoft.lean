import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftLegs
import QG.Scalar.Integration.Splitting.RegisteredSpeciesConversion

/-! The staged tensor pair conversion vanishes on soft inputs in either orientation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Boson.Removal Fields QG.Scalar.Integration.RegisteredSpeciesConversion

set_option autoImplicit false

private theorem hardModeCut_zero_of_soft {c : Constants} {B : ℝ} {n : ℕ}
    {S : Set (Modes n)} (hS : MeasurableSet S)
    (hHard : ∀ p ∈ S, ∃ i, B ^ (-(1 / 8) : ℝ) ≤ frequency c (p.1 i))
    {u : Lp ℂ 2 (dm n)} (hu : NewtonSoftModes c B u) :
    hardModeCut hS u = 0 := by
  apply Lp.ext
  filter_upwards [hardModeCut_ae hS u, hu, Lp.coeFn_zero ℂ 2 (dm n)] with p hCut hSoft hZero
  rw [hCut, hZero, Pi.zero_apply]
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]
    by_contra hNonzero
    obtain ⟨i, hi⟩ := hHard p hp
    exact hi.not_gt (hSoft hNonzero i)
  · rw [indicator_of_notMem hp]

/-- The incident cut excludes soft inputs, and the target cut excludes soft
inputs to the adjoint. This holds for arbitrary supplied pair dyads. -/
theorem newton_pair_soft (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2))
    (c : Constants) (a B : ℝ) :
    NewtonSoftTransfer c B (QG.Scalar.Integration.RegisteredSpeciesConversion.stagePairTransfer D c a B) := by
  constructor
  · intro u hu
    simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hSource : pairSourceCut c a B j u = 0 := by
      unfold pairSourceCut
      exact hardModeCut_zero_of_soft _ (fun p hp => ⟨0, hp.2.2⟩) hu
    simp only [pairDyad, ContinuousLinearMap.comp_apply, hSource, map_zero, smul_zero]
  · intro v hv
    rw [stagePairTransfer_adjoint]
    simp only [_root_.sum_apply, _root_.smul_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hTarget : pairTargetCut c a B j v = 0 := by
      unfold pairTargetCut
      exact hardModeCut_zero_of_soft _ (fun p hp => ⟨0, (hp 0).2.2⟩) hv
    simp only [pairDyad_adjoint, ContinuousLinearMap.comp_apply, hTarget, map_zero, smul_zero]

end QG.Scalar.Laboratory
