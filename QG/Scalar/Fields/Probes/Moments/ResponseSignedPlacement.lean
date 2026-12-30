import QG.Scalar.Fields.Probes.Moments.ResponsePlacementSuffix

/-! The exact signed registered wait in the spectral and field coordinates. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Recognition QG.Spectral
open private energyMap_wait from QG.Scalar.Fields.Returns.Closing.RareReturnWord

/-- Both signs of the registered wait preserve the placement enclosure
    in the installed spectral coordinates. -/
theorem ResponsePlacementSupport.wait_spectral {c : Constants} {x : Realized c}
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {scale B₁ B₂ B₃ : ℝ} {v : x.H.E}
    (hv : ResponsePlacementSupport S scale B₁ B₂ B₃ (x.energyMap v)) (t : ℝ) :
    ResponsePlacementSupport S scale B₁ B₂ B₃ (x.energyMap (x.wait t v)) := by
  rw [energyMap_wait t v, hF, Fock.free]
  rw [show (S.fock c.hbar).energy =
    (marginal (S.fock c.hbar).charge measurable_fst).spectral from rfl]
  rw [marginalBounded _ measurable_fst (forwardBB c.hbar t)]
  exact hv.fock_bounded c.hbar
    ⟨(forwardBB c.hbar t).1.comp measurable_fst, 1, fun a => by
      change ‖forward c.hbar t a.1‖ ≤ 1
      rw [forwardWave, waveNorm]⟩

/-- The exact cut wait is free flight conjugated by the two installed
    identifications, for all real waiting times. -/
theorem response_cut_wait_spectral {c : Constants} (x : Realized c) (t : ℝ) (v : x.H.E) :
    x.J.symm (x.wait t (x.J v)) =
      (x.J.trans x.energyMap).symm (x.F.free t ((x.J.trans x.energyMap) v)) := by
  apply (x.J.trans x.energyMap).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    using energyMap_wait t (x.J v)

/-- Cut-coordinate propagation at a signed wait follows from the two
    placement transfers through the installed field-to-spectral unitary.
    The intervening free flight introduces no enlargement. -/
theorem ResponsePlacementSupport.wait_cut_of_transfers {c : Constants} {x : Realized c}
    {S : Sectors x.H} (hF : x.F = S.fock c.hbar) {scale B₁ B₂ B₃ scale' C₁ C₂ C₃ : ℝ}
    {v : x.H.E} (hv : ResponsePlacementSupport S scale B₁ B₂ B₃ (x.J.symm v))
    (hIn : ∀ u : x.H.E, ResponsePlacementSupport S scale B₁ B₂ B₃ u →
      ResponsePlacementSupport S scale B₁ B₂ B₃ ((x.J.trans x.energyMap) u))
    (hOut : ∀ u : x.H.E, ResponsePlacementSupport S scale B₁ B₂ B₃ u →
      ResponsePlacementSupport S scale' C₁ C₂ C₃ ((x.J.trans x.energyMap).symm u))
    (t : ℝ) : ResponsePlacementSupport S scale' C₁ C₂ C₃ (x.J.symm (x.wait t v)) := by
  have hi : ResponsePlacementSupport S scale B₁ B₂ B₃ (x.energyMap v) := by
    simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
      using hIn (x.J.symm v) hv
  have he : (x.J.trans x.energyMap).symm (x.energyMap (x.wait t v)) = x.J.symm (x.wait t v) := by
    apply (x.J.trans x.energyMap).injective
    simp only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply]
  rw [← he]
  exact hOut _ (hi.wait_spectral hF t)

end QG.Scalar.Fields
