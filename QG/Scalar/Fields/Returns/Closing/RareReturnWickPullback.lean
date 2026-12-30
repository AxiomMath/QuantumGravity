import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! Exact Wick and free-flight conjugation into comoving coordinates. -/

noncomputable section

namespace QG.Boson

open ScalarModel Recognition QG.Spectral

def WickForm.pullback (P : WickForm) (U : realFrameSpace ≃ₗᵢ[ℝ] realFrameSpace) : WickForm where
  B := P.B.bilinearComp U.toContinuousLinearEquiv.toContinuousLinearMap
    U.toContinuousLinearEquiv.toContinuousLinearMap
  L := P.L.comp U.toContinuousLinearEquiv.toContinuousLinearMap
  r := P.r
  symm x y := P.symm (U x) (U y)
  hs b := P.hs ⟨U.symm.trans b.repr⟩

/-- The undilated Wick factor has exactly the pulled-back white symbol. -/
theorem WickForm.action_pullback_dilation {H : Hilbert} (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) (P : WickForm) (t : ℝ) (v : H.E) :
    (S.scaling L).symm (P.action S B t (S.scaling L v)) =
      (P.pullback (dilationFrame hL)).action S B t v := by
  have h := WickForm.action_dilation S B hL (P.pullback (dilationFrame hL)) P
    (fun _ _ => rfl) (fun _ => rfl) rfl t v
  rw [← h, LinearIsometryEquiv.symm_apply_apply]

private theorem flight_dilate {L : ℝ} (hL : 0 < L) (t : ℝ) (f : Amp) :
    freeFlight (L*t) (dilate L f) = dilate L (freeFlight t f) := by
  funext k i
  rw [freeFlight, dilate, dilate, freeFlight, norm_smul, Real.norm_of_nonneg hL.le]
  rw [show L*t*‖k‖ = t*(L*‖k‖) by ring]
  ring

/-- A laboratory free wait of duration `L*t` becomes a wait of duration `t`
on the undilated carrier. -/
theorem Sectors.free_scaling {H : Hilbert} (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 0 < L) (t : ℝ) (v : H.E) :
    (S.fock h).free (L*t) (S.scaling L v) = S.scaling L ((S.fock h).free t v) := by
  let F := S.fock h
  let V₁ := translations F.charge h (-(L*t), 0)
  let V₂ := translations F.charge h (-t, 0)
  have h₁ (x : H.E) : V₁ x = F.free (L*t) x := translations_time _ _ _
  have h₂ (x : H.E) : V₂ x = F.free t x := translations_time _ _ _
  have he : (S.scaling L).trans V₁ = V₂.trans (S.scaling L) := by
    apply unitaryOnTotal S.total
    rintro ⟨f, hf⟩
    change V₁ (S.scaling L (S.expVec f)) = S.scaling L (V₂ (S.expVec f))
    rw [h₁, h₂, S.scalingLaw L hL f hf, S.onFreeFlight hh _ (dilate_valid hL hf),
      S.onFreeFlight hh _ hf, S.scalingLaw L hL _ (freeFlight_valid t hf), flight_dilate hL]
  simpa only [LinearIsometryEquiv.trans_apply, h₁, h₂] using DFunLike.congr_fun he v

end QG.Boson
