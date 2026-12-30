import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleModeRead

/-! Conjugation and the installed phase preserve one-body band completeness. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering
open private middle_screen_conj from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleEndpointScreen
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

private theorem middle_band_pair {A : Set Space3} {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ k ∂volume, k ∉ A → f k = 0) (v : faceOneBodyBand A) :
    ⟪faceAmpOfBand f hf hs, v⟫_ℂ = pairAmp f (frameRep v) := by
  change ⟪ampLp f, (v : RealFrameAmbient)⟫_ℂ = _
  conv_lhs => rw [← ampLp_faceOneBodyBand_rep v]
  exact ampLp_inner hf (faceOneBodyBand_valid v)

private theorem middle_dense_of_tests {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {b : ι → E}
    (h : ∀ v, (∀ a, ⟪b a,v⟫_ℂ = 0) → v = 0) :
    Dense (Submodule.span ℂ (range b) : Set E) := by
  rw [dense_iff_closure_eq]
  change ((Submodule.span ℂ (range b)).topologicalClosure : Set E) = univ
  suffices (Submodule.span ℂ (range b))ᗮ = ⊥ by
    rw [Submodule.topologicalClosure_eq_top_iff.mpr this]
    rfl
  apply le_antisymm _ bot_le
  intro v hv
  exact (Submodule.mem_bot ℂ).mpr (h v fun a =>
    (Submodule.mem_orthogonal _ _).mp hv (b a) (Submodule.subset_span (mem_range_self a)))

private def middle_conjAmp (f : Amp) : Amp := fun q a => conj (f q a)

private theorem middle_conj_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (middle_conjAmp f) :=
  ⟨fun a => (hf.1 a).star, hf.2.mono fun _ hq => middle_screen_conj hq⟩

private theorem middle_conj_support {A : Set Space3} {f : Amp}
    (hs : ∀ᵐ q ∂volume, q ∉ A → f q = 0) :
    ∀ᵐ q ∂volume, q ∉ A → middle_conjAmp f q = 0 := by
  filter_upwards [hs] with q hq hout
  funext a
  simp [middle_conjAmp, hq hout]

private theorem middle_conj_pair (f g : Amp) :
    pairAmp (middle_conjAmp f) (middle_conjAmp g) = conj (pairAmp f g) := by
  simp only [pairAmp, middle_conjAmp, ← integral_conj, map_sum, map_mul, RCLike.conj_conj]

private theorem middle_conj_dense {A : Set Space3} {ι : Type*}
    (e : ι → Amp) (he : ∀ a, Amplitude (e a))
    (hs : ∀ a, ∀ᵐ q ∂volume, q ∉ A → e a q = 0)
    (hd : Dense (Submodule.span ℂ (range fun a => faceAmpOfBand (e a) (he a) (hs a)) :
      Set (faceOneBodyBand A))) :
    Dense (Submodule.span ℂ (range fun a =>
      faceAmpOfBand (middle_conjAmp (e a)) (middle_conj_valid (he a)) (middle_conj_support (hs a))) :
      Set (faceOneBodyBand A)) := by
  apply middle_dense_of_tests
  intro v hv
  let w := faceAmpOfBand (middle_conjAmp (frameRep v)) (middle_conj_valid (faceOneBodyBand_valid v))
    (middle_conj_support (faceOneBodyBand_support v))
  have hwRep : frameRep (w : RealFrameAmbient) =ᵐ[volume] middle_conjAmp (frameRep v) :=
    frameRep_ampLp (middle_conj_valid (faceOneBodyBand_valid v))
  have hw : w = 0 := by
    apply eqByTotal ((totalSpan _).mpr hd)
    intro a
    rw [inner_zero_right, middle_band_pair, realFrame_pair_congr EventuallyEq.rfl hwRep]
    have h := hv a
    rw [middle_band_pair] at h
    have h' := middle_conj_pair (e a) (middle_conjAmp (frameRep v))
    have hInv : middle_conjAmp (middle_conjAmp (frameRep v)) = frameRep v := by
      funext q i
      simp [middle_conjAmp]
    rw [hInv, h] at h'
    simpa only [map_zero, RCLike.conj_conj] using (congrArg conj h').symm
  have hz : middle_conjAmp (frameRep v) =ᵐ[volume] (0 : Amp) := by
    rw [hw] at hwRep
    exact hwRep.symm.trans realFrame_rep_zero
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [hz, realFrame_rep_zero] with q hq hzero
  change frameRep (v : RealFrameAmbient) q = frameRep (0 : RealFrameAmbient) q
  rw [hzero]
  funext a
  have h := congrFun hq a
  simpa only [middle_conjAmp, Pi.zero_apply, map_zero, RCLike.conj_conj] using congrArg conj h

private theorem middle_translate_inv (b : Space3) (f : Amp) :
    responseCalibrationTranslate b (responseCalibrationTranslate (-b) f) = f := by
  funext q a
  simp only [responseCalibrationTranslate, inner_neg_left, ← mul_assoc]
  rw [← cis_add_delay, add_neg_cancel]
  simp [cis]

private theorem middle_translate_dense {A : Set Space3} {ι : Type*}
    (b : Space3) (B : HilbertBasis ι ℂ (faceOneBodyBand A)) :
    Dense (Submodule.span ℂ (range fun a =>
        faceAmpOfBand (responseCalibrationTranslate b (frameRep (B a)))
          (responseCalibration_translate_valid b (faceOneBodyBand_valid (B a)))
          (responseCalibration_translate_support b (B a))) : Set (faceOneBodyBand A)) := by
  apply middle_dense_of_tests
  intro v hv
  let w := faceAmpOfBand (responseCalibrationTranslate (-b) (frameRep v))
    (responseCalibration_translate_valid (-b) (faceOneBodyBand_valid v))
    (responseCalibration_translate_support (-b) v)
  have hwRep : frameRep (w : RealFrameAmbient) =ᵐ[volume] responseCalibrationTranslate (-b) (frameRep v) :=
    frameRep_ampLp (responseCalibration_translate_valid (-b) (faceOneBodyBand_valid v))
  have hw : w = 0 := by
    have hDense : Dense (Submodule.span ℂ (range B) : Set (faceOneBodyBand A)) := by
      rw [dense_iff_closure_eq]
      change ((Submodule.span ℂ (range B)).topologicalClosure : Set (faceOneBodyBand A)) = univ
      rw [B.dense_span]
      rfl
    apply eqByTotal ((totalSpan B).mpr hDense)
    intro a
    rw [inner_zero_right]
    have hB : faceAmpOfBand (frameRep (B a)) (faceOneBodyBand_valid (B a))
        (faceOneBodyBand_support (B a)) = B a :=
      Subtype.ext (ampLp_faceOneBodyBand_rep (B a))
    conv_lhs => rw [← hB]
    rw [middle_band_pair, realFrame_pair_congr EventuallyEq.rfl hwRep]
    rw [← responseCalibration_translate_pair b, middle_translate_inv]
    have h := hv a
    rw [middle_band_pair] at h
    exact h
  have hz : responseCalibrationTranslate (-b) (frameRep v) =ᵐ[volume] (0 : Amp) := by
    rw [hw] at hwRep
    exact hwRep.symm.trans realFrame_rep_zero
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [hz, realFrame_rep_zero] with q hq hzero
  change frameRep (v : RealFrameAmbient) q = frameRep (0 : RealFrameAmbient) q
  rw [hzero]
  have h := congrFun (congrArg (fun f : Amp => f q) (middle_translate_inv b (frameRep v))).symm
  funext a
  refine (h a).trans ?_
  change cis ⟪b,q⟫_ℝ * responseCalibrationTranslate (-b) (frameRep v) q a = 0
  rw [hq]
  exact mul_zero _

end QG.Scalar.Fields
