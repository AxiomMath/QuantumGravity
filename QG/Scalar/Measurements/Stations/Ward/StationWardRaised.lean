import QG.Scalar.Measurements.Stations.Ward.StationWardHalf
import QG.Scalar.Measurements.Stations.Ward.StationWardSplit
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Fields.Reconstruction.ReconstructRank

/-! The inverse positive graph controls the direct negative half weight. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Geometry
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Geometry.DifferenceProof (mapValid inversePairIm)
open private weighted_amp_of_bound normAmp_weighted_le weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private annular_weight_away from QG.Scalar.Fields.Reconstruction.ReconstructRank

theorem stationWardRaised (c : Constants) {F : Tangent} {M : ℝ} (hM : 0 < M)
    (bound : ∀ g, Annular g → StationWardDomain (ampLp g) ∧
      StationWardDomain (ampLp (F.inverse g)) ∧
      ‖stationWardUp (ampLp (F.inverse g))‖ ≤ M * ‖stationWardUp (ampLp g)‖)
    {f : Amp} (hf : Annular f) :
    ‖stationWardDown (ampLp (F.direct (toEnergy c f)))‖ ≤
      M * Real.sqrt c.hbar * normAmp f := by
  let w (p : Space3) := Real.sqrt (1+‖p‖)
  let wInv (p : Space3) := (w p)⁻¹
  let e := toEnergy c f
  let z := F.direct e
  have hW (p : Space3) : 1 ≤ w p := by
    apply Real.le_sqrt_of_sq_le
    simpa only [one_pow] using le_add_of_nonneg_right (norm_nonneg p)
  have hWpos (p : Space3) : 0 < w p := zero_lt_one.trans_le (hW p)
  have hWInvMeas : Measurable wInv :=
    (((continuous_const.add continuous_norm).sqrt.measurable : Measurable w)).inv
  have hWeighted (a : Amp) (ha : Amplitude a) : Amplitude (weightedAmp a wInv) := by
    apply weighted_amp_of_bound ha hWInvMeas zero_le_one
    intro p
    exact (abs_of_nonneg (inv_nonneg.mpr (hWpos p).le)).trans_le (inv_le_one_of_one_le₀ (hW p))
  have hDown (a : Amp) (ha : Amplitude a) :
      stationWardDown (ampLp a) = ampLp (weightedAmp a wInv) := by
    apply frameRep_ext
    filter_upwards [stationWardDown_apply (ampLp a), frameRep_ampLp ha,
      frameRep_ampLp (hWeighted a ha)] with p hWeight hA hRep
    rw [hRep]
    funext j
    change stationWardDown (ampLp a) p j = _
    have hA' : ampLp a p j = a p j := congrFun hA j
    rw [hWeight, PiLp.smul_apply, hA']
    rfl
  have he : Amplitude e := (stationAnnularEnergy c hf).1
  have hz : Amplitude z := mapValid F.continuous.1 he
  have hEnergy : ‖stationWardDown (ampLp e)‖ ≤ Real.sqrt c.hbar * normAmp f := by
    let q (p : Space3) := wInv p * Real.sqrt (c.hbar * ‖p‖)
    have hEnergyEq : weightedAmp e wInv = weightedAmp f q := by
      funext p
      exact smul_smul _ _ _
    rw [hDown e he, ampLp_norm (hWeighted e he), hEnergyEq]
    refine normAmp_weighted_le (w := q) hf.1
      (hWInvMeas.mul ((continuous_const.mul continuous_norm).sqrt.measurable))
      (Real.sqrt_nonneg _) fun p => ?_
    have hq : 0 ≤ q p := mul_nonneg (inv_nonneg.mpr (hWpos p).le) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hq]
    change (w p)⁻¹ * Real.sqrt (c.hbar * ‖p‖) ≤ Real.sqrt c.hbar
    rw [Real.sqrt_mul c.quantum.le]
    calc
      _ = Real.sqrt c.hbar * (Real.sqrt ‖p‖ / w p) := by rw [div_eq_mul_inv]; ring
      _ ≤ Real.sqrt c.hbar * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (hWpos p)).mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)))
        (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  change ‖stationWardDown (ampLp z)‖ ≤ _
  rw [hDown z hz, ampLp_norm (hWeighted z hz)]
  apply normAmp_le_of_annular_im_bound (hWeighted z hz)
    (mul_nonneg (mul_nonneg hM.le (Real.sqrt_nonneg _))
      (by rw [← ampLp_norm hf.1]; exact norm_nonneg _))
  intro u hu
  let v := weightedAmp u wInv
  have hv : Annular v := by
    apply annular_weight_away hu
    intro m p hp
    exact ((contDiffAt_const.add (contDiffAt_norm ℝ hp)).sqrt
      (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg p)).ne').inv (hWpos p).ne'
  obtain ⟨hvDomain, hInvDomain, hGraph⟩ := bound v hv
  have hCancel : stationWardUp (ampLp v) = ampLp u := by
    apply frameRep_ext
    filter_upwards [stationWardUp_apply hvDomain, frameRep_ampLp hv.1, frameRep_ampLp hu.1]
      with p hWeight hV hU
    rw [hU]
    funext j
    change stationWardUp (ampLp v) p j = _
    have hV' : ampLp v p j = (w p)⁻¹ • u p j := congrFun hV j
    rw [hWeight, PiLp.smul_apply, hV', smul_inv_smul₀ (hWpos p).ne']
  have hInv : Amplitude (F.inverse v) := mapValid F.continuous.2 hv.1
  have hPair : |(pairAmp (weightedAmp z wInv) u).im| =
      |(⟪stationWardDown (ampLp e),stationWardUp (ampLp (F.inverse v))⟫_ℂ).im| := by
    rw [weighted_amp_pair wInv z u]
    change |(pairAmp z v).im| = _
    rw [← pair_conj v z, Complex.conj_im, abs_neg]
    change |(pairAmp v (F.direct e)).im| = _
    rw [← inversePairIm F hv.1 he, ← pair_conj e (F.inverse v), Complex.conj_im, abs_neg,
      ← ampLp_inner he hInv, StationWardDomain.right hInvDomain (ampLp e)]
  rw [hPair]
  calc
    _ ≤ ‖⟪stationWardDown (ampLp e),stationWardUp (ampLp (F.inverse v))⟫_ℂ‖ :=
      Complex.abs_im_le_norm _
    _ ≤ ‖stationWardDown (ampLp e)‖ * ‖stationWardUp (ampLp (F.inverse v))‖ :=
      norm_inner_le_norm _ _
    _ ≤ (Real.sqrt c.hbar * normAmp f) * (M * normAmp u) :=
      mul_le_mul hEnergy (by simpa only [hCancel, ampLp_norm hu.1] using hGraph) (norm_nonneg _)
        (by rw [← ampLp_norm hf.1]; positivity)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
