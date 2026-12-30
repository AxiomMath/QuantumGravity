import QG.Scalar.Fields.Flight.Time.FlightFrameRestore
import QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameExponential

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Binding.PressureFillingGateCovariance

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 300000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Out" => amplitudeSpace →L[ℂ] (Component → FourierLp)
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open private frameExponential_rotation frameExponential_rotationExists
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameExponential
open private rotate_ae from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow
open private normAmp_weighted_le from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_rotate_amplitude (R : Rot) :
    ∃ P : FrameOp, (∀ u : amplitudeSpace, frameRep (P u).val =ᵐ[volume]
      QG.Scalar.Laboratory.facePastRotateAmp R (frameRep u.val)) ∧
      (∀ u, ‖P u‖ = ‖u‖) ∧ ∀ a : ℂ, ∀ u, P (a • u) = a • P u := by
  obtain ⟨P, hP⟩ := frameExponential_rotation R
  refine ⟨P, hP, ?_, ?_⟩
  · intro u
    obtain ⟨z, hz, hNorm⟩ := frameExponential_rotationExists R u
    have hEq : P u = z := Subtype.ext (frameRep_ext ((hP u).trans hz.symm))
    exact (congrArg norm hEq).trans hNorm
  · intro a u
    have hSmul (f : Amp) : QG.Scalar.Laboratory.facePastRotateAmp R (a • f) = a • QG.Scalar.Laboratory.facePastRotateAmp R f := by
      funext k
      simp only [QG.Scalar.Laboratory.facePastRotateAmp, Pi.smul_apply, Matrix.mulVec_smul]
    apply Subtype.ext
    apply frameRep_ext
    refine (hP (a • u)).trans ((rotate_ae R (frameRep_smul a u.val)).trans ?_)
    rw [hSmul]
    exact ((hP u).symm.const_smul a).trans (frameRep_smul a (P u).val).symm

theorem flight_frame_rotate_restore (c : Constants) (l : ℝ) (R : Rot)
    {u v : amplitudeSpace}
    (he : frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (frameRep u.val)) :
    flightFrameRestore c l v =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp R (flightFrameRestore c l u) := by
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hPull (k : Space3) : R.symm k ∈ S ↔ k ∈ S := by
    change (1 ≤ ‖R.symm k‖ ∧ ‖R.symm k‖ ≤ l^4) ↔ (1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4)
    rw [R.symm.norm_map]
  filter_upwards [he] with k hk
  change frameRep v.val k = (componentRotation R).mulVec (frameRep u.val (R.symm k)) at hk
  change Real.sqrt (c.hbar * ‖k‖) • S.indicator (frameRep v.val) k =
    (componentRotation R).mulVec
      (Real.sqrt (c.hbar * ‖R.symm k‖) • S.indicator (frameRep u.val) (R.symm k))
  rw [R.symm.norm_map]
  by_cases hS : k ∈ S
  · rw [indicator_of_mem hS, indicator_of_mem ((hPull k).mpr hS), hk, Matrix.mulVec_smul]
  · have hn : R.symm k ∉ S := mt (hPull k).mp hS
    simp only [indicator_of_notMem hS, indicator_of_notMem hn, smul_zero, Matrix.mulVec_zero]

theorem flight_frame_unrestore (c : Constants) {U : Out}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    {l : ℝ} (hl : 2 ≤ l) {u v : amplitudeSpace}
    (h : ∀ i, flightFrameBandCut l (U (u-v) i) = U (u-v) i) :
    ‖u-v‖ ≤ (Real.sqrt c.hbar)⁻¹ * normAmp (flightFrameRestore c l u - flightFrameRestore c l v) := by
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let f : Amp := frameRep (u - v).val
  let D : Amp := flightFrameRestore c l u - flightFrameRestore c l v
  let T (k : Space3) : ℝ := Real.sqrt (c.hbar * ‖k‖)
  let W : Space3 → ℝ := S.indicator fun k => (T k)⁻¹
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hW : Measurable W := by
    apply Measurable.indicator _ hS
    dsimp only [T]
    fun_prop
  have hNonneg : 0 ≤ (Real.sqrt c.hbar)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hBound (k : Space3) : |W k| ≤ (Real.sqrt c.hbar)⁻¹ := by
    by_cases hk : k ∈ S
    · rw [show W k = (T k)⁻¹ from indicator_of_mem hk _,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.2 c.quantum)
        (Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hk.1))
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hNonneg
  have hOutside (i : Component) : ∀ᵐ k ∂volume, k ∉ S → f k i = 0 := by
    have hCut := flight_frame_band_cut hl (U (u - v) i)
    rw [h i] at hCut
    filter_upwards [hCut, hU (u - v) i] with k hc hu
    intro hk
    change U (u - v) i k = S.indicator (⇑(U (u - v) i)) k at hc
    exact hu.symm.trans (hc.trans (indicator_of_notMem hk _))
  have hRepSub : f =ᵐ[volume] frameRep u.val - frameRep v.val := by
    filter_upwards [Lp.coeFn_sub u.val v.val] with k hk
    exact congrArg WithLp.ofLp hk
  have hRecovery : f =ᵐ[volume] weightedAmp D W := by
    filter_upwards [ae_all_iff.mpr hOutside, hRepSub] with k hOff hSub
    change f k = W k • D k
    by_cases hk : k ∈ S
    · have hDk : D k = T k • f k := by
        change T k • S.indicator (frameRep u.val) k -
          T k • S.indicator (frameRep v.val) k = T k • f k
        rw [indicator_of_mem hk, indicator_of_mem hk, ← smul_sub]
        exact congrArg (T k • ·) hSub.symm
      have hT : 0 < T k := Real.sqrt_pos.2 (mul_pos c.quantum (zero_lt_one.trans_le hk.1))
      have hWk : W k = (T k)⁻¹ := indicator_of_mem hk (fun z => (T z)⁻¹)
      calc
        f k = (T k)⁻¹ • (T k • f k) := by
          rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
        _ = W k • D k :=
          congrArg₂ (fun a : ℝ => fun b : Fibre => a • b)
            hWk.symm hDk.symm
    · rw [show W k = 0 from indicator_of_notMem hk _, zero_smul]
      exact funext fun i => hOff i hk
  have hSmooth := (flight_frame_restore c ((by norm_num : (1 : ℝ) ≤ 2).trans hl)).1
  have hD : Amplitude D :=
    amplitude_sub (amplitude_norm_of_X (hSmooth u 2)).1 (amplitude_norm_of_X (hSmooth v 2)).1
  obtain ⟨hf, hPoint⟩ := flight_frame_rep (u - v)
  calc
    ‖u-v‖ = normAmp f := ((ampLp_norm hf).symm.trans (congrArg norm (congrArg Subtype.val hPoint))).symm
    _ = normAmp (weightedAmp D W) := Geometry.DifferenceProof.normCongr hRecovery
    _ ≤ (Real.sqrt c.hbar)⁻¹ * normAmp D := normAmp_weighted_le hD hW hNonneg hBound

end QG.Scalar.Fields
