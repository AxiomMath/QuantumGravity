import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading
import QG.Scalar.Fields.Flight.Columns.FlightFrameFreeze
import QG.Scalar.Fields.Flight.Screen.FlightFrameSuperposition

/-! The actual initial physical inverse on localized tensor packets. -/

noncomputable section

open Metric Set MeasureTheory Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open private frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private amplitude_ordinaryPacket from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol (ordinaryPacket)

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

attribute [local instance] flightFrameTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

/-- The constant works before the predicted member, centre and complex
phase. The ordinary real slots use precisely the fourth power of the
selected seed's conformal factor at the launch point. -/
theorem flight_frame_readout (B : SeedBox e hχ b τ center) {D : ℝ} (hD : 0 ≤ D) :
    ∃ L ≥ (1:ℝ), ∀ {θ : Param} {A : FrameOp}, FlightFrameSlice B θ D A →
      ∀ {y : Space3} {z : Amp} {H : ℝ}, y ≠ 0 → ∀ hz : Amplitude z, 0 ≤ H →
      FlightFrameLocalized y H z →
      ∀ (u : amplitudeSpace) {f : Amp} (hf : Amplitude f),
        amplitudePoint hf = NormedSpace.exp (-A) u →
        normAmp (f - ordinaryPacket ((B.A θ).ψ (0,‖y‖)^4) z) ≤ L*(‖u - amplitudePoint hz‖ + H) := by
  let M := ‖radialAngularFactor‖ * D
  obtain ⟨K,hK,hWeight⟩ := flight_frame_modulus B.spans.1 hD
  obtain ⟨C,hC,hPacket⟩ := flight_frame_superposition (hK.trans (le_max_right M K))
  let J := C * (Real.sqrt (Fintype.card Component) * K)
  let L := max (Real.exp M) J
  have hM := mul_nonneg (norm_nonneg radialAngularFactor) hD
  refine ⟨L,(Real.one_le_exp hM).trans (le_max_left ..),?_⟩
  intro θ A hSlice y z H hy hz hH hLoc u f hf he
  obtain ⟨hFloor,_,hADM,d,hd,hPhys,hGraph,hA,_⟩ := hSlice
  obtain ⟨A',hA',_,hFactor⟩ := flight_frame_compression B.spans.1.le hD d
    (fun a => (hd a).1) (fun a => (hd a).2) hGraph
  have hEq : A' = A := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hA' v,hA v] with k ha hb
    exact ha.trans hb.symm
  rw [hEq] at hFactor
  let lam := (B.A θ).ψ (0,‖y‖)^4
  have hLam : 0 < lam := (zero_lt_one.trans_le (hFloor y)).trans_eq (hADM y hy)
  have hRead (i j : Axis) :
      radialAngularInverse (d (tt i j)) y = ((-(1/2:ℝ) * Real.log lam : ℝ) : ℂ) := by
    rw [hPhys,hADM y hy]
    rfl
  have hBound (i j : Axis) (x : Space3) := hWeight (hd (tt i j)).2
    (hGraph (tt i j) 1 (by decide)).1 (hGraph (tt i j) 1 (by decide)).2 x y
  have hK₀ := zero_le_one.trans hK
  have hr : |-(1/2:ℝ) * Real.log lam| ≤ max M K := by
    have h := (hBound 0 0 y).1
    rw [hRead,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (le_max_right ..)
  have hLoss (i j : Axis) (x : Space3) :
      ‖radialAngularInverse (d (tt i j)) x - ((-(1/2:ℝ) * Real.log lam : ℝ) : ℂ)‖ ≤
        K * min 1 ‖x-y‖ := by
    rw [← hRead i j]
    exact (hBound i j x).2
  obtain ⟨hP,hQ⟩ := flight_frame_freeze hK₀ hH hd hLoss hA hz hLoc
  let U := NormedSpace.exp (-A)
  obtain ⟨v,hv,hev⟩ := point_repr (U (amplitudePoint hz))
  have hN : ‖A‖ ≤ M := hFactor.2.1
  have hApprox := hPacket hLam (hN.trans (le_max_left M K)) hr hz hP hQ hv hev
  have hLip : ‖U‖ ≤ L := by
    refine (frameExponential_norm (by exact ContinuousLinearMap.norm_id_le) (-A)).trans ?_
    rw [ContinuousLinearMap.opNorm_neg]
    exact (Real.exp_le_exp.mpr hN).trans (le_max_left ..)
  have hDiff : normAmp (f-v) ≤ L * ‖u-amplitudePoint hz‖ := by
    rw [← ampLp_norm (amplitude_sub hf hv),ampLp_sub hf hv]
    change ‖amplitudePoint hf - amplitudePoint hv‖ ≤ _
    rw [he,hev,← map_sub]
    exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg _))
  have hOrd := amplitude_ordinaryPacket lam hz
  have hTri : normAmp (f - ordinaryPacket lam z) ≤ normAmp (f-v) + normAmp (v-ordinaryPacket lam z) := by
    rw [← ampLp_norm (amplitude_sub hf hOrd),← ampLp_norm (amplitude_sub hf hv),
      ← ampLp_norm (amplitude_sub hv hOrd),ampLp_sub hf hOrd,ampLp_sub hf hv,ampLp_sub hv hOrd]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [mul_add]
  refine hTri.trans (add_le_add hDiff (hApprox.trans ?_))
  rw [← mul_assoc _ K H,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ J) hH

end QG.Scalar.Fields
