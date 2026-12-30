import QG.Scalar.Fields.Flight.Screen.FlightFrameSlab
import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis
import QG.Scalar.Fields.Flight.Columns.FlightFrameNeighbour

/-! Uniform ordinary quadratures after moving the geometric inverse and
all the negative-order corrections across a projected packet. -/

noncomputable section

open Metric Set MeasureTheory Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations
open private frameExponential_norm from QG.Scalar.Fields.Flight.Screen.FlightFrameExponential
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private amplitude_ordinaryPacket from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol (ordinaryPacket)

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

theorem flight_frame_reading (B : SeedBox e hχ b τ center) {D V : ℝ} (hD : 0 ≤ D)
    (L : ℕ) (hV : 1 ≤ V) :
    ∃ C ≥ (1:ℝ), ∀ {θ : Param} {t R : ℝ} {A : FrameOp}, FlightFrameLogAt B θ t D A →
    ∀ {p : List (Factor)}, p.length ≤ L → (∀ q ∈ p, FlightFrameShift b V q) →
    ∀ {T : Tangent}, FlightFrameAt b R A p T →
    ∀ {y : Space3}, y ≠ 0 →
      let lam := (B.A θ).ψ (t,‖y‖)^4
      0 < lam ∧ Real.sqrt lam ≤ C ∧ (Real.sqrt lam)⁻¹ ≤ C ∧
      ∀ {z : Amp} {H δ : ℝ}, Amplitude z → 0 ≤ H → 0 ≤ δ → FlightFrameNear y H δ z →
      normAmp (T.inverse z - ordinaryPacket lam z) ≤
        C * (normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) + (δ+H)) := by
  let M := ‖radialAngularFactor‖ * D
  have hM := mul_nonneg (norm_nonneg radialAngularFactor) hD
  obtain ⟨K,hK,hWeight⟩ := flight_frame_modulus B.spans.1 hD
  obtain ⟨J,_,hAdjust⟩ := flight_frame_adjustment B.spans.1.le hV L
  obtain ⟨P,hP,hPacket⟩ := flight_frame_superposition (hK.trans (le_max_right M K))
  let N := Real.sqrt (Fintype.card Component)
  let Q := P * (N * (M + K))
  let C := max (Real.exp K) (max (Real.exp M * J) Q)
  have hK₀ := zero_le_one.trans hK
  have hP₀ := zero_le_one.trans hP
  have hExp : Real.exp K ≤ C := le_max_left ..
  have hC : Real.exp M * J ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hQ : Q ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,(Real.one_le_exp hK₀).trans hExp,?_⟩
  intro θ t R A hLog p hp hShift T hT y hy lam
  have hNorm : ‖A‖ ≤ M := (hLog.factor hD).1.2.1
  obtain ⟨hlam,d,hd,he,hGraph,hA,_⟩ := hLog
  have hLam : 0 < lam := hlam y hy
  let r := -(1/2:ℝ) * Real.log lam
  have hRead (i j : Axis) : radialAngularInverse (d (tt i j)) y = (r : ℂ) := he _ _ hy
  have hBound (i j : Axis) (x : Space3) := hWeight (hd (tt i j)).2
    (hGraph (tt i j) 1 (by decide)).1 (hGraph (tt i j) 1 (by decide)).2 x y
  have hr : |r| ≤ K := by
    have h := (hBound 0 0 y).1
    rwa [hRead,Complex.norm_real,Real.norm_eq_abs] at h
  have hs : Real.exp (-r) = Real.sqrt lam := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hLam]
    congr 1
    dsimp [r]
    ring
  have hi : Real.exp r = (Real.sqrt lam)⁻¹ := by rw [← hs,Real.exp_neg,inv_inv]
  refine ⟨hLam,hs.symm.le.trans ((Real.exp_le_exp.mpr ((neg_le_abs _).trans hr)).trans hExp),
    hi.symm.le.trans ((Real.exp_le_exp.mpr ((le_abs_self _).trans hr)).trans hExp),?_⟩
  intro z H δ hz hH hδ hNear
  have hLoss (i j : Axis) (x : Space3) :
      ‖radialAngularInverse (d (tt i j)) x - (r:ℂ)‖ ≤ K * min 1 ‖x-y‖ := by
    rw [← hRead i j]
    exact (hBound i j x).2
  have h₀ (a) : lpNorm (fun q => ‖d a q‖) 1 volume ≤ D := by
    simpa only [pow_zero,one_mul] using (hGraph a 0 (by decide)).2
  obtain ⟨hU,hW⟩ := flight_frame_neighbour hK₀ hH hD hδ hd h₀ hLoss hA hz hNear
  let E := NormedSpace.exp (-A)
  obtain ⟨v,hv,hev⟩ := point_repr (E (amplitudePoint hz))
  have hApprox := hPacket hLam (hNorm.trans (le_max_left M K)) (hr.trans (le_max_right M K))
    hz hU hW hv hev
  have hCost : normAmp (v - ordinaryPacket lam z) ≤ C * (δ+H) := by
    refine hApprox.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hQ (add_nonneg hδ hH)))
    change P * (N * ((M+|r|)*δ + K*H)) ≤ P * (N * (M+K)) * (δ+H)
    rw [mul_assoc P,mul_assoc N,mul_add (M+K)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hr) hδ)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) hH)) (Real.sqrt_nonneg _)) hP₀
  have hLip : ‖E‖ ≤ Real.exp M := by
    refine (frameExponential_norm (by exact ContinuousLinearMap.norm_id_le) (-A)).trans ?_
    rw [ContinuousLinearMap.opNorm_neg]
    exact Real.exp_le_exp.mpr hNorm
  obtain ⟨hf,hf'⟩ := (hT.2.2 hz).2
  have hDiff : normAmp (T.inverse z-v) ≤
      C * normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) := by
    rw [← ampLp_norm (amplitude_sub hf hv),ampLp_sub hf hv]
    change ‖amplitudePoint hf - amplitudePoint hv‖ ≤ _
    dsimp only [E] at hev
    rw [hf',hev,← map_sub]
    refine (E.le_opNorm _).trans
      ((mul_le_mul hLip (hAdjust p hp hShift hz) (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)
  have hOrd := amplitude_ordinaryPacket lam hz
  rw [mul_add]
  refine le_trans ?_ (add_le_add hDiff hCost)
  rw [← ampLp_norm (amplitude_sub hf hOrd),← ampLp_norm (amplitude_sub hf hv),
    ← ampLp_norm (amplitude_sub hv hOrd),ampLp_sub hf hOrd,ampLp_sub hf hv,ampLp_sub hv hOrd]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end QG.Scalar.Fields
