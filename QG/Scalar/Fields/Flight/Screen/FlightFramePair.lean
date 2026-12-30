import QG.Scalar.Fields.Flight.Corrections.FlightFrameCut
import QG.Scalar.Fields.Flight.Screen.FlightFrameWings
import QG.Scalar.Fields.Flight.Screen.FlightFrameLower
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

/-! The normalized launch and its quarter turn use the same real inverse. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations QG.Scalar.Laboratory.PilotGrazingFrozenSymbol
open Geometry.DifferenceProof (mapValid)
open private normAmp_complex_smul from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem frame_pair_unit {z : Amp} (hz : Amplitude z) (h : normAmp z = 1)
    (T : Tangent) :
    (pairAmp (T.inverse z) (T.inverse (Complex.I • z))).im = 1 := by
  have he := (tangentInv T).symplectic _ _ hz (amplitude_smul Complex.I hz)
  rw [pair_smul_right,pair_norm_sq hz,h] at he
  exact he.trans (by simp)

private theorem frame_pair_phase {z : Amp} (hz : Amplitude z) {a : ℂ} (ha : ‖a‖ = 1)
    (w : Space3 → ℝ) (hw : Amplitude (weightedAmp z w)) :
    Amplitude (weightedAmp (a • z) w) ∧
      normAmp (weightedAmp (a • z) w) = normAmp (weightedAmp z w) ∧
      normAmp (a • z) = normAmp z := by
  have he : weightedAmp (a • z) w = a • weightedAmp z w := by
    funext k
    exact smul_comm (w k) a (z k)
  rw [he,normAmp_complex_smul hw,normAmp_complex_smul hz,ha,one_mul,one_mul]
  exact ⟨amplitude_smul a hw,rfl,rfl⟩

/-- The phases are taken before the inverse. Pairing the two physical
launches recovers one with a uniform error of order l⁻¹⁶. -/
theorem flight_frame_pair (c : Constants) {b R P : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hP : 1 ≤ P) :
    ∃ D ≥ (1:ℝ), ∃ E ≥ (0:ℝ), ∃ H ≥ (1:ℝ), ∀ {l : ℝ} {T : Tangent} {z : Amp} {p : Space3},
      1 ≤ l → StationWaveFrame b R T → StationWaveFrame b R (tangentInv T) →
      ‖p‖ = 1 → SmoothEnergy z → Amplitude z → normAmp z = 1 →
      (∀ a, (∫ k, ((1+‖k‖/l^2)^8 * ‖z k a‖)^2) ≤ P^2) →
      (∀ a, (∫ k in {k : Space3 | 1/2*l^2 ≤ ‖k-l^2 • p‖}, ‖z k a‖^2) ≤ (P*(l⁻¹)^16)^2) →
      FlightFrameLaunch c T l R D z ∧
      FlightFrameLaunch c T l R D (Complex.I • z) ∧
      normAmp (weightedAmp z (fun k => (1+b*‖k‖)⁻¹)) ≤ H*(l⁻¹)^2 ∧
      normAmp (weightedAmp (Complex.I • z) (fun k => (1+b*‖k‖)⁻¹)) ≤ H*(l⁻¹)^2 ∧
      let f := flightFrameSeed c T l z
      let g := flightFrameSeed c T l (Complex.I • z)
      |(pairAmp (toAmp c f) (toAmp c g)).im - 1| ≤ E*(l⁻¹)^16 := by
  obtain ⟨C,hC,hWings⟩ := flight_frame_wings hb
  obtain ⟨D,hD,hCut⟩ := flight_frame_cut c hb hR (one_le_mul_of_one_le_of_one_le hC hP)
  have hR₀ := zero_le_one.trans hR
  have hD₀ := zero_le_one.trans hD
  have hCP := one_le_mul_of_one_le_of_one_le hC hP
  refine ⟨D,hD,D*(R+D)+R*D,by positivity,2*(C*P),by linarith only [hCP],?_⟩
  intro l T z p hl hT hI hp hs hz hUnit hMoment hTail
  obtain ⟨hv,hv',hw,hw'⟩ := hWings hl hP hp hs hUnit hMoment hTail
  have hf := hCut hl hT hI hz hUnit hv hv' hw'
  obtain ⟨hvI,he,hIz⟩ := frame_pair_phase hz Complex.norm_I _ hv
  have hNeg := (frame_pair_phase hz Complex.norm_I _ hw).2.1.trans_le hw'
  have hzI := amplitude_smul Complex.I hz
  have hg := hCut hl hT hI hzI (hIz.trans hUnit) hvI (he.trans_le hv') hNeg
  obtain ⟨hSmall,hLow⟩ := flight_frame_lower hb.le hl (zero_le_one.trans hCP)
    hz (hUnit.trans_le hCP) hw hw'
  have hLowI := (frame_pair_phase hz Complex.norm_I _ hSmall).2.1.trans_le hLow
  refine ⟨hf,hg,hLow,hLowI,?_⟩
  intro f g
  have hA := mapValid T.continuous.2 hz
  have hB := mapValid T.continuous.2 hzI
  have ha : normAmp (T.inverse z) ≤ R := by
    exact (hI.direct hz).trans_eq (by rw [hUnit,mul_one])
  have hb' : normAmp (T.inverse (Complex.I • z)) ≤ R := by
    exact (hI.direct hzI).trans_eq (by rw [hIz,hUnit,mul_one])
  let s := (l⁻¹)^16
  have hs₀ : 0 ≤ s := by dsimp only [s]; positivity
  have hs₁ : s ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hl))
    (inv_le_one_of_one_le₀ hl)
  have hBudget := mul_le_of_le_one_right hD₀ hs₁
  have hPrice := grazing_frozen_pair_error hf.1.2 hg.1.2 hA hB
    hf.2.2.2.2.2.2.1 hg.2.2.2.2.2.2.1
  rw [frame_pair_unit hz hUnit] at hPrice
  refine hPrice.trans ?_
  calc
    _ ≤ D*s*(R+D) + R*(D*s) := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hb' hBudget) (mul_nonneg hD₀ hs₀))
      (mul_le_mul_of_nonneg_right ha (mul_nonneg hD₀ hs₀))
    _ = (D*(R+D)+R*D)*s := by ring

end QG.Scalar.Fields
