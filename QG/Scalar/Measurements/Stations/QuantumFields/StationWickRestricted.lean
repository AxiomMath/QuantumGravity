import QG.Scalar.Measurements.Stations.QuantumFields.StationWickLow
import QG.Scalar.Fields.Operators.Frequency

/-! The low projection on a difference of physical Wick polynomials. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

open private stationWickPull_energyMeasurable stationWickPull_energyEven from
  QG.Scalar.Measurements.Stations.QuantumFields.StationWickPull
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights

private theorem stationWickRestricted_idem (c : Constants) (T : ℝ) (x : realFrameSpace) :
    stationWickSupport_low c T (stationWickSupport_low c T x) = stationWickSupport_low c T x := by
  let high := faceHighBandWhite (stationWickPull_energyMeasurable c) (stationWickPull_energyEven c) T
  let E := {k : Space3 | T < c.hbar * ‖k‖}
  have hRep (u : realFrameSpace) : frameRep (high u) =ᵐ[volume] E.indicator (frameRep u) :=
    faceHighBandWhite_rep _ _ _ _
  have hZero : high (x - high x) = 0 := by
    apply Subtype.ext
    apply frameRep_ext
    filter_upwards [hRep (x - high x), frameRep_sub x (high x), hRep x, realFrame_rep_zero]
      with k h₁ h₂ h₃ h₄
    change _ = frameRep (0 : RealFrameAmbient) k
    rw [h₁, h₄]
    by_cases hk : k ∈ E
    · rw [indicator_of_mem hk, h₂, Pi.sub_apply, h₃, indicator_of_mem hk, sub_self]
      rfl
    · exact indicator_of_notMem hk _
  change x - high x - high (x - high x) = x - high x
  rw [hZero, sub_zero]

/-- On the white polynomial of a physical difference, every occurrence
of the incident shift may be projected to one fixed momentum band. -/
theorem stationWickRestricted_poly (c : Constants) {R : ℝ} (hR : 1 ≤ R) :
    ∃ M > (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 1 ≤ L) (x : realFrameSpace)
      (b : WhiteBasis) (n : ℕ) (a : Fin n → ℝ),
      let low := stationWickSupport_low c (M * (1 + Real.log (2 + 2 * L)) ^ 2)
      let U := stationWickPull_uncut A (zero_lt_one.trans_le hL)
      let V := stationWickPull_high A (zero_lt_one.trans_le hL) R
      ((U.form x).sub (V.form x)).poly b n a =
        ((U.form (low x)).sub (V.form (low x))).poly b n a := by
  obtain ⟨M,hM,h⟩ := stationWickSupport_low_trilinear c hR
  refine ⟨M,hM,?_⟩
  intro A L hL x b n a low U V
  let F := fun u v w => U.A u v w - V.A u v w
  have hF (u v w : realFrameSpace) : F u v w = F (low u) (low v) (low w) := h A hL u v w
  have hId (u : realFrameSpace) : low (low u) = low u := stationWickRestricted_idem c _ u
  have hB (u v : realFrameSpace) : F x u v = F (low x) u v := by
    rw [hF x, hF (low x) u v, hId]
  have hL' (u : realFrameSpace) : F x x u = F (low x) (low x) u := by
    rw [hF x, hF (low x) (low x) u, hId]
  have hPoly (y : realFrameSpace) : ((U.form y).sub (V.form y)).poly b n a =
      3 * F y (assemble b a) (assemble b a) + 3 * F y y (assemble b a) + F y y y -
        ∑ i : Fin n, 3 * F y (b i.val) (b i.val) := by
    rw [WickForm.poly_sub]
    simp only [WickForm.poly_eq, FaceWickCubic.form_B, FaceWickCubic.form_L, FaceWickCubic.form_r,
      F, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hPoly, hPoly, hB, hL', hF x x x]
  simp_rw [hB]

theorem stationWickRestricted_input (c : Constants) (T : ℝ) {f : Amp} (hf : Amplitude f) :
    ∃ z : FaceOneBody, ‖z‖ ≤ normAmp f ∧
      frameRep z =ᵐ[volume] {k : Space3 | c.hbar * ‖k‖ ≤ T}.indicator f := by
  let E := {k : Space3 | c.hbar * ‖k‖ ≤ T}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hg := amplitude_indicator hf hE
  refine ⟨faceOneBodyOfAmp _ hg, ?_, frameRep_ampLp hg⟩
  change ‖ampLp (E.indicator f)‖ ≤ _
  rw [ampLp_norm hg]
  apply normAmp_le_of_component_le hg hf
  intro k i
  by_cases hk : k ∈ E <;> simp [hk]

end QG.Scalar.Measurements.Stations
