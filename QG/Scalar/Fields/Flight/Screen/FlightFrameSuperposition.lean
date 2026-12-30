import QG.Scalar.Fields.Flight.Screen.FlightFrameEigen
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

/-! Quantitative reconstruction of the ordinary packet from its two quadratures. -/

noncomputable section

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol (ordinaryPacket)
open private amplitude_ordinaryPacket from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol

set_option autoImplicit false
set_option maxHeartbeats 800000

attribute [local instance] flightFrameTopology

theorem flight_frame_superposition {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {A : amplitudeSpace →L[ℝ] amplitudeSpace} {lam E : ℝ},
      0 < lam → ‖A‖ ≤ M → |(-(1/2:ℝ) * Real.log lam)| ≤ M →
    ∀ {z : Amp} (hz : Amplitude z),
      let u := amplitudePoint hz
      let v := amplitudePoint (mate_valid hz)
      let r := -(1/2:ℝ) * Real.log lam
      ‖A u - r • v‖ ≤ E → ‖A v - r • u‖ ≤ E →
    ∀ {y : Amp} (hy : Amplitude y),
      amplitudePoint hy = NormedSpace.exp (-A) u →
      normAmp (y - ordinaryPacket lam z) ≤ C * E := by

  obtain ⟨K, hK, heigen⟩ := flight_frame_eigen hM
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  refine ⟨2 * K, by linarith, ?_⟩
  intro A lam E hlam hA hr z hz u v r hu hv y hy hyEq
  let P := u + v
  let Q := u - v
  let T := NormedSpace.exp (-A)
  have hA' : ‖-A‖ ≤ M := by simpa only [ContinuousLinearMap.opNorm_neg] using hA
  have hr' : |-r| ≤ M := by simpa only [abs_neg, r] using hr
  have hPlus : ‖(-A) P - (-r) • P‖ ≤ E + E := by
    have he : (-A) P - (-r) • P = -(A u - r • v) - (A v - r • u) := by
      simp only [P, neg_apply, map_add, neg_smul, smul_add]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hu hv)
  have hMinus : ‖(-A) Q - r • Q‖ ≤ E + E := by
    have he : (-A) Q - r • Q = -(A u - r • v) + (A v - r • u) := by
      simp only [Q, neg_apply, map_sub, smul_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add hu hv)
  let s := Real.sqrt lam
  have hs : Real.exp (-r) = s := by
    dsimp only [r, s]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlam]
    congr 1
    ring
  have hsInv : Real.exp r = s⁻¹ := by rw [← hs, Real.exp_neg, inv_inv]
  have hP : ‖T P - s • P‖ ≤ K * (E + E) := by
    simp only [T, ← hs]
    exact (heigen (-A) (-r) hA' hr' P).trans (mul_le_mul_of_nonneg_left hPlus hK₀)
  have hQ : ‖T Q - s⁻¹ • Q‖ ≤ K * (E + E) := by
    simp only [T, ← hsInv]
    exact (heigen (-A) r hA' hr Q).trans (mul_le_mul_of_nonneg_left hMinus hK₀)
  have hOrd := amplitude_ordinaryPacket lam hz
  have hPacket : amplitudePoint hOrd = (1 / 2 : ℝ) • (s • P + s⁻¹ • Q) := by
    apply Subtype.ext
    let a := (s + s⁻¹) / 2
    let b := (s - s⁻¹) / 2
    change ampLp ((a : ℂ) • z + (b : ℂ) • realMate z) =
      (1 / 2 : ℝ) • (s • (ampLp z + ampLp (realMate z)) + s⁻¹ • (ampLp z - ampLp (realMate z)))
    rw [ampLp_add (amplitude_smul (a : ℂ) hz) (amplitude_smul (b : ℂ) (mate_valid hz)),
      ampLp_smul (a : ℂ) hz, ampLp_smul (b : ℂ) (mate_valid hz),
      Complex.coe_smul, Complex.coe_smul]
    dsimp only [a, b]
    module
  have hReadout : normAmp (y - ordinaryPacket lam z) =
      ‖amplitudePoint hy - amplitudePoint hOrd‖ := by
    change _ = ‖ampLp y - ampLp (ordinaryPacket lam z)‖
    rw [← ampLp_sub hy hOrd, ampLp_norm (amplitude_sub hy hOrd)]
  have hRecombine : T u - (1 / 2 : ℝ) • (s • P + s⁻¹ • Q) =
      (1 / 2 : ℝ) • ((T P - s • P) + (T Q - s⁻¹ • Q)) := by
    simp only [P, Q, map_add, map_sub]
    module
  rw [hReadout, hyEq, hPacket]
  change ‖T u - (1 / 2 : ℝ) • (s • P + s⁻¹ • Q)‖ ≤ _
  rw [hRecombine, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * (K * (E + E) + K * (E + E)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hP hQ)) (by norm_num)
    _ = _ := by ring

end QG.Scalar.Fields
