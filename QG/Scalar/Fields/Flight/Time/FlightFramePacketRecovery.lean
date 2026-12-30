import QG.Scalar.Fields.Flight.Columns.FlightFrameWeak
import QG.Scalar.Fields.Flight.Screen.FlightFrameCutGraph

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_packet_recovery {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    ∃ δ > (0:ℝ), ∃ C ≥ (1:ℝ),
      ∀ {y : Amp}, inBall G.radius y → SmoothEnergy y → xNorm 4 y ≤ δ →
      ∀ (r : ℕ) {l L : ℝ}, 2 ≤ l → 0 ≤ L → ∀ {v w : amplitudeSpace}, ‖v‖ ≤ L → ‖w‖ ≤ L*l^2 →
      FlightFrameWeak c y (B.lift y) (flightFrameRestore c l v) (flightFrameRestore c l w)
        (L*(l⁻¹)^(2*r+20)) →
      normAmp (flightFrameRestore c l w -
        vectorField (G.linearization y (flightFrameRestore c l v))) ≤ C * L * (l⁻¹)^r := by
  obtain ⟨δ,hδ,C,hC,recover⟩ := flight_frame_physical_recovery G
  let D := 16 * Real.sqrt c.hbar
  let J := max 1 (2 * D)
  let K := C * J
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 1 ≤ J := le_max_left _ _
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC hJ
  refine ⟨δ,hδ,K,hK,?_⟩
  intro y hy hs hSmall r l L hl hL v w hv hw hWeak
  have hl₁ : 1 ≤ l := le_trans (by norm_num) hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have graph (u : amplitudeSpace) :
      xNorm 4 (flightFrameRestore c l u) ≤ D * l^18 * ‖u‖ := by
    obtain ⟨hu,he⟩ := flight_frame_rep u
    have hNorm : normAmp (frameRep u.val) = ‖u‖ :=
      (ampLp_norm hu).symm.trans (congrArg norm (congrArg Subtype.val he))
    simpa only [flightFrameRestore, hNorm, D] using flight_frame_cut_graph c hl₁ hu
  have hWeight : 0 ≤ D * l^18 := mul_nonneg hD (pow_nonneg hl₀.le _)
  have hv' : ‖v‖ ≤ L*l^2 := hv.trans (le_mul_of_one_le_right hL (one_le_pow₀ hl₁))
  have hGraph : xNorm 4 (flightFrameRestore c l w) + xNorm 4 (flightFrameRestore c l v) ≤
      J * L * l^20 := by
    calc
      _ ≤ (D*l^18)*(L*l^2) + (D*l^18)*(L*l^2) :=
        add_le_add ((graph w).trans (mul_le_mul_of_nonneg_left hw hWeight))
          ((graph v).trans (mul_le_mul_of_nonneg_left hv' hWeight))
      _ = (2*D) * L * l^20 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 (2*D)) hL) (pow_nonneg hl₀.le _)
  have hSmooth := (flight_frame_restore c hl₁).1
  have hGap (k : Space3) (hk : ‖k‖ < 1) : flightFrameRestore c l w k = 0 := by
    have hOut : k ∉ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4} := fun h => hk.not_ge h.1
    simp only [flightFrameRestore, toEnergy, weightedAmp, indicator_of_notMem hOut, smul_zero]
  obtain ⟨a,hAux,hFree⟩ := hWeak
  have hResidual : 0 ≤ L * (l⁻¹)^(2*r+20) :=
    mul_nonneg hL (pow_nonneg (inv_nonneg.mpr hl₀.le) _)
  have hBound := recover hy hs hSmall (hSmooth v) (hSmooth w) hGap a hResidual hAux hFree
  have hCancel : (l⁻¹)^20 * l^20 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hl₀.ne', one_pow]
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (zero_le_one.trans hK) hL) (by positivity))
  calc
    _ ≤ C * (L * (l⁻¹)^(2*r+20)) * (J * L * l^20) :=
      hBound.trans (mul_le_mul_of_nonneg_left hGraph (mul_nonneg (zero_le_one.trans hC) hResidual))
    _ = K * L^2 * ((l⁻¹)^r)^2 := by
      calc
        _ = K * L^2 * ((l⁻¹)^r)^2 * ((l⁻¹)^20 * l^20) := by
          dsimp only [K]
          rw [pow_add, mul_comm 2 r, pow_mul]
          ring
        _ = _ := by rw [hCancel, mul_one]
    _ ≤ K^2 * L^2 * ((l⁻¹)^r)^2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by decide)) (sq_nonneg _)) (sq_nonneg _)
    _ = (K * L * (l⁻¹)^r)^2 := by ring

end QG.Scalar.Fields
