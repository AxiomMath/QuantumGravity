import QG.Scalar.Fields.Flight.Optics.FlightProbeDense
import QG.Scalar.Fields.Flight.Optics.FlightShellTest
import QG.Scalar.Fields.Flight.Optics.FlightWavePair

/-! Polarize the real incident frame *before* complexifying a test.
These two limits are determined by the physical Ward variations,
also when multiplication by i does not preserve the label core. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

def flightWaveProbe (c : Constants) (T : Tangent) (r : Label → ℂ) (v : FaceOneBody) : ℝ :=
  limUnder (comap (stationWaveTest c T) (𝓝 v)) (fun w => (r w).re) -
  limUnder (comap (stationWaveTest c T) (𝓝 (Complex.I • v))) (fun w => (r w).im)

variable {c : Constants} {T : Tangent} {r : Label → ℂ} {U Z : FaceOneBody}

theorem FlightWavePair.limit (h : FlightWavePair c T r U Z) (v : FaceOneBody) :
    let f := comap (stationWaveTest c T) (𝓝 v)
    Tendsto (fun w => (r w).re) f (𝓝 (2 * (⟪v,U⟫_ℂ).im)) ∧
    Tendsto (fun w => (r w).im) f (𝓝 (2 * (⟪v,Z⟫_ℂ).im)) := by
  intro f
  have hd : Tendsto (stationWaveTest c T) f (𝓝 v) := tendsto_comap
  have ht (u : FaceOneBody) :
      Tendsto (fun w => 2 * (⟪stationWaveTest c T w,u⟫_ℂ).im) f (𝓝 (2 * (⟪v,u⟫_ℂ).im)) :=
    ((Complex.continuous_im.tendsto _).comp (hd.inner (𝕜 := ℂ) tendsto_const_nhds)).const_mul _
  exact ⟨(ht U).congr (fun w => (h w).1),(ht Z).congr (fun w => (h w).2)⟩

theorem FlightWavePair.probe (h : FlightWavePair c T r U Z) (v : FaceOneBody) :
    flightWaveProbe c T r v = 2 * (⟪v,U + Complex.I • Z⟫_ℂ).im := by
  have hDense (u : FaceOneBody) : (comap (stationWaveTest c T) (𝓝 u)).NeBot :=
    comap_neBot_iff_frequently.mpr (mem_closure_iff_frequently.mp (flight_probe_dense c T u))
  let _ := hDense v
  let _ := hDense (Complex.I • v)
  rw [flightWaveProbe,(h.limit v).1.limUnder_eq,(h.limit (Complex.I • v)).2.limUnder_eq,
    inner_add_right,inner_smul_right v Z Complex.I,inner_smul_left v Z Complex.I,
    Complex.conj_I,neg_mul,Complex.neg_im,
    Complex.add_im,Complex.I_mul_im]
  ring

theorem FlightWavePair.bound {M : ℝ} (h : FlightWavePair c T r U Z) (hM : 0 ≤ M) :
    ‖U + Complex.I • Z‖ ≤ M ↔ ∀ v, |flightWaveProbe c T r v| ≤ 2 * (M * ‖v‖) := by
  let y := U + Complex.I • Z
  have hp (v : FaceOneBody) : |flightWaveProbe c T r v| = 2 * |(⟪v,y⟫_ℂ).im| := by
    rw [h.probe,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor
  · intro hY v
    rw [hp]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) v y).trans ((mul_le_mul_of_nonneg_left hY (norm_nonneg _)).trans_eq
        (mul_comm _ _)))) (by norm_num)
  intro hAll
  have hi := hAll (Complex.I • y)
  rw [hp,inner_smul_left y y Complex.I,Complex.conj_I,neg_mul,Complex.neg_im,Complex.I_mul_im,
    ← RCLike.re_to_complex,← norm_sq_eq_re_inner (𝕜 := ℂ),abs_neg,abs_of_nonneg (sq_nonneg _),
    norm_smul,Complex.norm_I,one_mul] at hi
  by_cases h0 : ‖y‖ = 0
  · exact h0.trans_le hM
  have hy : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  exact le_of_mul_le_mul_right (by change ‖y‖ * ‖y‖ ≤ M * ‖y‖; nlinarith only [hi]) hy

theorem FlightWavePair.shell (h : FlightWavePair c T r U Z) {M : ℝ} (hM : 0 ≤ M)
    (b H : ℝ) :
    ‖stationWaveProjection b H (U + Complex.I • Z).val‖ ≤ M ↔
      ∀ v : FaceOneBody, stationWaveProjection b H v.val = v.val →
        |flightWaveProbe c T r v| ≤ 2 * (M * ‖v‖) := by
  rw [flight_shell_test hM]
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [h.probe,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]

end QG.Scalar.Fields
