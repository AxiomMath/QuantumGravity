import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWidths
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFirstError
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationUnitContinuity
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedContinuity

/-! `sp:I:qu:cal-convergence`. The same width threshold works as the stage increases. Both
derivatives are equicontinuous on bounded sets, so dense centres suffice, including
sequences tending to zero. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)

theorem orbit_first_error_lipschitz (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hl : 0 < ℓ) (x y : E),
      ‖orbitFirstError c j hl x - orbitFirstError c j hl y‖ ≤
        K * (‖x‖+‖y‖) * ‖x-y‖ := by
  obtain ⟨C,hC,h⟩ := orbit_unit_equicontinuous c
  obtain ⟨D,hD,hP⟩ := orbit_projected_equicontinuous c
  refine ⟨C+D,by positivity,fun j _ hl x y => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Real.norm_eq_abs,sub_apply,orbit_first_error_apply,orbit_first_error_apply,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (h j hl x y v) (hP j x y v)).trans_eq (by ring))

set_option backward.isDefEq.respectTransparency false in
theorem OrbitWidths.limit {w : ℕ → ℝ} {hw : ∀ j, 0 < w j} {c : Constants}
    (h : OrbitWidths c hw) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {X : ℕ → E} {x : E} (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun n => ‖orbitFirstError c (j n) (hw (j n)) (X n)‖) atTop (𝓝 0) := by
  obtain ⟨u,hu,hU⟩ := h
  let F (n : ℕ) := orbitFirstError c (j n) (hw (j n))
  have hD (k : ℕ) : Tendsto (fun n => ‖F n (u k)‖) atTop (𝓝 0) := by
    by_cases hk : u k = 0
    · have he (n : ℕ) : F n (u k) = 0 := by
        ext v
        unfold F
        rw [hk,orbit_first_error_apply,orbit_unit_fderiv_zero,
          orbit_projected_slot_zero,mul_zero,sub_zero,zero_apply]
      exact (tendsto_const_nhds (x := (0:ℝ))).congr fun n => by
        rw [he,ContinuousLinearMap.opNorm_zero]
    have hU₀ : ∀ᶠ n in atTop, orbitCovered (j n) (u k) :=
      orbit_clip_eventually_cancelled hj tendsto_const_nhds hk
    have hT : Tendsto (fun n => ((j n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
        (fun _ => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hj))
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg (F n (u k))) ?_ hT
    filter_upwards [hj.eventually_ge_atTop k,hU₀] with n hn hc
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    rw [Real.norm_eq_abs]
    exact hU _ k hn hc v hv.le
  obtain ⟨C,_,hC⟩ := orbit_first_error_lipschitz c
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₀ : C * (‖x‖ + ‖x‖) * ‖x-x‖ < ε/2 := by simpa using half_pos hε
  obtain ⟨k,hk⟩ := hu.exists_mem_open
    (isOpen_lt (show Continuous (fun y => C * (‖x‖+‖y‖) * ‖x-y‖) by fun_prop)
      (continuous_const (y := ε/2))) ⟨x,h₀⟩
  have hNear := ((hX.norm.add_const ‖u k‖).const_mul C).mul (hX.sub_const (u k)).norm
  filter_upwards [hNear.eventually_lt_const hk,(hD k).eventually_lt_const (half_pos hε)] with n hn hSmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg (F n (X n)))]
  exact (norm_le_norm_sub_add _ (F n (u k))).trans_lt
    ((add_lt_add ((hC _ _ _ _).trans_lt hn) hSmall).trans_eq (add_halves _))

end QG.Scalar.Dynamics.Einstein
