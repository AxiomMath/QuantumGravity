import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTaperForm

/-! Limits and positivity of the two taper readings on the screen space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads
open private orbit_calibration_taper_bounds from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "E" => (screenSpace : Type)
local notation "P" => orbitTaperForm

theorem orbit_unit_band_eventually {p : Space3} (hp : p ≠ 0) :
    ∀ᶠ j : ℕ in atTop, p ∈ unitBand j := by
  have hPow : Tendsto (fun j : ℕ => (j : ℝ)^128) atTop atTop :=
    (tendsto_pow_atTop (by decide : (128 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hWidth : Tendsto width atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) hPow
    unfold width
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (j^128)
  have hNorm := norm_pos_iff.mpr hp
  filter_upwards [hWidth.eventually_ge_atTop (‖p‖⁻¹), hWidth.eventually_gt_atTop ‖p‖]
    with j hLow hUp
  exact ⟨(inv_anti₀ (inv_pos.mpr hNorm) hLow).trans_eq (inv_inv _), hUp⟩

theorem orbit_taper_diag_continuous (j : ℕ) (i : Fin 2) :
    Continuous (fun x : E => P j i x x) := by
  have h : ContDiff ℝ ∞ (fun x : E => P j i x x) := (P j i).contDiff.clm_apply contDiff_id
  exact h.continuous

theorem orbit_taper_global_eq (j : ℕ) (u v : E) : P j 1 u v = P 0 1 u v := by
  rw [orbitTaperForm_apply, orbitTaperForm_apply]
  rfl

private theorem taper_diag_integral (j : ℕ) (i : Fin 2) (x : E) :
    P j i x x = ∫ p : Space3, (orbitCalibrationTaper j i p)^2 * ScalarModel.sq (frameRep x) p := by
  rw [orbit_taper_form_diag, ← energy_annuli_density_norm _ (orbit_taper_valid j i (screen_valid x))]
  exact integral_congr_ae (ae_of_all _ fun p => sq_weightAmp p _ _)

private theorem taper_band_fixed_tendsto {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) (x : E) :
    Tendsto (fun n => P (j n) 0 x x) atTop (𝓝 (P 0 1 x x)) := by
  simp_rw [taper_diag_integral]
  let D := ScalarModel.sq (frameRep x)
  have hD : Integrable D := integrable_fibreNormSq (screen_valid x)
  refine tendsto_integral_of_dominated_convergence D (fun n => ?_) hD (fun n => ?_) ?_
  · have hI := integrable_fibreNormSq (orbit_taper_valid (j n) 0 (screen_valid x))
    exact (hI.congr (ae_of_all _ fun p => sq_weightAmp p _ _)).aestronglyMeasurable
  · exact ae_of_all _ fun p => by
      have hD₀ : 0 ≤ ScalarModel.sq (frameRep x) p := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hD₀)]
      exact mul_le_of_le_one_left hD₀
        (pow_le_one₀ (orbit_calibration_taper_bounds (j n) 0 p).1
          (orbit_calibration_taper_bounds (j n) 0 p).2)
  · filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [hj.eventually (orbit_unit_band_eventually hp)] with n hn
    change (min 1 (Real.sqrt ‖p‖)⁻¹)^2 * D p =
      ((unitBand (j n)).indicator (fun q => min 1 (Real.sqrt ‖q‖)⁻¹) p)^2 * D p
    rw [indicator_of_mem hn]

theorem orbit_taper_diag_difference (j : ℕ) (i : Fin 2) (y x : E) :
    |P j i y y - P j i x x| ≤ ‖y - x‖ * (‖y‖ + ‖x‖) := by
  have he : P j i y y - P j i x x = P j i (y - x) y + P j i x (y - x) := by
    simp only [map_sub, sub_apply]
    ring
  rw [he]
  exact ((abs_add_le _ _).trans
    (add_le_add (orbit_taper_form_screen_bound j i (y - x) y)
      (orbit_taper_form_screen_bound j i x (y - x)))).trans_eq (by ring)

/-- Both diagonal readings converge to the fixed global reading when the
screen input converges strongly and the stage tends to infinity. -/
theorem orbit_taper_diag_tendsto {j : ℕ → ℕ} {X : ℕ → E} {x : E}
    (hj : Tendsto j atTop atTop) (hX : Tendsto X atTop (𝓝 x)) (i : Fin 2) :
    Tendsto (fun n => P (j n) i (X n) (X n)) atTop (𝓝 (P 0 1 x x)) := by
  have hFixed : Tendsto (fun n => P (j n) i x x) atTop (𝓝 (P 0 1 x x)) := by
    refine Fin.cases (taper_band_fixed_tendsto hj x) (fun k => ?_) i
    have hk : k.succ = (1 : Fin 2) := by
      fin_cases k
      rfl
    rw [hk]
    simpa only [orbit_taper_global_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => P 0 1 x x) atTop (𝓝 (P 0 1 x x)))
  have hDist := tendsto_iff_norm_sub_tendsto_zero.mp hX
  have hProduct : Tendsto (fun n => ‖X n - x‖ * (‖X n‖ + ‖x‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hDist.mul (hX.norm.add tendsto_const_nhds)
  have hError : Tendsto (fun n => P (j n) i (X n) (X n) - P (j n) i x x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hProduct
      (fun _ => norm_nonneg _) fun n => ?_
    rw [Real.norm_eq_abs]
    exact orbit_taper_diag_difference (j n) i (X n) x
  simpa only [sub_add_cancel, zero_add] using hError.add hFixed

/-- The global taper is strictly positive on every nonzero screen input. -/
theorem orbit_taper_global_pos {x : E} (hx : x ≠ 0) : 0 < P 0 1 x x := by
  let T := orbitCalibrationTaper 0 1
  let f := weightAmp T (frameRep x)
  have hf : Amplitude f := orbit_taper_valid 0 1 (screen_valid x)
  by_contra! h
  rw [orbit_taper_form_diag] at h
  have hNorm : normAmp f = 0 := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
  have hZero : ampLp f = 0 := norm_eq_zero.mp ((ampLp_norm hf).trans hNorm)
  have hF : f =ᵐ[volume] (0 : Amp) := by
    have he := frameRep_ampLp hf
    rw [hZero] at he
    exact he.symm.trans realFrame_rep_zero
  have hRep : frameRep x =ᵐ[volume] (0 : Amp) := by
    filter_upwards [hF, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with p hP hp
    have hT : 0 < T p :=
      lt_min zero_lt_one (inv_pos.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hp)))
    funext c
    have hC := congrFun hP c
    change (T p : ℂ) * frameRep x p c = 0 at hC
    exact (mul_eq_zero.mp hC).resolve_left (Complex.ofReal_ne_zero.mpr hT.ne')
  exact hx (Subtype.ext (frameRep_ext (hRep.trans realFrame_rep_zero.symm)))

end QG.Scalar.Dynamics.Einstein
