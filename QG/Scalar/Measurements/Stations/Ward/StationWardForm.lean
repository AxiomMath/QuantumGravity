import QG.Scalar.Measurements.Stations.Rays.StationCutCompact
import QG.Scalar.Measurements.Stations.Rays.StationCutList
import QG.Scalar.Measurements.Stations.Rays.StationCauchy

/-! The compact-test form bound extends to zero-rim completed cuts. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

set_option autoImplicit false

variable {b : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

theorem stationWardForm (hb : 0 < b) (X Z : StationCutList b S P) :
    |X.form Z| ≤ 2*b * ‖X‖ * ‖Z‖ := by
  have hInner (i : StationCutSlot S P) (j k : Fin 4) :
      |⟪Z i j, X i k⟫_ℝ| ≤ ‖X i‖ * ‖Z i‖ := calc
    _ ≤ ‖Z i j‖ * ‖X i k‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖Z i‖ * ‖X i‖ := mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
      (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _
  have hSlot (i : StationCutSlot S P) : |(X i).form (Z i)| ≤ (2*b) * (‖X i‖ * ‖Z i‖) := by
    rw [StationCutMode.form, abs_mul, abs_of_pos hb]
    calc
      _ ≤ b * (|⟪Z i 0, X i 1⟫_ℝ| + |⟪Z i 1, X i 0⟫_ℝ|) := by
        apply mul_le_mul_of_nonneg_left _ hb.le
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le (⟪Z i 0, X i 1⟫_ℝ) 0 (⟪Z i 1, X i 0⟫_ℝ)
      _ ≤ b * (‖X i‖ * ‖Z i‖ + ‖X i‖ * ‖Z i‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hInner i 0 1) (hInner i 1 0)) hb.le
      _ = _ := by ring
  have hCS : (∑ i, ‖X i‖ * ‖Z i‖) ≤ ‖X‖ * ‖Z‖ := by
    simpa only [← PiLp.norm_eq_of_L2 X, ← PiLp.norm_eq_of_L2 Z] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖X i‖) (fun i => ‖Z i‖)
  calc
    |X.form Z| ≤ ∑ i, |(X i).form (Z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (2*b) * (‖X i‖ * ‖Z i‖) := Finset.sum_le_sum fun i _ => hSlot i
    _ ≤ (2*b) * (‖X‖ * ‖Z‖) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem stationWardCompact (hb : 0 < b) (a : Bool)
    {X Z : StationCutList b S P} (hZ : Z ∈ stationCutProduct hb a S P)
    (hRim : ∀ i, stationCutRim b (Z i) = 0) {M : ℝ}
    (test : ∀ z, StationCauchyTest a z → |X.form z| ≤ M * ‖z‖) :
    |X.form Z| ≤ M * ‖Z‖ := by
  classical
  have hForm : Continuous (fun z : StationCutList b S P => X.form z) :=
    (StationCutList.continuous_form b S P).comp (continuous_const.prodMk continuous_id)
  have hClosed : IsClosed {z : StationCutList b S P | |X.form z| ≤ M * ‖z‖} :=
    isClosed_le hForm.abs (continuous_const.mul continuous_norm)
  apply closure_minimal (fun z hz => test z hz) hClosed
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let n : ℝ := Fintype.card (StationCutSlot S P)
  have hn : 0 < n + 1 := by dsimp [n]; positivity
  let δ := ε / Real.sqrt (n+1)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hn)
  have hSlot := (stationCutProduct_mem hb a Z).mp hZ
  choose z hTest hNear using fun i : StationCutSlot S P =>
    (Metric.mem_closure_iff.mp (stationCutCompact hb _ (hSlot i) (hRim i))) δ hδ
  let Y : StationCutList b S P := WithLp.toLp 2 z
  refine ⟨Y, fun i => hTest i, (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
  calc
    dist Z Y ^ 2 = ∑ i, dist (Z i) (z i) ^ 2 := PiLp.dist_sq_eq_of_L2 Z Y
    _ ≤ n * δ^2 := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          (sq_le_sq₀ dist_nonneg hδ.le).mpr (hNear i).le)
    _ < (n+1) * δ^2 := mul_lt_mul_of_pos_right (lt_add_one n) (sq_pos_of_pos hδ)
    _ = ε^2 := by
      rw [show δ = ε / Real.sqrt (n+1) from rfl, div_pow, Real.sq_sqrt hn.le]
      field_simp

end QG.Scalar.Measurements.Stations
