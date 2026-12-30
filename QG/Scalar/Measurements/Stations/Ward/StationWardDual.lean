import QG.Scalar.Measurements.Stations.Waves.StationWaveAnnular
import QG.Scalar.Measurements.Stations.Waves.StationWaveMoments

/-! Weighted duality for finite lists of radial Fourier coefficients. -/

open QG.ScalarModel.Null MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem stationWardDual {C : ℝ} (hC : 0 ≤ C)
    (S : Finset (ModeIndex × ℤ)) (Y : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ))
    (w : ModeIndex × ℤ → ℝ) (hw : ∀ i ∈ S, 0 < w i)
    (test : ∀ x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ i, StationWaveAnnular (x i)) →
      (∑ i ∈ S, (⟪Y i, x i⟫_ℂ).re)^2 ≤ C * ∑ i ∈ S, (‖x i‖ / w i)^2) :
    (∑ i ∈ S, (w i)^2 * ‖Y i‖^2) ≤ C := by
  let D := {z : Lp ℂ 2 (volume : Measure ℝ) | StationWaveAnnular z}
  let pairing (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) :=
    (∑ i ∈ S, (⟪Y i, x i⟫_ℂ).re)^2
  let cost (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) :=
    ∑ i ∈ S, (‖x i‖ / w i)^2
  have hDense : Dense (univ.pi fun _ : ModeIndex × ℤ => D) :=
    dense_pi univ fun _ _ => stationWaveAnnular_dense
  have hClosed : IsClosed {x | pairing x ≤ C * cost x} := by
    have hPairing : Continuous pairing :=
      (continuous_finsetSum S fun i _ =>
        Complex.continuous_re.comp (continuous_const.inner (continuous_apply i))).pow 2
    have hCost : Continuous cost :=
      continuous_finsetSum S fun i _ => ((continuous_apply i).norm.div_const (w i)).pow 2
    exact isClosed_le hPairing (continuous_const.mul hCost)
  have hSubset : (univ.pi fun _ : ModeIndex × ℤ => D) ⊆ {x | pairing x ≤ C * cost x} := by
    intro z hz
    exact test z (fun i => hz i (mem_univ i))
  have hExtend (x : ModeIndex × ℤ → Lp ℂ 2 (volume : Measure ℝ)) :
      pairing x ≤ C * cost x := by
    change x ∈ {x | pairing x ≤ C * cost x}
    exact hClosed.closure_subset_iff.mpr hSubset (hDense x)
  let x (i : ModeIndex × ℤ) := (w i)^2 • Y i
  let E := ∑ i ∈ S, (w i)^2 * ‖Y i‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hInner (i : ModeIndex × ℤ) : (⟪Y i, x i⟫_ℂ).re = (w i)^2 * ‖Y i‖^2 := by
    change (⟪Y i, (w i)^2 • Y i⟫_ℂ).re = _
    rw [inner_smul_right_eq_smul]
    change RCLike.re ((w i)^2 • ⟪Y i, Y i⟫_ℂ) = _
    rw [RCLike.smul_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hNorm (i : ModeIndex × ℤ) (hi : i ∈ S) : (‖x i‖ / w i)^2 = (w i)^2 * ‖Y i‖^2 := by
    change (‖(w i)^2 • Y i‖ / w i)^2 = _
    rw [norm_smul_of_nonneg (sq_nonneg _)]
    have hCancel : (w i)^2 * ‖Y i‖ / w i = w i * ‖Y i‖ := by
      field_simp [(hw i hi).ne']
    rw [hCancel, mul_pow]
  have hPair : pairing x = E^2 := by
    unfold pairing E
    simp only [hInner]
  have hCost : cost x = E := Finset.sum_congr rfl hNorm
  have h := hExtend x
  rw [hPair, hCost] at h
  change E ≤ C
  rcases hE.eq_or_lt with hZero | hPos
  · rw [← hZero]
    exact hC
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hPos

end QG.Scalar.Measurements.Stations
