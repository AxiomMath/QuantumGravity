import QG.Scalar.Measurements.Stations.Waves.StationWaveFinite

/-! A common inverse bound on the pairing of a finite collection of lifted traces. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private stationWaveFinite_read from QG.Scalar.Measurements.Stations.Waves.StationWaveFinite
open private halfSq_eq_tsum modeHalfSq modeHalfSq_zero
  from QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum

theorem stationLift_finite {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C) (S : Finset ModeIndex)
    (f : Profile) (hf : ∀ m ∈ S, StationWaveEdge D.B (f m))
    (E : ModeIndex → ℝ) (hE : ∀ m ∈ S, 0 ≤ E m)
    (he : ∀ m ∈ S, let g := (Ioo 0 D.B).indicator (f m)
      ENNReal.ofReal (1/(2*Real.pi)) *
        (∫⁻ t : ℝ × ℝ, ENNReal.ofReal (((g t.1-g t.2)/(t.1-t.2))^2)) ≤
      ENNReal.ofReal (E m)) (w : Label) :
    |∑ m ∈ S, 2 * (pairAmp (amplitude c.hbar w) (V.f (stationWaveSingle m D.B (f m)))).im| ≤
      2*C * Real.sqrt (∑ m ∈ S, E m) * normAmp (amplitude c.hbar w) := by
  let F : Profile := fun m => if m ∈ S then (Ioo 0 D.B).indicator (f m) else 0
  obtain ⟨hF, hRead⟩ := stationWaveFinite_read V S f hf
  have hHalf : halfSq F ≤ ENNReal.ofReal (∑ m ∈ S, E m) := by
    rw [halfSq_eq_tsum, tsum_eq_sum (s := S) (fun m hm => by
      simp only [F, ite_eq_right hm, modeHalfSq_zero]), ENNReal.ofReal_sum_of_nonneg hE]
    exact Finset.sum_le_sum fun m hm => by
      simpa only [F, ite_eq_left hm, modeHalfSq] using he m hm
  have hHalfNorm : halfNorm F ≤ Real.sqrt (∑ m ∈ S, E m) := by
    apply Real.sqrt_le_sqrt
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hHalf).trans_eq
      (ENNReal.toReal_ofReal (Finset.sum_nonneg hE))
  obtain ⟨hAmp, _, hNorm⟩ := V.norm F hF.1
  have hC : 0 ≤ C := zero_le_one.trans V.strict.1
  have hBound := hNorm.trans (mul_le_mul_of_nonneg_left hHalfNorm hC)
  let a := amplitude c.hbar w
  rw [← hRead w, abs_mul, abs_of_nonneg zero_le_two]
  change 2 * |(pairAmp a (V.f F)).im| ≤ 2*C * Real.sqrt (∑ m ∈ S, E m) * normAmp a
  calc
    _ ≤ 2 * ‖pairAmp a (V.f F)‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) zero_le_two
    _ ≤ 2 * (normAmp a * normAmp (V.f F)) :=
      mul_le_mul_of_nonneg_left (pair_bound (amplitude_valid c.quantum w) hAmp) zero_le_two
    _ ≤ 2 * (normAmp a * (C * Real.sqrt (∑ m ∈ S, E m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBound (Real.sqrt_nonneg _)) zero_le_two
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
