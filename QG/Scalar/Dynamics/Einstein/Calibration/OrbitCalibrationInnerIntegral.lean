import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerPlancherel

/-! The diagonal inner calibration reading is integrable in position. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private orbitPairWave orbitPairWave_valid from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCross
open private orbitPairWave_measurable from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerForm
open private calibration_normAmp_sq from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem orbit_inner_pair_integral {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ {z : Amp}, Amplitude z →
      Integrable (orbitInnerPair t ℓ z z) ∧
        (∫ b, orbitInnerPair t ℓ z z b) ≤ C * normAmp z ^ 2 := by
  obtain ⟨C, hC, hPos⟩ := orbit_inner_wave_position_bound t ℓ
  let D := annulus t
  let N : ℝ := Fintype.card Component
  let μ : Measure Space3 := volume
  have hD : MeasurableSet D := annulus_measurable t
  have hDfin : μ D < ⊤ := by
    refine (measure_mono (t := Metric.closedBall 0 (width j)) ?_).trans_lt
      (isCompact_closedBall (0 : Space3) (width j)).measure_lt_top
    exact fun k hk => mem_closedBall_zero_iff.mpr (annulus_subset_unitBand t hk).2.le
  refine ⟨μ.real D * (N * C), by positivity, ?_⟩
  intro z hz
  let G (x : Space3 × Space3) := ∑ a : Component, ‖orbitPairWave t ℓ x.2 z x.1 a‖ ^ 2
  have hG₀ (x : Space3 × Space3) : 0 ≤ G x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGm : AEStronglyMeasurable G (μ.prod μ) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro a _
    have hm := orbitPairWave_measurable t ℓ hz a
    rw [Measure.volume_eq_prod] at hm
    exact hm.prod_swap.norm.pow 2
  have hI (q : Space3) (a : Component) := (hPos hz q a).1
  have hRow (q : Space3) : Integrable (fun b => G (q,b)) μ :=
    integrable_finsetSum _ fun a _ => hI q a
  let A := N * C * normAmp z ^ 2
  have hBound (q : Space3) : (∫ b, G (q,b) ∂μ) ≤ D.indicator (fun _ => A) q := by
    by_cases hq : q ∈ D
    · rw [indicator_of_mem hq]
      change (∫ b, ∑ a : Component, ‖orbitPairWave t ℓ b z q a‖ ^ 2) ≤ A
      rw [integral_finsetSum _ (fun a _ => hI q a)]
      calc
        _ ≤ ∑ _a : Component, C * normAmp z ^ 2 := Finset.sum_le_sum fun a _ => (hPos hz q a).2
        _ = A := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A, N, mul_assoc]
    · rw [indicator_of_notMem hq]
      have ht : pairTaper t q = 0 := indicator_of_notMem hq _
      have hzRow (b : Space3) : G (q,b) = 0 := by simp [G, orbitPairWave, trialLocalizedWave, ht]
      simp only [hzRow, integral_zero, le_rfl]
  have hMajor : Integrable (D.indicator (fun _ => A)) μ :=
    (integrableOn_const hDfin.ne).integrable_indicator hD
  have hRows : Integrable (fun q => ∫ b, G (q,b) ∂μ) μ := by
    refine hMajor.mono' hGm.integral_prod_right' (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun b => hG₀ (q,b))]
    exact hBound q
  have hG : Integrable G (μ.prod μ) := by
    refine (integrable_prod_iff hGm).mpr ⟨ae_of_all _ hRow, ?_⟩
    simp_rw [Real.norm_of_nonneg (hG₀ _)]
    exact hRows
  have hPair (b : Space3) : orbitInnerPair t ℓ z z b = ∫ q, G (q,b) ∂μ := by
    rw [orbit_inner_pair_diag t hℓ hz, calibration_normAmp_sq (orbitPairWave_valid t hℓ b hz)]
    exact (integral_finsetSum _ fun a _ => ((orbitPairWave_valid t hℓ b hz).1 a).integrable_norm_pow
      (by decide)).symm
  refine ⟨hG.integral_prod_right.congr (ae_of_all _ fun b => (hPair b).symm), ?_⟩
  calc
    _ = ∫ b, ∫ q, G (q,b) ∂μ ∂μ := integral_congr_ae (ae_of_all _ hPair)
    _ = ∫ q, ∫ b, G (q,b) ∂μ ∂μ := (integral_prod_symm _ hG).symm.trans (integral_prod _ hG)
    _ ≤ ∫ q, D.indicator (fun _ => A) q ∂μ := integral_mono hRows hMajor hBound
    _ = _ := by rw [integral_indicator_const _ hD, smul_eq_mul]; dsimp only [A]; ring

/-- For each finite calibration bank and positive width, the sum of the
diagonal inner readings is integrable in the physical position. -/
theorem orbit_inner_sum_integral (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ {z : Amp}, Amplitude z →
      let u := fun p => ∑ t : Index j, orbitInnerPair t ℓ z z p
      Integrable u ∧ (∫ p, u p) ≤ C * normAmp z ^ 2 := by
  classical
  choose C hC hRead using fun t : Index j => orbit_inner_pair_integral t hℓ
  refine ⟨∑ t, C t, Finset.sum_nonneg fun t _ => hC t, ?_⟩
  intro z hz u
  refine ⟨integrable_finsetSum _ fun t _ => (hRead t hz).1, ?_⟩
  dsimp only [u]
  rw [integral_finsetSum _ (fun t _ => (hRead t hz).1), Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ => (hRead t hz).2

end QG.Scalar.Dynamics.Einstein
