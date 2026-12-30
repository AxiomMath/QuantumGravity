import QG.Scalar.Fields.Reconstruction.WaveCutCommutator
import QG.Scalar.Fields.Reconstruction.WaveCutGronwall

/-! Difference equation for nested Fourier approximations in the same
physical Lebesgue L² norm. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel

private abbrev F := Lp.fourierTransformₗᵢ Space3 ℂ

theorem spatialWaveCutoff_nested {n m : ℕ} (hnm : n ≤ m) (v : WaveFourierL2) :
    spatialWaveCutoff n (spatialWaveCutoff m v) = spatialWaveCutoff n v := by
  apply F.injective
  apply Lp.ext
  filter_upwards [spatialWaveCutoff_fourier_ae n (spatialWaveCutoff m v),
    spatialWaveCutoff_fourier_ae m v, spatialWaveCutoff_fourier_ae n v] with k h₁ h₂ h₃
  change F (spatialWaveCutoff n (spatialWaveCutoff m v)) k = _ at h₁
  change F (spatialWaveCutoff m v) k = _ at h₂
  change F (spatialWaveCutoff n v) k = _ at h₃
  rw [h₁, h₃]
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · have hm := Metric.ball_subset_ball (show (n : ℝ) ≤ m by exact_mod_cast hnm) hk
    simp only [indicator_of_mem hk, h₂, indicator_of_mem hm]
  · simp [hk]

theorem spatialWaveCutoff_nested' {n m : ℕ} (hnm : n ≤ m) (v : WaveFourierL2) :
    spatialWaveCutoff m (spatialWaveCutoff n v) = spatialWaveCutoff n v := by
  apply F.injective
  apply Lp.ext
  filter_upwards [spatialWaveCutoff_fourier_ae m (spatialWaveCutoff n v),
    spatialWaveCutoff_fourier_ae n v] with k h₁ h₂
  change F (spatialWaveCutoff m (spatialWaveCutoff n v)) k = _ at h₁
  change F (spatialWaveCutoff n v) k = _ at h₂
  rw [h₁, h₂]
  by_cases hk : k ∈ Metric.ball (0 : Space3) (m : ℝ)
  · rw [indicator_of_mem hk]
    exact h₂
  · have hn : k ∉ Metric.ball (0 : Space3) (n : ℝ) :=
      fun hn => hk (Metric.ball_subset_ball (show (n : ℝ) ≤ m by exact_mod_cast hnm) hn)
    rw [indicator_of_notMem hk, indicator_of_notMem hn]

theorem spatialWaveCutDerivative_nested {n m : ℕ} (hnm : n ≤ m) (j : Axis)
    (v : WaveFourierL2) :
    spatialWaveCutDerivative m j (spatialWaveCutoff n v) = spatialWaveCutDerivative n j v := by
  apply F.injective
  apply Lp.ext
  filter_upwards [spatialWaveCutDerivative_fourier_ae m j (spatialWaveCutoff n v),
    spatialWaveCutDerivative_fourier_ae n j v, spatialWaveCutoff_fourier_ae n v] with k h₁ h₂ h₃
  change F (spatialWaveCutDerivative m j (spatialWaveCutoff n v)) k = _ at h₁
  change F (spatialWaveCutDerivative n j v) k = _ at h₂
  change F (spatialWaveCutoff n v) k = _ at h₃
  rw [h₁, h₂]
  unfold waveCutSpectrum
  by_cases hk : k ∈ Metric.ball (0 : Space3) (n : ℝ)
  · have hm := Metric.ball_subset_ball (show (n : ℝ) ≤ m by exact_mod_cast hnm) hk
    simp only [indicator_of_mem hk, indicator_of_mem hm, h₃]
  · by_cases hm : k ∈ Metric.ball (0 : Space3) (m : ℝ)
    · simp [hk, hm, h₃]
    · simp [hk, hm]

theorem waveProject_nested {ι : Type*} [Fintype ι] {n m : ℕ} (hnm : n ≤ m)
    (v : ι → WaveFourierL2) : waveProject n (waveProject m v) = waveProject n v := by
  funext i
  exact spatialWaveCutoff_nested hnm (v i)

theorem waveProject_nested' {ι : Type*} [Fintype ι] {n m : ℕ} (hnm : n ≤ m)
    (v : ι → WaveFourierL2) : waveProject m (waveProject n v) = waveProject n v := by
  funext i
  exact spatialWaveCutoff_nested' hnm (v i)

theorem waveCutCore_nested {ι : Type*} [Fintype ι] {n m : ℕ} (hnm : n ≤ m)
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient)
    (v : ι → WaveFourierL2) : waveCutCore m A B (waveProject n v) = waveCutCore n A B v := by
  funext i
  simp only [waveCutCore_apply]
  change (∑ k, ∑ j, waveCoefficientMul (A k i j)
      (spatialWaveCutDerivative m k (spatialWaveCutoff n (v j)))) +
        ∑ j, waveCoefficientMul (B i j) (spatialWaveCutoff m (spatialWaveCutoff n (v j))) = _
  simp only [spatialWaveCutDerivative_nested hnm, spatialWaveCutoff_nested' hnm]

/-- Compare at the larger radius. The sole forcing in the difference
equation is the discarded part of the lower-radius right-hand side. -/
theorem waveCut_compare_deriv {ι : Type*} [Fintype ι] {n m : ℕ} (hnm : n ≤ m)
    (A : Axis → ι → ι → WaveCoefficient) (B : ι → ι → WaveCoefficient)
    (U V : ℝ → ι → WaveFourierL2) (f : ι → WaveFourierL2) (t : ℝ)
    (hU : waveProject n (U t) = U t) (hV : waveProject m (V t) = V t)
    (hu : HasDerivAt U (waveProject n (waveCutCore n A B (U t) + f)) t)
    (hv : HasDerivAt V (waveProject m (waveCutCore m A B (V t) + f)) t) :
    waveProject m (V t - U t) = V t - U t ∧
      HasDerivAt (fun s => V s - U s)
        (waveProject m (waveCutCore m A B (V t - U t) +
          ((waveCutCore n A B (U t) + f) - waveProject n (waveCutCore n A B (U t) + f)))) t := by
  have hup : waveProject m (U t) = U t := by rw [← hU, waveProject_nested' hnm]
  refine ⟨by rw [map_sub, hV, hup], (hv.sub hu).congr_deriv ?_⟩
  have hcore : waveCutCore m A B (U t) = waveCutCore n A B (U t) := by
    rw [← waveCutCore_nested hnm A B, hU]
  simp only [map_add, map_sub, hcore, waveProject_nested' hnm]
  abel

/-- Radius comparison in physical L² on the common time interval. -/
theorem waveCut_compare_energy {ι : Type*} [Fintype ι] {n m : ℕ} (hnm : n ≤ m)
    {a b : ℝ}
    (A : ℝ → Axis → Space3 → Matrix ι ι ℝ)
    (AC : ℝ → Axis → ι → ι → WaveCoefficient) (BC : ℝ → ι → ι → WaveCoefficient)
    (U V f : ℝ → ι → WaveFourierL2) (u : ι → WaveFourierL2) {M N B S : ℝ}
    (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hrep : ∀ t ∈ Icc a b, ∀ k i j, ⇑(AC t k i j) =ᵐ[volume] fun x => (A t k x i j : ℂ))
    (hA : ∀ t ∈ Icc a b, ∀ k i j, ContDiff ℝ 1 (fun x => A t k x i j))
    (hs : ∀ t ∈ Icc a b, ∀ k x, (A t k x).IsSymm)
    (hM : ∀ t ∈ Icc a b, ∀ k i j x, ‖A t k x i j‖ ≤ M)
    (hD : ∀ t ∈ Icc a b, ∀ k i j x, ‖partialD (fun y => A t k y i j) k x‖ ≤ N)
    (hBC : ∀ t ∈ Icc a b, ∀ i j, ‖BC t i j‖ ≤ B)
    (hU₀ : U a = waveProject n u) (hV₀ : V a = waveProject m u)
    (hU : ∀ t ∈ Icc a b, waveProject n (U t) = U t ∧
      HasDerivAt U (waveProject n (waveCutCore n (AC t) (BC t) (U t) + f t)) t)
    (hV : ∀ t ∈ Icc a b, waveProject m (V t) = V t ∧
      HasDerivAt V (waveProject m (waveCutCore m (AC t) (BC t) (V t) + f t)) t)
    (hf : ∀ t ∈ Icc a b, let g := waveCutCore n (AC t) (BC t) (U t) + f t
      ∑ i, ‖g i - waveProject n g i‖ ^ 2 ≤ S) :
    ∀ t ∈ Icc a b, (∑ i, ‖V t i - U t i‖ ^ 2) ≤
      gronwallBound (∑ i, ‖u i - waveProject n u i‖ ^ 2)
        (1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2) + 2 * (Fintype.card ι : ℝ) ^ 3 * B ^ 2)
        (2 * S) (t - a) := by
  let g (s : ℝ) := waveCutCore n (AC s) (BC s) (U s) + f s
  let W (s : ℝ) := V s - U s
  have hw := waveCut_energy_gronwall m A AC BC W (fun s => g s - waveProject n (g s))
    hN hB hrep hA hs hM hD hBC hf
    (fun s h => waveCut_compare_deriv hnm (AC s) (BC s) U V (f s) s
      (hU s h).1 (hV s h).1 (hU s h).2 (hV s h).2)
  have h₀ : (∑ i, ‖W a i‖ ^ 2) ≤ ∑ i, ‖u i - waveProject n u i‖ ^ 2 := by
    have he : W a = waveProject m (u - waveProject n u) := by
      simp only [W, hV₀, hU₀, map_sub, waveProject_nested' hnm]
    rw [he]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖spatialWaveCutoff m (u i - waveProject n u i)‖ ≤ _
    apply ((spatialWaveCutoff m).le_opNorm _).trans
    have h := mul_le_mul_of_nonneg_right (spatialWaveCutoff_norm m)
      (norm_nonneg (u i - waveProject n u i))
    simpa only [one_mul] using h
  intro t ht
  have hh := hw t ht
  dsimp only [W, Pi.sub_apply] at hh
  apply hh.trans
  let K : ℝ := 1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2) + 2 * (Fintype.card ι : ℝ) ^ 3 * B ^ 2
  have hK : K ≠ 0 := ne_of_gt (by dsimp [K]; positivity)
  change gronwallBound _ K _ _ ≤ gronwallBound _ K _ _
  simp only [gronwallBound_of_K_ne_0 hK]
  exact add_le_add_left (mul_le_mul_of_nonneg_right h₀ (Real.exp_nonneg _)) _

end QG.Scalar.Fields
