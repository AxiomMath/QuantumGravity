import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

/-! The real pairing on the natural domain of a measurable multiplier
detects weighted Fourier L² membership. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private weighted_amp_of_bound weighted_amp_pair
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

/-- A uniform bound on the real pairing against admissible weighted
tests gives the same norm bound on the weighted amplitude. -/
theorem orbit_weighted_dual {m : Space3 → ℝ} (hm : Measurable m)
    {y : Amp} (hy : Amplitude y) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z, Amplitude z → Amplitude (weightAmp m z) →
      |(pairAmp y (weightAmp m z)).re| ≤ C * normAmp z) :
    Amplitude (weightAmp m y) ∧ normAmp (weightAmp m y) ≤ C := by
  classical
  let S (n : ℕ) : Set Space3 := {k | |m k| ≤ (n : ℝ)}
  let t (n : ℕ) := (S n).indicator m
  let g (n : ℕ) := weightAmp (t n) y
  let f := weightAmp m y
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hm.abs measurable_const
  have ht (n : ℕ) : Measurable (t n) := hm.indicator (hS n)
  have htBound (n : ℕ) (k : Space3) : |t n k| ≤ (n : ℝ) := by
    by_cases hk : k ∈ S n
    · simp only [t, indicator_of_mem hk]
      exact hk
    · simp only [t, indicator_of_notMem hk, abs_zero, Nat.cast_nonneg]
  have hg (n : ℕ) : Amplitude (g n) :=
    weighted_amp_of_bound hy (ht n) (Nat.cast_nonneg n) (htBound n)
  have hgBound (n : ℕ) : normAmp (g n) ≤ C := by
    have hMul : weightAmp m (g n) = weightAmp (t n) (g n) := by
      funext k
      by_cases hk : k ∈ S n <;> simp [g, t, weightAmp, hk]
    have hValid : Amplitude (weightAmp m (g n)) := by
      rw [hMul]
      exact weighted_amp_of_bound (hg n) (ht n) (Nat.cast_nonneg n) (htBound n)
    have hPair : pairAmp y (weightAmp m (g n)) = pairAmp (g n) (g n) := by
      rw [hMul]
      exact (weighted_amp_pair (t n) y (g n)).symm
    have hTest := h (g n) (hg n) hValid
    rw [hPair, pair_norm_sq (hg n), ← Complex.ofReal_pow, Complex.ofReal_re,
      abs_of_nonneg (sq_nonneg _)] at hTest
    have hNonneg : 0 ≤ normAmp (g n) := Real.sqrt_nonneg _
    rcases hNonneg.eq_or_lt with hZero | hPos
    · simpa only [← hZero] using hC
    · exact le_of_mul_le_mul_right (by simpa only [pow_two] using hTest) hPos
  have hMono : Monotone S := fun i j hij k hk =>
    (show |m k| ≤ (i : ℝ) from hk).trans (Nat.cast_le.mpr hij)
  have hUnion : (⋃ n, S n) = univ := by
    apply Set.eq_univ_of_forall
    intro k
    obtain ⟨n, hn⟩ := exists_nat_gt |m k|
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hDensity (a : Amp) (k : Space3) : 0 ≤ ScalarModel.sq a k :=
    Finset.sum_nonneg fun i _ => sq_nonneg ‖a k i‖
  have hFin : (∫⁻ k, ENNReal.ofReal (ScalarModel.sq f k)) ≤ ENNReal.ofReal (C ^ 2) := by
    rw [← setLIntegral_univ, ← hUnion, setLIntegral_iUnion_of_directed _ hMono.directed_le]
    refine iSup_le fun n => ?_
    rw [← lintegral_indicator (hS n)]
    have hCut : (S n).indicator (fun k => ENNReal.ofReal (ScalarModel.sq f k)) =
        fun k => ENNReal.ofReal (ScalarModel.sq (g n) k) := by
      funext k
      by_cases hk : k ∈ S n <;> simp [g, f, t, ScalarModel.sq, weightAmp, hk]
    have hIntG : Integrable (ScalarModel.sq (g n)) := integrable_fibreNormSq (hg n)
    rw [hCut, ← ofReal_integral_eq_lintegral_ofReal hIntG
      (ae_of_all _ (hDensity (g n))), energy_annuli_density_norm _ (hg n)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgBound n) 2)
  have hfMeas (i : Component) : AEStronglyMeasurable (fun k => f k i) volume :=
    hm.complex_ofReal.aestronglyMeasurable.mul (hy.1 i).aestronglyMeasurable
  have hMeas : AEStronglyMeasurable (ScalarModel.sq f) volume := by
    convert Finset.aestronglyMeasurable_sum Finset.univ
      (fun i _ => (hfMeas i).norm.pow 2) using 1
    funext k
    simp only [ScalarModel.sq, Finset.sum_apply, Pi.pow_apply]
  have hInt : Integrable (ScalarModel.sq f) :=
    (lintegral_ofReal_ne_top_iff_integrable hMeas (ae_of_all _ (hDensity f))).mp
      (hFin.trans_lt ENNReal.ofReal_lt_top).ne
  have hf : Amplitude f := by
    refine ⟨fun i => (memLp_two_iff_integrable_sq_norm (hfMeas i)).2 ?_,
      hy.2.mono fun k hk => screen_smul (m k : ℂ) hk⟩
    refine hInt.mono' ((hfMeas i).norm.pow 2) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun a _ => sq_nonneg ‖f k a‖) (Finset.mem_univ i)
  refine ⟨hf, (sq_le_sq₀ (Real.sqrt_nonneg _) hC).mp ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (hDensity f)),
    energy_annuli_density_norm _ hf] at hFin
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hFin

end QG.Scalar.Dynamics.Einstein
