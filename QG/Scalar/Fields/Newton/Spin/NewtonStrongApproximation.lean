import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient

/-! Simultaneous approximation of the physical amplitude and order-two energy. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow Scattering Geometry.Dirichlet
open private approximate_physical_by_annular from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private weighted_amp_of_bound normAmp_weighted_le
  from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- A single sequence of continuous, compactly supported physical amplitudes
approximates both the original amplitude and its strong order-two energy. -/
theorem newton_strong_approximation (c : Constants) {f : Amp} (hf : Amplitude f)
    (hy : X 2 (toEnergy c f)) :
    ∃ (u : ℕ → {p : Amp // Amplitude p}) (hu : ∀ n, X 2 (toEnergy c (u n).val)),
      (∀ n d, Continuous (fun k => (u n).val k d)) ∧
      (∀ n d, HasCompactSupport (fun k => (u n).val k d)) ∧
      Tendsto (fun n => ampLp (u n).val) atTop (𝓝 (ampLp f)) ∧
      Tendsto (fun n => trialStrongPoint (hu n)) atTop (𝓝 (trialStrongPoint hy)) := by
  let w (k : Space3) := bracket k ^ 2 * Real.sqrt (c.hbar * ‖k‖)
  let a (k : Space3) := (1 + w k)⁻¹
  let b (k : Space3) := w k * a k
  let z := f + xWeight 2 (toEnergy c f)
  have hw : Continuous w := by
    unfold w bracket
    fun_prop
  have hw₀ (k : Space3) : 0 ≤ w k := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hden (k : Space3) : 0 < 1 + w k := by linarith [hw₀ k]
  have ha : Continuous a := (continuous_const.add hw).inv₀ fun k => (hden k).ne'
  have hb : Continuous b := hw.mul ha
  have ha₁ (k : Space3) : |a k| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (hden k).le)]
    change (1 + w k)⁻¹ ≤ 1
    rw [← one_div]
    exact (div_le_one (hden k)).mpr (by linarith [hw₀ k])
  have hb₁ (k : Space3) : |b k| ≤ 1 := by
    change |w k * (1 + w k)⁻¹| ≤ 1
    rw [← div_eq_mul_inv, abs_of_nonneg (div_nonneg (hw₀ k) (hden k).le)]
    exact (div_le_one (hden k)).mpr (by linarith)
  have hweight (g : Amp) : xWeight 2 (toEnergy c g) = weightedAmp g w := by
    funext k
    exact smul_smul _ _ _
  have hdecode : weightedAmp z a = f := by
    funext k
    change a k • (f k + xWeight 2 (toEnergy c f) k) = f k
    rw [hweight]
    change a k • (f k + w k • f k) = f k
    rw [← show (1 + w k) • f k = f k + w k • f k by rw [add_smul, one_smul],
      smul_smul]
    change ((1 + w k)⁻¹ * (1 + w k)) • f k = f k
    rw [inv_mul_cancel₀ (hden k).ne', one_smul]
  have hdecEnergy (g : Amp) : xWeight 2 (toEnergy c (weightedAmp g a)) = weightedAmp g b := by
    rw [hweight]
    funext k
    exact smul_smul _ _ _
  have hz : Amplitude z := amplitude_add hf hy
  let tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have htol : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ g, Annular g ∧ normAmp (z - g) < tol n :=
    approximate_physical_by_annular hz (by dsimp [tol]; positivity)
  choose g hg hnear using hex
  let u (n : ℕ) : {p : Amp // Amplitude p} :=
    ⟨weightedAmp (g n) a,
      weighted_amp_of_bound (hg n).1 ha.measurable zero_le_one ha₁⟩
  have hu (n : ℕ) : X 2 (toEnergy c (u n).val) := by
    change Amplitude (xWeight 2 (toEnergy c (weightedAmp (g n) a)))
    rw [hdecEnergy]
    exact weighted_amp_of_bound (hg n).1 hb.measurable zero_le_one hb₁
  have hsub (p q : Amp) (s : Space3 → ℝ) :
      weightedAmp (p - q) s = weightedAmp p s - weightedAmp q s := by
    funext k
    exact smul_sub _ _ _
  refine ⟨u, hu, ?_, ?_, ?_, ?_⟩
  · intro n d
    change Continuous (fun k => a k • g n k d)
    exact ha.smul (((hg n).2.1 d 1).continuous)
  · intro n d
    obtain ⟨lo, hi, _, _, hs⟩ := (hg n).2.2
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) hi)
    intro k hk
    by_contra hn
    have hki : ‖k‖ ∉ Icc lo hi := fun h => hn (by simpa [Metric.mem_closedBall, dist_zero_right] using h.2)
    exact hk (by change a k • g n k d = 0; simp [hs k hki])
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htol
      (fun _ => dist_nonneg) (fun n => ?_)
    rw [dist_comm, dist_eq_norm, ← ampLp_sub hf (u n).2, ampLp_norm (amplitude_sub hf (u n).2)]
    have he : f - (u n).val = weightedAmp (z - g n) a := by
      rw [hsub, hdecode]
    rw [he]
    have hbound : normAmp (weightedAmp (z - g n) a) ≤ normAmp (z - g n) := by
      simpa only [one_mul] using
        normAmp_weighted_le (amplitude_sub hz (hg n).1) ha.measurable zero_le_one ha₁
    exact hbound.trans (hnear n).le
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => coordinates 2 (toEnergy c (u n).val)) atTop
      (𝓝 (coordinates 2 (toEnergy c f)))
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htol
      (fun _ => dist_nonneg) (fun n => ?_)
    rw [dist_comm, dist_eq_norm, ← coordinates_sub hy (hu n)]
    refine (Geometry.coordinates_norm_le_xNorm (x_sub hy (hu n))).trans ?_
    have he : xWeight 2 (toEnergy c f - toEnergy c (u n).val) = weightedAmp (z - g n) b := by
      rw [xWeight_sub, hsub, ← hdecEnergy, ← hdecEnergy, hdecode]
    rw [xNorm, he]
    have hbound : normAmp (weightedAmp (z - g n) b) ≤ normAmp (z - g n) := by
      simpa only [one_mul] using
        normAmp_weighted_le (amplitude_sub hz (hg n).1) hb.measurable zero_le_one hb₁
    exact hbound.trans (hnear n).le

end QG.Scalar.Fields
