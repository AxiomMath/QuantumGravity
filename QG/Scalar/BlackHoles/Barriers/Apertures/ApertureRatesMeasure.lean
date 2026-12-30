import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperLimit
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Positive channel bounds and the rescaling used in aperture discrepancies. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Barriers

def apertureChannel (d : Taper) (i : Multiplet) (z : ℝ) :=
  z * capped d i z / (2 * Real.pi)

def apertureWeightedChannel (d : Taper) (i : Multiplet) (ρ z : ℝ) :=
  amplitudeOpen d i (z / ρ) ^ 2 * apertureChannel d i z

theorem amplitudeOpen_sq_le_one (d : Taper) (i : Multiplet) (k : ℝ) :
    amplitudeOpen d i k ^ 2 ≤ 1 := by
  have hs : d.σ k ^ 2 ≤ 1 := by linarith only [d.opening.2.2.2.2.1 k, sq_nonneg (d.cosPort k)]
  have hc : Real.sin (d.angle i) ^ 2 ≤ 1 := by
    linarith only [Real.sin_sq_add_cos_sq (d.angle i), sq_nonneg (Real.cos (d.angle i))]
  rw [amplitudeOpen, mul_pow]
  exact (mul_le_of_le_one_right (sq_nonneg _) hc).trans hs

theorem apertureChannel_bounds (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {z : ℝ} (hz : 0 < z) :
    0 ≤ apertureChannel d i z ∧ apertureChannel d i z ≤ apertureEnvelope z := by
  have hn : 0 ≤ apertureChannel d i z :=
    div_nonneg (mul_nonneg hz.le (taper_capped_bounds d hi hz).1) (by positivity)
  exact ⟨hn, (Real.le_norm_self _).trans (taper_power_le d hi hz)⟩

theorem aperture_rescale_Ioi {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ → ℝ) :
    (∫ z in Ioi (0 : ℝ), f z) = ∫ k in Ioi (0 : ℝ), ρ * f (ρ*k) := by
  have hi : (fun k => ρ * k) '' Ioi 0 = Ioi 0 := by
    ext z
    exact ⟨by rintro ⟨k, hk, rfl⟩; exact mul_pos hρ hk,
      fun hz => ⟨z / ρ, div_pos hz hρ, mul_div_cancel₀ _ hρ.ne'⟩⟩
  have hd (k : ℝ) : HasDerivAt (fun k => ρ * k) ρ k := by
    simpa only [mul_one] using (hasDerivAt_id' k).const_mul ρ
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi 0) (f' := fun _ => ρ)
    measurableSet_Ioi (fun k _ => (hd k).hasDerivWithinAt)
    (mul_right_injective₀ hρ.ne').injOn f
  simpa only [hi, abs_of_pos hρ, smul_eq_mul] using h

/-- In the dimensionless frequency the multiplier is evaluated at z/ρ. -/
theorem accepted_rescale (d : Taper) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ 2 * accepted d ρ = ∑ i ∈ d.list, (multiplicity i : ℝ) *
      ∫ z in Ioi (0 : ℝ), apertureWeightedChannel d i ρ z := by
  unfold accepted spectralSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hI :
      ρ ^ 2 * (∫ k in Ioi (0 : ℝ), k * transmitted d ρ i k / (2 * Real.pi)) =
        ∫ z in Ioi (0 : ℝ), apertureWeightedChannel d i ρ z := by
    rw [← integral_const_mul, aperture_rescale_Ioi hρ (apertureWeightedChannel d i ρ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k _
    simp only [apertureWeightedChannel, apertureChannel, transmitted, mul_div_cancel_left₀ _ hρ.ne']
    ring
  calc
    _ = (multiplicity i : ℝ) *
        (ρ ^ 2 * ∫ k in Ioi (0 : ℝ), k * transmitted d ρ i k / (2 * Real.pi)) := by ring
    _ = _ := by rw [hI]

theorem apertureWeightedChannel_bounds (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    (ρ : ℝ) {z : ℝ} (hz : 0 < z) :
    0 ≤ apertureWeightedChannel d i ρ z ∧ apertureWeightedChannel d i ρ z ≤ apertureChannel d i z := by
  have h := (apertureChannel_bounds d hi hz).1
  exact ⟨mul_nonneg (sq_nonneg _) h, mul_le_of_le_one_left h (amplitudeOpen_sq_le_one d i _)⟩

theorem apertureWeightedChannel_integrable (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    (ρ : ℝ) :
    IntegrableOn (apertureWeightedChannel d i ρ) (Ioi 0) := by
  have hI : IntegrableOn (apertureChannel d i) (Ioi 0) := taper_integrable d hi
  have hOpen : Continuous (fun z => amplitudeOpen d i (z/ρ) ^ 2) := by
    unfold amplitudeOpen
    exact (((d.opening.1 0).1.continuous.comp (continuous_id.div_const ρ)).mul continuous_const).pow 2
  refine hI.mono' (hOpen.aestronglyMeasurable.mul hI.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
  have h := apertureWeightedChannel_bounds d hi ρ hz
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

/-- The integrable exponential envelope has arbitrarily small mass outside a compact
positive band. -/
theorem apertureEnvelope_small_tails {ε : ℝ} (hε : 0 < ε) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ (∫ z in Ioi (0 : ℝ) \ Icc l u, apertureEnvelope z) < ε := by
  let C (n : ℕ) := Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ)+1)
  have hsub (n : ℕ) : C n ⊆ Ioi 0 :=
    fun _ hz => (inv_pos.mpr (by positivity : 0 < (n : ℝ) + 1)).trans_le hz.1
  have hmono : Monotone C := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact Icc_subset_Icc (inv_anti₀ (by positivity) (by linarith only [hmn']))
      (by linarith only [hmn'])
  have hUnion : ⋃ n, C n = Ioi 0 := by
    ext z
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      exact hsub n hn
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_gt (max z z⁻¹)
      have hn₁ : z < (n : ℝ) := (le_max_left _ _).trans_lt hn
      have hn₂ : z⁻¹ < (n : ℝ) := (le_max_right _ _).trans_lt hn
      refine ⟨n, ⟨?_, by linarith only [hn₁]⟩⟩
      calc
        ((n : ℝ) + 1)⁻¹ ≤ (z⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hz) (by linarith only [hn₂])
        _ = z := inv_inv _
  have hInt := apertureEnvelope_integrable
  have hT := tendsto_setIntegral_of_monotone (f := apertureEnvelope)
    (s := C) (fun _ => measurableSet_Icc) hmono (by rw [hUnion]; exact hInt)
  rw [hUnion] at hT
  have hDiff : Tendsto (fun n => ∫ z in Ioi (0 : ℝ) \ C n, apertureEnvelope z) atTop (𝓝 0) := by
    have hh := tendsto_const_nhds.sub hT (f := fun _ : ℕ => ∫ z in Ioi (0 : ℝ), apertureEnvelope z)
    rw [sub_self] at hh
    exact hh.congr' (Eventually.of_forall fun n => (setIntegral_sdiff measurableSet_Icc hInt (hsub n)).symm)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hDiff).2 _ hε).exists
  refine ⟨((n : ℝ) + 1)⁻¹, (n : ℝ) + 1, by positivity, ?_, hn⟩
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hone : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn₀]
  exact (inv_le_one_of_one_le₀ hone).trans hone

/-- The loss in a channel is bounded by the common envelope outside the band on
which the aperture is open. -/
theorem apertureWeightedChannel_loss (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    (ρ : ℝ) {l u : ℝ} (hl : 0 < l) (hOpen : ∀ z ∈ Icc l u, amplitudeOpen d i (z/ρ) = 1)
    :
    (∫ z in Ioi (0 : ℝ), apertureChannel d i z) -
      (∫ z in Ioi (0 : ℝ), apertureWeightedChannel d i ρ z) ≤
        ∫ z in Ioi (0 : ℝ) \ Icc l u, apertureEnvelope z := by
  let f := fun z => apertureChannel d i z - apertureWeightedChannel d i ρ z
  have hI : IntegrableOn (apertureChannel d i) (Ioi 0) := taper_integrable d hi
  have hW := apertureWeightedChannel_integrable d hi ρ
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := hI.sub hW
  have hsub : Icc l u ⊆ Ioi 0 := fun _ hz => hl.trans_le hz.1
  have hzero : (∫ z in Icc l u, f z) = 0 := by
    calc
      (∫ z in Icc l u, f z) = ∫ _ in Icc l u, (0 : ℝ) := by
        exact setIntegral_congr_fun measurableSet_Icc fun z hz => by
          simp only [f, apertureWeightedChannel, hOpen z hz, one_pow, one_mul, sub_self]
      _ = 0 := integral_zero ℝ ℝ
  rw [← integral_sub hI hW]
  change (∫ z in Ioi (0 : ℝ), f z) ≤ _
  have heq := setIntegral_sdiff measurableSet_Icc hf hsub
  rw [hzero, sub_zero] at heq
  rw [← heq]
  refine setIntegral_mono_on (hf.mono_set sdiff_subset)
    (apertureEnvelope_integrable.mono_set sdiff_subset) (measurableSet_Ioi.diff measurableSet_Icc) ?_
  intro z hz
  exact (sub_le_self _ (apertureWeightedChannel_bounds d hi ρ hz.1).1).trans
    (apertureChannel_bounds d hi hz.1).2

end QG.Scalar.Barriers
