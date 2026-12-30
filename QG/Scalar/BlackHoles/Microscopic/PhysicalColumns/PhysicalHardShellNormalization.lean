import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingSeedNormalization

/-! A quantitative normalizer for the original eight cutoff profiles. -/

noncomputable section
set_option maxHeartbeats 1000000

open Set MeasureTheory Metric QG.ScalarModel
open QG.ScalarModel.BH hiding raw
open scoped ContDiff ENNReal

namespace QG.Scalar.Microscopic.PhysicalHardShellNormalization

open PhysicalHardShellCutoffs
open private bump leg raw raw_smooth raw_compact length_pos
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellCutoffs
open private seed seed_radial from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingSeedNormalization
open QG.Scalar.Records.SmoothOutgoingHard

theorem frequency_difference (c : Constants) (k l : Space3) :
    |frequency c k - frequency c l| ≤ c.length * ‖k - l‖ := by
  rw [frequency, frequency, ← mul_sub, abs_mul, abs_of_pos (length_pos c)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (length_pos c).le

private theorem seed_momentum_zero (c : Constants) (e : ℝ) : Body.momentum c (seed c e) = 0 := by
  unfold Body.momentum
  rw [Fin.sum_univ_add (a := 4) (b := 4) (seed c e)]
  simp only [seed, Fin.addCases_left, Fin.addCases_right]
  simp

private theorem raw_one_near_seed (c : Constants) {e δ : ℝ} (he : 0 < e)
    (hδ : 0 < δ) (hw : δ ≤ e) {k : Shell 8}
    (hk : ∀ i, ‖k i - seed c e i‖ ≤ δ / (128 * c.length)) : raw c he hδ k = 1 := by
  have hc := length_pos c
  have hl (i : Fin 8) : |frequency c (k i) - e/8| ≤ δ/128 := by
    rw [← seed_radial c he i]
    refine (frequency_difference c _ _).trans ((mul_le_mul_of_nonneg_left (hk i) hc.le).trans_eq ?_)
    field_simp
  have hleg (i : Fin 8) : leg c he hδ (k i) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    change |frequency c (k i)^2 - (e/8)^2| ≤ ((e/8)*(δ/16))/2
    have hfsum : 0 ≤ frequency c (k i) + e/8 :=
      add_nonneg (mul_nonneg hc.le (norm_nonneg _)) (by positivity)
    rw [show frequency c (k i)^2 - (e/8)^2 =
      (frequency c (k i) - e/8) * (frequency c (k i) + e/8) by ring,
      abs_mul, abs_of_nonneg (hfsum)]
    have hsum : frequency c (k i) + e/8 ≤ e/3 := by
      linarith [(abs_le.mp (hl i)).2]
    exact (mul_le_mul (hl i) hsum (hfsum) (by positivity)).trans
      (by nlinarith only [mul_nonneg he.le hδ.le])
  have hm : ‖Body.momentum c k‖ ≤ δ / 16 := by
    have hs : Body.momentum c k = c.length • (∑ i : Fin 8, (k i - seed c e i)) := by
      have hz := seed_momentum_zero c e
      unfold Body.momentum at hz ⊢
      rw [Finset.sum_sub_distrib, smul_sub, hz, sub_zero]
    rw [hs, norm_smul, Real.norm_of_nonneg hc.le]
    calc
      _ ≤ c.length * ∑ i : Fin 8, ‖k i - seed c e i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc.le
      _ ≤ c.length * ∑ _i : Fin 8, δ / (128 * c.length) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hk i) hc.le
      _ = _ := by simp; field_simp; norm_num
  have hp : bump 0 (sq_pos_of_pos hδ) (‖Body.momentum c k‖ ^ 2) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    change ‖Body.momentum c k‖^2 ≤ δ^2 / 2
    exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans (by nlinarith [sq_nonneg δ])
  simp [raw, hleg, hp]

/-- The loss in normalizing the exact single-window coefficient is at
most a fixed constant times the inverse twelfth power of the width. -/
theorem profile_normalizer (c : Constants) :
    ∃ A > 0, ∀ {e δ : ℝ} (he : 0 < e) (hδ : 0 < δ), δ ≤ e →
      (Real.sqrt (∫ k, raw c he hδ k ^ 2))⁻¹ ≤ A / δ ^ 12 := by
  have hc := length_pos c
  let V := 4 / 3 * Real.pi / (128 * c.length) ^ 3
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨(V ^ 4)⁻¹, inv_pos.mpr (pow_pos hV _), ?_⟩
  intro e δ he hδ hw
  let S : Set (Shell 8) := Set.pi univ (fun i => closedBall (seed c e i) (δ / (128*c.length)))
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => isClosed_closedBall.measurableSet
  have hv : volume S = ENNReal.ofReal ((V * δ^3)^8) := by
    rw [volume_pi_pi]
    have hi (i : Fin 8) : volume (closedBall (seed c e i) (δ / (128*c.length))) =
        ENNReal.ofReal (V * δ^3) := by
      rw [EuclideanSpace.volume_closedBall_fin_three,
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ δ / (128*c.length)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (δ / (128*c.length)) ^ 3)]
      congr 1
      unfold V
      ring
    simp_rw [hi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity : 0 ≤ V * δ^3)]
  let f (k : Shell 8) := raw c he hδ k ^ 2
  have hraw : Continuous (raw c he hδ) := (raw_smooth c he hδ).continuous
  have hcomp : HasCompactSupport (raw c he hδ) := raw_compact c he hδ
  have hfcont : Continuous f := hraw.pow 2
  have hfcomp : HasCompactSupport f := hcomp.comp_left (g := fun t : ℝ => t^2) (by simp)
  have hf : Integrable f (volume : Measure (Shell 8)) := hfcont.integrable_of_hasCompactSupport hfcomp
  have hmono : (∫ k in S, f k) ≤ ∫ k, f k :=
    integral_mono_measure (Measure.restrict_le_self (s := S))
      (ae_of_all (μ := volume) fun k => sq_nonneg (raw c he hδ k)) hf
  have hfS : (∫ k in S, f k) = (V * δ^3)^8 := by
    calc
      _ = ∫ _k in S, (1 : ℝ) := by
        apply setIntegral_congr_fun hS
        intro k hk
        have hone := raw_one_near_seed c he hδ hw (fun i => by
          have hi := hk i (mem_univ i)
          rw [Metric.mem_closedBall, dist_eq_norm] at hi
          exact hi)
        simp [f, hone]
      _ = _ := by rw [setIntegral_const, Measure.real, hv, ENNReal.toReal_ofReal (by positivity)]; simp
  have hZ : (V * δ^3)^8 ≤ ∫ k, raw c he hδ k ^ 2 := by
    rw [hfS] at hmono
    exact hmono
  have hsq : (V^4 * δ^12)^2 = (V * δ^3)^8 := by ring
  have hsqrt : V^4 * δ^12 ≤ Real.sqrt (∫ k, raw c he hδ k ^ 2) := by
    calc
      _ = Real.sqrt ((V^4 * δ^12)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (hsq.trans_le hZ)
  exact (inv_anti₀ (by positivity) hsqrt).trans_eq (by ring)

end QG.Scalar.Microscopic.PhysicalHardShellNormalization
