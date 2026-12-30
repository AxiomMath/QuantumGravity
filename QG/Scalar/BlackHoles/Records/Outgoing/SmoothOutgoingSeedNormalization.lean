import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A polynomial normalization bound from the antipodal seed. -/

noncomputable section

set_option maxHeartbeats 1500000

open Set Filter MeasureTheory Metric
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH
open private unitBump orderedProfile orderedProfile_nonneg profile_compact from QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardPacket

private theorem small_unitBump_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ ≤ 1/2) : unitBump v = 1 := by
  have h := mul_nonneg (show 0 ≤ 1/2 - ‖v‖ by linarith) (show 0 ≤ 1/2 + ‖v‖ by positivity)
  exact Real.smoothTransition.one_of_one_le (by nlinarith only [h])

private def seed (c : Constants) (m : ℝ) : Shell 8 :=
  let e : Space3 := EuclideanSpace.single (0 : Fin 3) (m / (8*c.length))
  fun j => Fin.addCases (motive := fun _ => Space3) (fun _ : Fin 4 => e) (fun _ : Fin 4 => -e) j

private theorem seed_radial (c : Constants) {m : ℝ} (hm : 0 < m) (j : Fin 8) :
    frequency c (seed c m j) = m / 8 := by
  let e : Space3 := EuclideanSpace.single (0 : Fin 3) (m / (8*c.length))
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have he : frequency c e = m / 8 := by
    rw [frequency, show ‖e‖ = ‖m / (8*c.length)‖ from PiLp.norm_single 2 (fun _ => ℝ) _ _,
      Real.norm_of_nonneg (div_nonneg hm.le (by positivity))]
    field_simp
  refine Fin.addCases (motive := fun i : Fin (4+4) => frequency c (seed c m i) = m / 8)
    (fun _ => ?_) (fun _ => ?_) j
  · simpa only [seed, Fin.addCases_left] using he
  · have hn : frequency c (-e) = frequency c e := by simp [frequency]
    simpa only [seed, Fin.addCases_right] using hn.trans he

private theorem ordered_one_near_seed (c : Constants) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    {k : Shell 8} (hk : ∀ i, ‖k i - seed c m i‖ ≤ δ / (4*c.length)) :
    orderedProfile c m δ k = 1 := by
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hleg (i : Fin 8) : legBump c m δ (k i) = 1 := by
    apply small_unitBump_one
    have h : |frequency c (k i) - m / 8| ≤ δ / 4 := by
      rw [← seed_radial c hm i, frequency, frequency, ← mul_sub, abs_mul, abs_of_pos hc]
      have hd := mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (hk i)) hc.le
      refine hd.trans_eq ?_
      field_simp
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hδ]
    apply (div_le_iff₀ hδ).mpr
    linarith
  have hpair (a : Fin 4) : pairMomentumBump c δ (k (Fin.castAdd 4 a)) (k (Fin.natAdd 4 a)) = 1 := by
    apply small_unitBump_one
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hc.le hδ.le)]
    have hseed : seed c m (Fin.castAdd 4 a) + seed c m (Fin.natAdd 4 a) = 0 := by
      simp only [seed, Fin.addCases_left, Fin.addCases_right, add_neg_cancel]
    have hsum : k (Fin.castAdd 4 a) + k (Fin.natAdd 4 a) =
        (k (Fin.castAdd 4 a) - seed c m (Fin.castAdd 4 a)) +
          (k (Fin.natAdd 4 a) - seed c m (Fin.natAdd 4 a)) := by
      rw [← add_sub_add_comm, hseed, sub_zero]
    have hb := (norm_add_le _ _).trans (add_le_add (hk (Fin.castAdd 4 a)) (hk (Fin.natAdd 4 a)))
    rw [← hsum] at hb
    refine (mul_le_mul_of_nonneg_left hb (div_nonneg hc.le hδ.le)).trans_eq ?_
    field_simp
    ring
  unfold orderedProfile
  exact Finset.prod_eq_one fun a _ => by dsimp only; rw [hleg, hleg, hpair, mul_one, mul_one]

private theorem profile_ge_one_near_seed (c : Constants) {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    {k : Shell 8} (hk : ∀ i, ‖k i - seed c m i‖ ≤ δ / (4*c.length)) :
    1 ≤ profile c m δ k := by
  let f (π : Equiv.Perm (Fin 8)) := orderedProfile c m δ (k ∘ π)
  calc
    1 = orderedProfile c m δ k := (ordered_one_near_seed c hm hδ hk).symm
    _ ≤ profile c m δ k := by
      change f (Equiv.refl (Fin 8)) ≤ ∑ π, f π
      exact Finset.single_le_sum (f := f)
        (fun π _ => orderedProfile_nonneg c m δ (k ∘ π)) (Finset.mem_univ (Equiv.refl (Fin 8)))

/-- A fixed neighborhood of the antipodal seed gives a sufficient
polynomial bound for the normalization of the exact centered profile.
Here w is the dilated momentum width. -/
theorem centered_normalization_polynomial (c : Constants) :
    ∃ C > 0, ∀ {m δ s α : ℝ}, 0 < δ → δ < m/8 → 0 < s → 0 ≤ α →
      (∫ k : Shell 8, (α * profile c m δ (s⁻¹ • k)) ^ 2) = 1 →
      α ≤ C / (s * δ) ^ 12 := by
  have hc : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let C₀ := 4 / 3 * Real.pi / (4 * c.length) ^ 3
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨(C₀ ^ 4)⁻¹, inv_pos.mpr (pow_pos hC₀ _), ?_⟩
  intro m δ s α hδ hm hs hα hnorm
  let w := s * δ
  have hw : 0 < w := mul_pos hs hδ
  let S : Set (Shell 8) := Set.pi univ (fun i => closedBall (s • seed c m i) (w / (4*c.length)))
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => isClosed_closedBall.measurableSet
  have hv : (volume : Measure (Shell 8)) S = ENNReal.ofReal ((C₀ * w^3)^8) := by
    rw [volume_pi_pi]
    have he (i : Fin 8) :
        (volume : Measure Space3) (closedBall (s • seed c m i) (w / (4*c.length))) =
          ENNReal.ofReal (C₀ * w^3) := by
      rw [EuclideanSpace.volume_closedBall_fin_three]
      rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ w / (4*c.length)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (w / (4*c.length)) ^ 3)]
      congr 1
      unfold C₀
      ring
    simp_rw [he]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity : 0 ≤ C₀ * w^3)]
  let G := fun k : Shell 8 => α * profile c m δ (s⁻¹ • k)
  have hg : Integrable (fun k => (G k)^2) := by
    have hscale : Continuous (fun k : Shell 8 => s⁻¹ • k) :=
      (continuous_id : Continuous (id : Shell 8 → Shell 8)).const_smul (s⁻¹ : ℝ)
    have hcont : Continuous G :=
      continuous_const.mul ((profile_smooth c hδ hm).continuous.comp hscale)
    have hcomp : HasCompactSupport G := ((profile_compact c hδ).comp_smul (inv_ne_zero hs.ne')).mul_left
    exact (hcont.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hcomp.mul_left (f := G))
  have hle : ENNReal.ofReal (α^2) * volume S ≤ 1 := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    refine (lintegral_mono_ae (g := fun k => ENNReal.ofReal (G k ^ 2)) ((ae_restrict_iff' hS).mpr (ae_of_all _ ?_))).trans ?_
    · intro k hk
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ hα _ 2
      apply le_mul_of_one_le_right hα
      apply profile_ge_one_near_seed c (by linarith) hδ
      intro i
      have hki := hk i (mem_univ i)
      rw [mem_closedBall, dist_eq_norm] at hki
      have he : (s⁻¹ • k) i - seed c m i = s⁻¹ • (k i - s • seed c m i) := by
        rw [Pi.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      refine (mul_le_mul_of_nonneg_left hki (inv_nonneg.mpr hs.le)).trans_eq ?_
      unfold w
      field_simp
    · have hl : (∫⁻ k, ENNReal.ofReal ((G k)^2)) = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ => sq_nonneg _)]
        change ENNReal.ofReal (∫ k : Shell 8, (α * profile c m δ (s⁻¹ • k)) ^ 2) = 1
        rw [hnorm, ENNReal.ofReal_one]
      calc
        _ ≤ ∫⁻ k, ENNReal.ofReal (G k ^ 2) := by
          simpa only [Measure.restrict_univ] using
            lintegral_mono_set (μ := volume) (f := fun k => ENNReal.ofReal ((G k)^2)) (subset_univ S)
        _ = 1 := hl
  rw [hv, ← ENNReal.ofReal_mul (sq_nonneg α), ← ENNReal.ofReal_one] at hle
  have hp : α^2 * (C₀ * w^3)^8 ≤ 1 := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hle
  have hsq : (α * C₀^4 * w^12)^2 ≤ 1 := by nlinarith only [hp]
  have hnorm' : α * C₀^4 * w^12 ≤ 1 := by
    nlinarith only [hsq, mul_nonneg (mul_nonneg hα (pow_nonneg hC₀.le 4)) (pow_nonneg hw.le 12)]
  rw [le_div_iff₀ (pow_pos hw _), ← one_div, le_div_iff₀ (pow_pos hC₀ _)]
  convert hnorm' using 1
  ring

end QG.Scalar.Records.SmoothOutgoingHard
