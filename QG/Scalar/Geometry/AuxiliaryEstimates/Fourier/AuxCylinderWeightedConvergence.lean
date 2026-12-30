import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The strong limit of uniformly bounded Galerkin states keeps the high
weight and converges uniformly in every strictly lower cylindrical norm. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderWeightedMode_measurable_of_pair from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutReadoutTail
open private weightedCut_enorm cutWeightBound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

local notation "W[" s "]" => fun v : CylinderL2 =>
  cylinderWeightedMode s (fun l k => v (l,k))

private theorem weightedCylinder_measurable (s : ℕ) (v : CylinderL2) :
    Measurable (W[s] v) :=
  cylinderWeightedMode_measurable_of_pair s (Lp.stronglyMeasurable v).measurable

private theorem weightedCylinder_add (s : ℕ) (u v : CylinderL2) :
    W[s] (u + v) =ᵐ[phaseFrequencyMeasure] W[s] u + W[s] v := by
  filter_upwards [Lp.coeFn_add u v] with p hp
  simp only [cylinderWeightedMode, Pi.add_apply]
  rw [hp, Pi.add_apply, mul_add]

private theorem weightedCylinder_sub (s : ℕ) (u v : CylinderL2) :
    W[s] (u - v) =ᵐ[phaseFrequencyMeasure] W[s] u - W[s] v := by
  filter_upwards [Lp.coeFn_sub u v] with p hp
  simp only [cylinderWeightedMode, Pi.sub_apply]
  rw [hp, Pi.sub_apply, mul_sub]

/-- The top weighted bound survives strong convergence in the unweighted
space, for the actual limit density. The bound is independent of cutoff. -/
theorem cylinderWeightedNorm_le_of_tendsto (s : ℕ) {u : ℕ → CylinderL2} {v : CylinderL2}
    (hu : Tendsto u atTop (𝓝 v)) {A : ℝ≥0∞}
    (hA : ∀ᶠ n in atTop, eLpNorm (W[s] (u n)) 2 phaseFrequencyMeasure ≤ A) :
    eLpNorm (W[s] v) 2 phaseFrequencyMeasure ≤ A := by
  have hMeasure : TendstoInMeasure phaseFrequencyMeasure (fun n => ⇑(u n)) atTop (⇑v) :=
    tendstoInMeasure_of_tendsto_Lp hu
  obtain ⟨ns,hns,hAe⟩ := hMeasure.exists_seq_tendsto_ae
  apply Lp.eLpNorm_le_of_ae_tendsto (hns.tendsto_atTop.eventually hA)
    (fun n => (weightedCylinder_measurable s (u (ns n))).aestronglyMeasurable)
    (weightedCylinder_measurable s v).aestronglyMeasurable
  filter_upwards [hAe] with p hp
  exact hp.const_mul _

private theorem cylinderWeightedNorm_le_cut_add_tail (s h k : ℕ) (v : CylinderL2) :
    eLpNorm (W[s] v) 2 phaseFrequencyMeasure ≤
      ‖cutWeightBound s k‖ₑ * ‖v‖ₑ +
        ENNReal.ofReal (((1 + (k : ℝ)^2)^h)⁻¹) *
          eLpNorm (W[s+h] v) 2 phaseFrequencyMeasure := by
  have he : cylinderCut k v + (v - cylinderCut k v) = v := by abel
  have hAdd := weightedCylinder_add s (cylinderCut k v) (v - cylinderCut k v)
  rw [he] at hAdd
  rw [eLpNorm_congr_ae hAdd]
  apply (eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans
  apply add_le_add (weightedCut_enorm s k v)
  have hNeg : W[s] (v - cylinderCut k v) =ᵐ[phaseFrequencyMeasure]
      -(W[s] (cylinderCut k v - v)) := by
    filter_upwards [weightedCylinder_sub s v (cylinderCut k v),
      weightedCylinder_sub s (cylinderCut k v) v] with p hp hq
    rw [hp, Pi.neg_apply, hq, Pi.sub_apply, Pi.sub_apply, neg_sub]
  rw [eLpNorm_congr_ae hNeg, eLpNorm_neg]
  exact eLpNorm_cylinderWeightedMode_cut_sub_le k s h v

/-- Uniform convergence in cylindrical L² and a uniform top bound give
uniform lower-order convergence throughout the same date set. This
estimate applies to the unprojected differences of the actual states. -/
theorem eventually_cylinderWeightedNorm_sub_lt_of_uniform
    {T : Set ℝ} {u : ℕ → ℝ → CylinderL2} {v : ℝ → CylinderL2}
    (hu : TendstoUniformlyOn u v atTop T) (s h : ℕ) (hh : h ≠ 0)
    {A : ℝ≥0∞} (hA : A < ∞)
    (hHigh : ∀ᶠ n in atTop, ∀ t ∈ T, eLpNorm (W[s+h] (u n t)) 2 phaseFrequencyMeasure ≤ A) :
    ∀ ε > (0 : ℝ≥0∞), ∀ᶠ n in atTop, ∀ t ∈ T,
      eLpNorm (W[s] (u n t - v t)) 2 phaseFrequencyMeasure < ε := by
  intro ε hε
  have hV (t : ℝ) (ht : t ∈ T) := cylinderWeightedNorm_le_of_tendsto (s+h)
    (hu.tendsto_at ht) (hHigh.mono fun _ hn => hn t ht)
  have hPow : Tendsto (fun k : ℕ => (1 + (k : ℝ)^2)^h) atTop atTop :=
    (tendsto_pow_atTop hh).comp (tendsto_atTop_add_const_left _ 1
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop))
  have hTail : Tendsto (fun k : ℕ => ENNReal.ofReal (((1 + (k : ℝ)^2)^h)⁻¹) * (A + A))
      atTop (𝓝 0) := by
    have hMul : ContinuousAt (fun x : ℝ≥0∞ => (A + A) * x) 0 :=
      (ENNReal.continuous_const_mul (ENNReal.add_ne_top.mpr ⟨hA.ne,hA.ne⟩)).continuousAt
    have h₀ : Tendsto (fun k : ℕ => ENNReal.ofReal (((1 + (k : ℝ)^2)^h)⁻¹))
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atTop_zero.comp hPow)
    simpa only [mul_zero, zero_mul, Function.comp_def, mul_comm (A+A)] using hMul.tendsto.comp h₀
  let e := min 1 ε / 2
  have he : 0 < e := ENNReal.div_pos (ne_of_gt (lt_min (by simp) hε)) (by simp)
  have heε : e + e ≤ ε := (ENNReal.add_halves _).trans_le (min_le_right _ _)
  obtain ⟨k,hk⟩ := (hTail.eventually_lt_const he).exists
  have hcont : ContinuousAt (fun x : ℝ => ‖cutWeightBound s k‖ₑ * ENNReal.ofReal x) 0 :=
    (ENNReal.continuous_const_mul enorm_ne_top).continuousAt.comp ENNReal.continuous_ofReal.continuousAt
  obtain ⟨δ,hδ,hδe⟩ := Metric.eventually_nhds_iff.mp
    (hcont.tendsto (Iio_mem_nhds (show ‖cutWeightBound s k‖ₑ * ENNReal.ofReal 0 < e by
      simpa only [ENNReal.ofReal_zero, mul_zero] using he)))
  filter_upwards [hHigh, (Metric.tendstoUniformlyOn_iff.mp hu) δ hδ] with n hn hClose t ht
  let d := u n t - v t
  have hd : eLpNorm (W[s+h] d) 2 phaseFrequencyMeasure ≤ A + A := by
    dsimp only [d]
    rw [eLpNorm_congr_ae (weightedCylinder_sub (s+h) _ _)]
    exact (eLpNorm_sub_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans
        (add_le_add (hn _ ht) (hV _ ht))
  have hd₀ : dist ‖d‖ 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg d)]
    change ‖u n t - v t‖ < δ
    rw [← dist_eq_norm, dist_comm]
    exact hClose t ht
  have hFirst : ‖cutWeightBound s k‖ₑ * ‖d‖ₑ < e := by
    simpa only [ofReal_norm, mem_Iio] using hδe hd₀
  refine (cylinderWeightedNorm_le_cut_add_tail s h k d).trans_lt ?_
  exact (ENNReal.add_lt_add hFirst ((mul_le_mul' le_rfl hd).trans_lt hk)).trans_le heε

end QG.Scalar.Geometry.AuxiliaryPrice
