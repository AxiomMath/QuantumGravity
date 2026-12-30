import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeSeries
import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeQuadratic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Monotone regularized integrals and exhaustion by finite spectral tests. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory.RelativeVariational

def regularization (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem regularization_pos (n : ℕ) : 0 < regularization n := by
  unfold regularization
  positivity

theorem regularization_tendsto : Tendsto regularization atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

private theorem regularization_antitone : Antitone regularization := by
  intro n m h
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right h 1)

def regularizedKernel (p q x ε : ℝ) : ℝ :=
  (p - q)^2 * (1 - x) / (denominator p q x + ε)

private theorem kernel_measurable (p q ε : ℝ) :
    Measurable (fun x => ENNReal.ofReal (regularizedKernel p q x ε)) := by
  unfold regularizedKernel denominator
  fun_prop

private theorem kernel_monotone {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Monotone (fun n => ENNReal.ofReal (regularizedKernel p q x (regularization n))) := by
  intro m n hmn
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))
  · exact add_pos_of_nonneg_of_pos (denominator_nonneg hp hq hx) (regularization_pos n)
  · exact add_le_add le_rfl (regularization_antitone hmn)

theorem denominator_pos {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : x ∈ Ioo (0 : ℝ) 1) (h : p ≠ 0 ∨ q ≠ 0) : 0 < denominator p q x := by
  rw [show denominator p q x = p * x + q * (1 - x) by unfold denominator; ring]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) hx.1)
      (mul_nonneg hq (sub_nonneg.mpr hx.2.le))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp hx.1.le)
      (mul_pos (lt_of_le_of_ne hq (Ne.symm h)) (sub_pos.mpr hx.2))

private theorem kernel_tendsto {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => ENNReal.ofReal (regularizedKernel p q x (regularization n)))
      atTop (𝓝 (ENNReal.ofReal (scalarKernel p q x))) := by
  by_cases h : p = 0 ∧ q = 0
  · simp [h.1, h.2, regularizedKernel, scalarKernel]
  · have hd := denominator_pos hp hq hx (not_and_or.mp h)
    have ht : Tendsto (fun n => denominator p q x + regularization n) atTop
        (𝓝 (denominator p q x)) := by simpa only [add_zero] using regularization_tendsto.const_add _
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div ht hd.ne')

/-- The positive scalar relative contribution is the supremum of the
regularized compact-interval integrals, including in the infinite edge case. -/
theorem scalar_regularized_iSup {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (⨆ n : ℕ, ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (regularizedKernel p q x (regularization n))) = massRelative p q := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have ha : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hm : ∀ᵐ x ∂μ, Monotone fun n => ENNReal.ofReal (regularizedKernel p q x (regularization n)) :=
    ha.mono fun _ hx => kernel_monotone hp hq ⟨hx.1.le, hx.2.le⟩
  change (⨆ n : ℕ, ∫⁻ x, _ ∂μ) = _
  rw [← scalar_integral hp hq]
  change (⨆ n : ℕ, ∫⁻ x, _ ∂μ) = ∫⁻ x, _ ∂μ
  rw [← lintegral_iSup' (fun n => (kernel_measurable p q (regularization n)).aemeasurable) hm]
  apply lintegral_congr_ae
  filter_upwards [hm, ha] with x hmono hx
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) (kernel_tendsto hp hq hx)

def finiteRegularizedIntegral {β : Type*} (S : Finset β) (p q c : β → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (0 : ℝ) 1, ∑ i ∈ S,
    ENNReal.ofReal (c i) * ENNReal.ofReal (regularizedKernel (p i) (q i) x (regularization n))

/-- Finite spectral tests exhaust the complete spectral series, with a single
regularization level for each finite test. -/
theorem spectral_series_finite_regularized {β : Type*} (p q c : β → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑' i, spectralTerm (p i) (q i) (c i)) =
      ⨆ S : Finset β, ⨆ n : ℕ, finiteRegularizedIntegral S p q c n := by
  rw [ENNReal.tsum_eq_iSup_sum]
  congr 1
  funext S
  let g (i : β) (n : ℕ) : ℝ≥0∞ := ∫⁻ x in Ioo (0 : ℝ) 1,
    ENNReal.ofReal (regularizedKernel (p i) (q i) x (regularization n))
  have hg (i : β) : Monotone (g i) := by
    intro a b hab
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
    exact kernel_monotone (hp i) (hq i) ⟨hx.1.le,hx.2.le⟩ hab
  have hlim (i : β) : Tendsto (g i) atTop (𝓝 (massRelative (p i) (q i))) := by
    rw [← scalar_regularized_iSup (hp i) (hq i)]
    exact tendsto_atTop_iSup (hg i)
  have hadd (n : ℕ) : finiteRegularizedIntegral S p q c n =
      ∑ i ∈ S, ENNReal.ofReal (c i) * g i n := by
    unfold finiteRegularizedIntegral
    rw [lintegral_finsetSum S (f := fun i x => ENNReal.ofReal (c i) *
      ENNReal.ofReal (regularizedKernel (p i) (q i) x (regularization n)))
      (fun i _ => measurable_const.mul (kernel_measurable _ _ _))]
    exact Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (kernel_measurable _ _ _)
  have hmon : Monotone (finiteRegularizedIntegral S p q c) := by
    intro a b hab
    rw [hadd, hadd]
    exact Finset.sum_le_sum fun i _ => by gcongr; exact hg i hab
  have ht : Tendsto (finiteRegularizedIntegral S p q c) atTop
      (𝓝 (∑ i ∈ S, spectralTerm (p i) (q i) (c i))) := by
    rw [show finiteRegularizedIntegral S p q c =
      (fun n => ∑ i ∈ S, ENNReal.ofReal (c i) * g i n) from funext hadd]
    exact tendsto_finsetSum S fun i _ =>
      ((ENNReal.continuous_const_mul (a := ENNReal.ofReal (c i)) ENNReal.ofReal_ne_top).tendsto
        (massRelative (p i) (q i))).comp (hlim i)
  exact tendsto_nhds_unique ht (tendsto_atTop_iSup hmon)

end QG.Scalar.Laboratory.RelativeVariational
