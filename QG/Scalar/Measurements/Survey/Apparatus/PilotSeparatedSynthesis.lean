import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Separated spatial and spectral multiplication in a whole Fourier synthesis. -/

noncomputable section

open MeasureTheory Filter
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.NativePilotAdmission

variable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]

theorem fourierSum_norm_sq (e : I → Lp ℂ 2 μ) (h : Orthonormal ℂ e) (c : I → ℂ) :
    ‖∑ i, c i • e i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  have hh := h.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at hh
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_pow]
  simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.conj_mul', Complex.sq_norm] using hh

private theorem fourierSum_norm_le (e : I → Lp ℂ 2 μ) (h : Orthonormal ℂ e)
    (c m : I → ℂ) {B : ℝ} (hB : 0 ≤ B) (hm : ∀ i, ‖m i‖ ≤ B) :
    ‖∑ i, (c i * m i) • e i‖ ≤ B * Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [fourierSum_norm_sq e h, mul_pow, Real.sq_sqrt (by positivity), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul, mul_pow, mul_comm]
    gcongr
    exact hm i

private theorem mulFourier_memLp (q : X → ℂ) (hq : AEStronglyMeasurable q μ)
    {A : ℝ} (hA : ∀ᵐ x ∂μ, ‖q x‖ ≤ A) (u : Lp ℂ 2 μ) :
    MemLp (fun x => q x * u x) 2 μ := by
  refine ((Lp.memLp u).norm.const_mul A).mono' (hq.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [hA] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def separatedFourierTerm (u : Lp ℂ 2 μ) (q : X → ℂ)
    (hq : AEStronglyMeasurable q μ) {A : ℝ} (hA : ∀ᵐ x ∂μ, ‖q x‖ ≤ A) : Lp ℂ 2 μ :=
  (mulFourier_memLp q hq hA u).toLp _

theorem separatedFourierTerm_ae (u : Lp ℂ 2 μ) (q : X → ℂ)
    (hq : AEStronglyMeasurable q μ) {A : ℝ} (hA : ∀ᵐ x ∂μ, ‖q x‖ ≤ A) :
    separatedFourierTerm u q hq hA =ᵐ[μ] fun x => q x * u x :=
  (mulFourier_memLp q hq hA u).coeFn_toLp

theorem separatedFourierTerm_norm (u : Lp ℂ 2 μ) (q : X → ℂ)
    (hq : AEStronglyMeasurable q μ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ A) : ‖separatedFourierTerm u q hq hb‖ ≤ A * ‖u‖ := by
  have hnorm : ‖A • u‖ = A * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hA]
  rw [← hnorm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [separatedFourierTerm_ae u q hq hb, Lp.coeFn_smul A u, hb] with x hx hy hz
  change ‖separatedFourierTerm u q hq hb x‖ ≤ ‖(A • u) x‖
  rw [hx, hy, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hA, norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- Only the sum over the spatial/spectral factors enters the constant.
The mode index occurs exclusively in the Euclidean coefficient norm. -/
theorem separatedFourierSynthesis_bound {J : Type*} [Fintype J]
    (e : I → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (c : I → ℂ)
    (q : J → X → ℂ) (m : J → I → ℂ) (A B : J → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hq : ∀ j, AEStronglyMeasurable (q j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, ‖q j x‖ ≤ A j)
    (hm : ∀ j i, ‖m j i‖ ≤ B j) :
    ‖∑ j, separatedFourierTerm (∑ i, (c i * m j i) • e i) (q j) (hq j) (hb j)‖ ≤
      (∑ j, A j * B j) * Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
  calc
    _ ≤ ∑ j, ‖separatedFourierTerm (∑ i, (c i * m j i) • e i) (q j) (hq j) (hb j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, A j * (B j * Real.sqrt (∑ i, ‖c i‖ ^ 2)) :=
      Finset.sum_le_sum fun j _ =>
        (separatedFourierTerm_norm _ _ _ (hA j) _).trans
          (mul_le_mul_of_nonneg_left (fourierSum_norm_le e he c (m j) (hB j) (hm j)) (hA j))
    _ = _ := by simp_rw [← mul_assoc, Finset.sum_mul]

/-- The same bound when the error is specified by an almost-everywhere
identity of the unbundled functions. -/
theorem separatedFourierError_bound {J : Type*} [Fintype J]
    (e : I → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (f : I → X → ℂ)
    (hf : ∀ i, e i =ᵐ[μ] f i) (c : I → ℂ) (v : Lp ℂ 2 μ)
    (q : J → X → ℂ) (m : J → I → ℂ) (A B : J → ℝ)
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hq : ∀ j, AEStronglyMeasurable (q j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, ‖q j x‖ ≤ A j)
    (hm : ∀ j i, ‖m j i‖ ≤ B j)
    (profile : ∀ᵐ x ∂μ, v x = ∑ i, (c i * (∑ j, q j x * m j i)) * f i x) :
    ‖v‖ ≤ (∑ j, A j * B j) * Real.sqrt (∑ i, ‖c i‖ ^ 2) := by
  classical
  let u (j : J) := ∑ i, (c i * m j i) • e i
  let t (j : J) := separatedFourierTerm (u j) (q j) (hq j) (hb j)
  have hu (j : J) : u j =ᵐ[μ] fun x => ∑ i, (c i * m j i) * f i x := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (c i * m j i) • e i),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i * m j i) (e i)), ae_all_iff.mpr hf]
      with x hx hs hw
    rw [show u j x = (∑ i, ⇑((c i * m j i) • e i)) x from hx, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hs i, Pi.smul_apply, hw i, smul_eq_mul]
  have ht (j : J) : t j =ᵐ[μ] fun x => q j x * (∑ i, (c i * m j i) * f i x) := by
    filter_upwards [separatedFourierTerm_ae (u j) (q j) (hq j) (hb j), hu j] with x hx hy
    exact hx.trans (congrArg (fun z => q j x * z) hy)
  have hv : v = ∑ j, t j := by
    apply Lp.ext
    filter_upwards [profile, Lp.coeFn_finsetSum Finset.univ t, ae_all_iff.mpr ht] with x hx hy hz
    rw [hx, hy, Finset.sum_apply]
    simp_rw [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hv]
  exact separatedFourierSynthesis_bound e he c q m A B hA hB hq hb hm


end QG.Scalar.Laboratory.NativePilotAdmission
