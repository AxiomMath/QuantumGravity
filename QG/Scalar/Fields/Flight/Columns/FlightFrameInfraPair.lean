import QG.Scalar.Geometry.Dirichlet.Plancherel

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson

open scoped InnerProductSpace

theorem flight_frame_infra_pair (f u v : FourierLp) (g : Axis → FourierLp)
    (hg : ∀ i, ⇑(g i) =ᵐ[volume] derivWeight i f)
    (hv : ⇑v =ᵐ[volume] fun k => ‖k‖⁻¹ • u k) :
    ‖⟪f,u⟫_ℂ‖ ≤ (∑ i, ‖g i‖) * ‖v‖ := by
  let weight (k : Space3) := ‖k‖ • f k
  let magnitude (i : Axis) (k : Space3) := ‖g i k‖
  have hMagnitude (i : Axis) : MemLp (magnitude i) 2 volume := (Lp.memLp (g i)).norm
  have hSum : MemLp (∑ i, magnitude i) 2 volume :=
    memLp_finsetSum Finset.univ fun i _ => hMagnitude i
  have hDom : ∀ᵐ k ∂volume, ‖weight k‖ ≤ (∑ i, magnitude i) k := by
    filter_upwards [ae_all_iff.mpr hg] with k hk
    have hAxes : ‖k‖ ≤ ∑ i : Axis, ‖k i‖ := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    rw [Finset.sum_apply]
    change ‖‖k‖ • f k‖ ≤ ∑ i : Axis, ‖g i k‖
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg k)]
    calc
      ‖k‖ * ‖f k‖ ≤ (∑ i : Axis, ‖k i‖) * ‖f k‖ :=
        mul_le_mul_of_nonneg_right hAxes (norm_nonneg _)
      _ = ∑ i : Axis, ‖g i k‖ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [show g i k = derivWeight i f k from hk i]
        simp only [derivWeight, norm_mul, Complex.norm_I, Complex.norm_real, mul_one]
  have hWeight : MemLp weight 2 volume := hSum.mono'
    (continuous_norm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)) hDom
  let W : FourierLp := hWeight.toLp weight
  have hNorm : ‖W‖ ≤ ∑ i, ‖g i‖ := by
    change ‖hWeight.toLp weight‖ ≤ _
    rw [Lp.norm_toLp]
    calc
      lpNorm weight 2 volume ≤ lpNorm (∑ i, magnitude i) 2 volume := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono hSum.eLpNorm_ne_top
          (eLpNorm_mono_ae_real hWeight.aestronglyMeasurable hDom)
      _ ≤ ∑ i, lpNorm (magnitude i) 2 volume :=
        lpNorm_sum_le (fun i _ => hMagnitude i) (by norm_num)
      _ = ∑ i, ‖g i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [magnitude, lpNorm_norm (Lp.aestronglyMeasurable (g i)), Lp.norm_def]
        rfl
  have hPair : ⟪f, u⟫_ℂ = ⟪W, v⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hWeight.coeFn_toLp, hv, Measure.ae_ne (volume : Measure Space3) 0]
      with k hWk hvk hk
    rw [show W k = ‖k‖ • f k from hWk, show v k = ‖k‖⁻¹ • u k from hvk]
    simp only [RCLike.inner_apply', Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hCancel : (‖k‖ : ℂ) * ((‖k‖⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk)
    calc
      _ = 1 * (conj (f k) * u k) := (one_mul _).symm
      _ = _ := by rw [← hCancel]; ring
  rw [hPair]
  exact (norm_inner_le_norm W v).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg v))

end QG.Scalar.Fields
