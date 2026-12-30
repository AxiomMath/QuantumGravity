import QG.Scalar.Measurements.Stations.Variation.StationLiftHalf
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Transport of the half-order Dirichlet estimate to the affine radius. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem liftAffine_deriv_continuousOn {S : Set ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ S, ContDiffAt ℝ 1 f s) : ContinuousOn (deriv f) S :=
  fun s hs => ((hf s hs).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt

/-- The affine Jacobian bounds transport both terms of the width-dependent
Dirichlet estimate with the same factor. -/
theorem StationWaveEdge.affine_half {B b K d N E : ℝ}
    (hb : 0 < b) (hB : 0 < B) (hK : 0 < K) (hd : 0 < d) (hN : 0 < N)
    {X k : ℝ → ℝ} (hX : StrictMonoOn X (Icc 0 B))
    (hReg : ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 X s)
    (h₀ : X 0 = 0) (h₁ : X B = b)
    (hJac : ∀ s ∈ Ioo 0 B, K⁻¹ ≤ deriv X s ∧ deriv X s ≤ K)
    (hk : StationWaveEdge b k)
    (he : (∫ x in (0:ℝ)..b, (deriv k x)^2 + d^2*(k x)^2) ≤ E) :
    StationWaveEdge B (k ∘ X) ∧
    let g := (Ioo 0 B).indicator (k ∘ X)
    ENNReal.ofReal (1/(2*Real.pi)) *
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((g z.1-g z.2)/(z.1-z.2))^2)) ≤
    ENNReal.ofReal (K * (N * (E / d^2) + N⁻¹ * E)) := by
  have hXC : ContinuousOn X (Icc 0 B) :=
    fun s hs => (hReg s hs).continuousAt.continuousWithinAt
  have hMaps : MapsTo X (Icc 0 B) (Icc 0 b) := by
    intro s hs
    exact ⟨h₀.ge.trans (hX.monotoneOn (left_mem_Icc.mpr hB.le) hs hs.1),
      (hX.monotoneOn hs (right_mem_Icc.mpr hB.le) hs.2).trans h₁.le⟩
  have hEdge : StationWaveEdge B (k ∘ X) :=
    ⟨fun s hs => (hk.regular _ (hMaps hs)).comp s (hReg s hs),
      by rw [Function.comp_apply, h₀, hk.left], by rw [Function.comp_apply, h₁, hk.right]⟩
  refine ⟨hEdge, ?_⟩
  have hImage : X '' Ioo 0 B = Ioo 0 b := by
    simpa only [h₀, h₁] using hXC.image_Ioo_of_strictMonoOn hB.le hX
  have hD (s : ℝ) (hs : s ∈ Ioo 0 B) :
      HasDerivWithinAt X (deriv X s) (Ioo 0 B) s :=
    (hReg s (Ioo_subset_Icc_self hs)).differentiableAt_one.hasDerivAt.hasDerivWithinAt
  have hChange (F : ℝ → ℝ) :
      (∫ x in (0:ℝ)..b, F x) = ∫ s in (0:ℝ)..B, deriv X s * F (X s) := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo, ← hImage,
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hD
        (hX.monotoneOn.mono Ioo_subset_Icc_self) F,
      intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo]
    rfl
  have hTransport {P F : ℝ → ℝ} (hP : ContinuousOn P (Icc 0 B))
      (hF : ContinuousOn F (Icc 0 b))
      (hPF : ∀ s ∈ Ioo 0 B, P s ≤ K * (deriv X s * F (X s))) :
      (∫ s in (0:ℝ)..B, P s) ≤ K * ∫ x in (0:ℝ)..b, F x := by
    rw [hChange F, ← intervalIntegral.integral_const_mul]
    have hQ := ((liftAffine_deriv_continuousOn hReg).mul (hF.comp hXC hMaps)).const_mul K
    exact intervalIntegral.integral_mono_on_of_le_Ioo hB.le
      (hP.intervalIntegrable_of_Icc hB.le) (hQ.intervalIntegrable_of_Icc hB.le) hPF
  have hValueC : ContinuousOn k (Icc 0 b) :=
    fun x hx => (hk.regular x hx).continuousAt.continuousWithinAt
  have hDerivC := liftAffine_deriv_continuousOn hk.regular
  have hValue :
      (∫ s in (0:ℝ)..B, ((k ∘ X) s)^2) ≤ K * ∫ x in (0:ℝ)..b, (k x)^2 := by
    refine hTransport ((hValueC.comp hXC hMaps).pow 2) (hValueC.pow 2) fun s hs => ?_
    have hScale : 1 ≤ K * deriv X s := by
      simpa [hK.ne'] using mul_le_mul_of_nonneg_left (hJac s hs).1 hK.le
    simpa only [Function.comp_apply, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hScale (sq_nonneg (k (X s)))
  have hDerivative :
      (∫ s in (0:ℝ)..B, (deriv (k ∘ X) s)^2) ≤
        K * ∫ x in (0:ℝ)..b, (deriv k x)^2 := by
    refine hTransport ((liftAffine_deriv_continuousOn hEdge.regular).pow 2)
      (hDerivC.pow 2) fun s hs => ?_
    have hs' := Ioo_subset_Icc_self hs
    have hChain := ((hk.regular _ (hMaps hs')).differentiableAt_one.hasDerivAt.comp s
      (hReg s hs').differentiableAt_one.hasDerivAt).deriv
    change (deriv (k ∘ X) s)^2 ≤ K * (deriv X s * (deriv k (X s))^2)
    rw [hChain, mul_pow]
    have hNonneg : 0 ≤ deriv X s := (inv_pos.mpr hK).le.trans (hJac s hs).1
    calc
      _ ≤ (deriv k (X s))^2 * (deriv X s * K) := by
        rw [pow_two (deriv X s)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJac s hs).2 hNonneg)
          (sq_nonneg _)
      _ = _ := by ring
  have hDerivInt : IntervalIntegrable (fun x => (deriv k x)^2) volume 0 b :=
    (hDerivC.pow 2).intervalIntegrable_of_Icc hb.le
  have hValueInt : IntervalIntegrable (fun x => d^2 * (k x)^2) volume 0 b :=
    ((hValueC.pow 2).const_mul (d^2)).intervalIntegrable_of_Icc hb.le
  rw [intervalIntegral.integral_add hDerivInt hValueInt, intervalIntegral.integral_const_mul] at he
  have hValueNonneg : 0 ≤ ∫ x in (0:ℝ)..b, (k x)^2 :=
    intervalIntegral.integral_nonneg hb.le (fun _ _ => sq_nonneg _)
  have hDerivNonneg : 0 ≤ ∫ x in (0:ℝ)..b, (deriv k x)^2 :=
    intervalIntegral.integral_nonneg hb.le (fun _ _ => sq_nonneg _)
  have hValueEnergy : (∫ x in (0:ℝ)..b, (k x)^2) ≤ E / d^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
    rw [mul_comm]
    exact (le_add_of_nonneg_left hDerivNonneg).trans he
  have hDerivEnergy : (∫ x in (0:ℝ)..b, (deriv k x)^2) ≤ E :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg d) hValueNonneg)).trans he
  have hHalf := hEdge.half hB (inv_pos.mpr hN)
  simp only [inv_inv] at hHalf
  refine hHalf.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ N * (K * (E / d^2)) + N⁻¹ * (K * E) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hValue.trans (mul_le_mul_of_nonneg_left hValueEnergy hK.le))
          hN.le)
        (mul_le_mul_of_nonneg_left (hDerivative.trans (mul_le_mul_of_nonneg_left hDerivEnergy hK.le))
          (inv_nonneg.mpr hN.le))
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
