import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickValue
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickJets
import QG.ScalarModel.BlackHoles.ClockScale

/-! First-order comparison on the scalar coordinates of the registered covariance. -/

noncomputable section

set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson
open Canonical.BH
open QG.Scalar.Geometry
open NativeAntiWickCoherent (MeshSpace label)
open NativeGaussianComparison (average)
open NativeGaussianMoments (gaussian)
open NativeAntiWickJets (middleExpectation)
open QG.Scalar.Fields (regularModeLaplacian regularFitLocalSymbol regularFitLocalSymbol_integrable
  regularCoherentIntegral regularCoherentIntegral_antiWick regularModeLaplacian_contDiff
  regularModeLaplacian_hasCompactSupport regularCoherentIntegral_compact_middle_bias
  regularCoherentIntegral_compact_middle_jet_bias)

private theorem scalarMiddleRadius_pos (j : ℕ) : 0 < r j := by unfold r; positivity

def nativeScalarHeatSymbol (P : DS.Modes) (j : ℕ) (b : MeshSpace P → ℝ) : MeshSpace P → ℝ :=
  regularFitLocalSymbol P (r j) b

def nativeScalarHeatAverage (P : DS.Modes) (j : ℕ) (b : MeshSpace P → ℝ) : MeshSpace P → ℝ :=
  average (gaussian P) (r j)⁻¹ (nativeScalarHeatSymbol P j b)

theorem nativeScalarHeatSymbol_continuous {P : DS.Modes} (j : ℕ) {b : MeshSpace P → ℝ}
    (hb : ContDiff ℝ 3 b) : Continuous (nativeScalarHeatSymbol P j b) := by
  have hL : ContDiff ℝ 1 (regularModeLaplacian P b) :=
    regularModeLaplacian_contDiff P (k := 1) (by norm_num; exact hb)
  exact hb.continuous.sub (continuous_const.mul hL.continuous)

theorem nativeScalarHeatSymbol_compact {P : DS.Modes} (j : ℕ) {b : MeshSpace P → ℝ}
    (hc : HasCompactSupport b) : HasCompactSupport (nativeScalarHeatSymbol P j b) :=
  hc.sub ((regularModeLaplacian_hasCompactSupport P hc).mul_left (f := fun _ => ((r j)^2)⁻¹))

/-- The prices certify the middle Gaussian, in the original coefficient plane. Compact
support gives finite prices separately at every stage. Uniform growth of these prices is a
separate estimate. -/
structure ScalarMiddlePrices (P : DS.Modes) (j : ℕ) (b : MeshSpace P → ℝ) where
  value : ℝ
  first : ℝ
  value_nonneg : 0 ≤ value
  first_nonneg : 0 ≤ first
  smooth : ContDiff ℝ 1 (nativeScalarHeatAverage P j b)
  value_bound : ∀ q, |nativeScalarHeatAverage P j b q - b q| ≤ (r j)⁻¹ ^ 2 * value
  first_bound : ∀ q, ‖fderiv ℝ (nativeScalarHeatAverage P j b) q - fderiv ℝ b q‖ ≤
    (r j)⁻¹ ^ 2 * first

open private vector_valid from QG.Scalar.Geometry.CalibrationNative.NativeAntiWickCoherent

/-- The norm, first derivative and diagonal estimates use the same heat-corrected symbol,
with width one over the radius. -/
theorem scalarMiddlePrices_nonempty {H : Hilbert} (S : Sectors H)
    (P : DS.Modes) (j : ℕ) (b : MeshSpace P → ℝ) (hb : ContDiff ℝ 3 b)
    (hc : HasCompactSupport b) : Nonempty (ScalarMiddlePrices P j b) := by
  have hj : r j ≠ 0 := (scalarMiddleRadius_pos j).ne'
  have hb₂ : ContDiff ℝ 2 b := hb.of_le (by norm_num)
  let T := regularCoherentIntegral S P _ (regularFitLocalSymbol_integrable P hj hb₂ hc)
  let W := middleExpectation (S.fock 1) P T (r j)⁻¹
  have hW : W = nativeScalarHeatAverage P j b := by
    funext q
    let f := P.vector (((r j)⁻¹)⁻¹ • q)
    have hT := regularCoherentIntegral_antiWick S P (r j) b
      (regularFitLocalSymbol_integrable P hj hb₂ hc)
    have hRead := NativeAntiWickBias.antiWick_coherent_average (S.fock 1) P
      (S := nativeScalarHeatSymbol P j b) (ε := (r j)⁻¹) (T := T)
      (by simpa only [nativeScalarHeatSymbol, regularFitLocalSymbol, inv_pow] using hT)
      (vector_valid P (((r j)⁻¹)⁻¹ • q))
    change (⟪(S.fock 1).D f (S.fock 1).o, T ((S.fock 1).D f (S.fock 1).o)⟫_ℂ).re = _
    rw [hRead]
    simp only [NativeAntiWickCoherent.label_vector, smul_smul,
      mul_inv_cancel₀ (inv_ne_zero hj), one_smul, nativeScalarHeatAverage]
  have hJBase : ContDiff ℝ ((1 : ℕ∞ω) + 2) b := by norm_num; exact hb
  obtain ⟨L,N,hLip,hN,hV⟩ := regularCoherentIntegral_compact_middle_bias S P hj b hb₂ hc
  obtain ⟨hSmooth,M,N₁,hM,hN₁,hJ⟩ :=
    regularCoherentIntegral_compact_middle_jet_bias S P hj b 1 hJBase hc
  have hSmoothW : ContDiff ℝ 1 W := hSmooth
  have hValue (q : MeshSpace P) :
      |W q - b q| ≤ (r j)⁻¹ ^ 2 * ((L : ℝ) * P.d + N) := by
    have h := hV (P.vector (((r j)⁻¹)⁻¹ • q)) (vector_valid P _)
    simpa only [W, middleExpectation, NativeAntiWickCoherent.label_vector, smul_smul,
      mul_inv_cancel₀ (inv_ne_zero hj), one_smul, Real.norm_eq_abs] using h
  have hFirst (q : MeshSpace P) :
      ‖fderiv ℝ W q - fderiv ℝ b q‖ ≤ (r j)⁻¹ ^ 2 * ((M : ℝ) * P.d + N₁) := by
    have h : ‖iteratedFDeriv ℝ 1 (W - b) q‖ ≤ (r j)⁻¹ ^ 2 * ((M : ℝ) * P.d + N₁) :=
      hJ q
    rw [norm_iteratedFDeriv_one, fderiv_sub (hSmoothW.differentiable one_ne_zero q)
      (hb₂.differentiable (by norm_num) q)] at h
    exact h
  rw [hW] at hSmoothW hValue hFirst
  exact ⟨⟨_, _, add_nonneg (by positivity) ((norm_nonneg _).trans (hN 0)),
    add_nonneg (by positivity) ((norm_nonneg _).trans (hN₁ 0)), hSmoothW, hValue, hFirst⟩⟩

theorem scalarHeatAverage_ray_le {P : DS.Modes} {j : ℕ} {b : MeshSpace P → ℝ}
    (hb : ContDiff ℝ 3 b) (cost : ScalarMiddlePrices P j b)
    {q : ℝ → MeshSpace P} {v : MeshSpace P} (hq : HasDerivAt q v 0) :
    |(nativeScalarHeatAverage P j b ∘ q) 0 - (b ∘ q) 0| ≤ (r j)⁻¹ ^ 2 * cost.value ∧
    |deriv (nativeScalarHeatAverage P j b ∘ q) 0 - deriv (b ∘ q) 0| ≤
      (r j)⁻¹ ^ 2 * (cost.first * ‖v‖) := by
  refine ⟨cost.value_bound (q 0), ?_⟩
  have hG := ((cost.smooth.differentiable one_ne_zero (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq).deriv
  have hB := ((hb.differentiable (by norm_num) (q 0)).hasFDerivAt.comp_hasDerivAt 0 hq).deriv
  rw [hG, hB, ← sub_apply, ← Real.norm_eq_abs]
  exact (((fderiv ℝ (nativeScalarHeatAverage P j b) (q 0) - fderiv ℝ b (q 0)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (cost.first_bound (q 0)) (norm_nonneg v))).trans_eq (by ring)

end QG.Scalar.Integration
