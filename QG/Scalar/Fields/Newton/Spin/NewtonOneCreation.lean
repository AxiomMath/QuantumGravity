import QG.Scalar.Fields.Newton.Spin.NewtonAnnularGraph
import QG.Scalar.Fields.Newton.Spin.NewtonAnnularTotal
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSlice
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! The annular one-leg creation bound on finite coherent combinations. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false

/-- Adding the active spin leg multiplies the norm of the next occupation
projection by the square root of the new active occupation. -/
theorem newton_one_creation_tensor_norm {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) (s d : ℕ)
    {ι : Type} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ) :
    ‖∑ i, c i • (newtonSpinProduct 1 (newton_indicator_amp hV (hg i)) ⊗ₜ[ℂ]
      trialAnnularProjection F hV s d (F.expVec (g i)))‖ =
      Real.sqrt (1+(s : ℝ)) * ‖trialAnnularProjection F hV (s+1) d (∑ i, c i • F.expVec (g i))‖ := by
  let X (i : ι) := newtonSpinProduct 1 (newton_indicator_amp hV (hg i))
  let Z (i : ι) := F.expVec (g i)
  let P := trialAnnularProjection F hV s d
  let Q := trialAnnularProjection F hV (s+1) d
  let T := ∑ i, c i • (X i ⊗ₜ[ℂ] P (Z i))
  let U := ∑ i, c i • Z i
  have hFact : (((s+1).factorial : ℂ) / s.factorial) = ((1+(s : ℝ) : ℝ) : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_right₀ _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s))]
    simp [add_comm]
  have hPair (i l : ι) :
      ⟪X i ⊗ₜ[ℂ] P (Z i), X l ⊗ₜ[ℂ] P (Z l)⟫_ℂ =
        ((1+(s : ℝ) : ℝ) : ℂ) * ⟪Q (Z i), Q (Z l)⟫_ℂ := by
    simpa only [TensorProduct.inner_tmul, X, newtonSpinProduct_inner, pow_one, Z, P, Q, hFact]
      using (newton_falling_pair F hV s d 1 (hg i) (hg l)).symm
  have hInner : ⟪T, T⟫_ℂ = ((1+(s : ℝ) : ℝ) : ℂ) * ⟪Q U, Q U⟫_ℂ := by
    simp only [T, U, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [inner_smul_left (𝕜 := ℂ) (X l ⊗ₜ[ℂ] P (Z l)) (c i • (X i ⊗ₜ[ℂ] P (Z i))) (c l),
      inner_smul_right (𝕜 := ℂ) (X l ⊗ₜ[ℂ] P (Z l)) (X i ⊗ₜ[ℂ] P (Z i)) (c i), hPair l i]
    ring
  change ‖T‖ = Real.sqrt (1+(s : ℝ)) * ‖Q U‖
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) T, hInner, RCLike.re_eq_complex_re, Complex.re_ofReal_mul,
    ← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

/-- Contracting one active leg against a first-energy-graph vector is bounded
on finite combinations of the physical coherent vectors. -/
theorem newton_one_creation {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {V : Set Space3} (hV : MeasurableSet V) {γ : ℝ} (hγ : 0 < γ)
    (hActive : ∀ k ∈ V, γ ≤ h * ‖k‖) {v y : H.E}
    (hy : Graph ((S.fock h).energy.power 1) v y)
    {ι : Type} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ) :
    ‖∑ i, c i • (⟪v, (S.fock h).expVec (g i)⟫_ℂ •
      newtonSpinProduct 1 (newton_indicator_amp hV (hg i)))‖ ≤
      (1+γ⁻¹) * ‖y‖ * ‖∑ i, c i • (S.fock h).expVec (g i)‖ := by
  let F := S.fock h
  let G := Lp (EuclideanSpace ℂ (Spins 1)) 2 (volume : Measure (Shell 1))
  let X (i : ι) : G := newtonSpinProduct 1 (newton_indicator_amp hV (hg i))
  let Z (i : ι) := F.expVec (g i)
  let U := ∑ i, c i • Z i
  let P (z : ℕ × ℕ) := trialAnnularProjection F hV z.1 z.2
  let W (z : ℕ × ℕ) := ∑ i, c i • (⟪P z v, P z (Z i)⟫_ℂ • X i)
  let C := (1+γ⁻¹) * ‖y‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hSum : HasSum W (∑ i, c i • (⟪v, Z i⟫_ℂ • X i)) := by
    exact hasSum_sum (s := Finset.univ) fun i _ =>
      ((newton_annular_pair F hV v (Z i)).smul_const (X i)).const_smul (c i)
  let a (z : ℕ × ℕ) := Real.sqrt (1+(z.1 : ℝ)) * ‖P z v‖
  let b (z : ℕ × ℕ) := ‖P (z.1+1,z.2) U‖
  have hTerm (z : ℕ × ℕ) : ‖W z‖ ≤ a z * b z := by
    let T := ∑ i, c i • (X i ⊗ₜ[ℂ] P z (Z i))
    let L := (innerSL ℂ (P z v)).lTensor G
    have hW : W z = TensorProduct.rid ℂ G (L T) := by
      simp only [W, L, T, map_sum, map_smul, ContinuousLinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, innerSL_apply_apply]
    have hT : ‖T‖ = Real.sqrt (1+(z.1 : ℝ)) * b z :=
      newton_one_creation_tensor_norm F hV z.1 z.2 g hg c
    rw [hW, TensorProduct.norm_rid]
    calc
      _ ≤ ‖L‖ * ‖T‖ := L.le_opNorm T
      _ ≤ ‖P z v‖ * ‖T‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [L, innerSL_apply_norm] using
          ContinuousLinearMap.norm_lTensor_le G (innerSL ℂ (P z v))
      _ = _ := by rw [hT]; unfold a; ring
  change ‖∑ i, c i • (⟪v, Z i⟫_ℂ • X i)‖ ≤ C * ‖U‖
  apply le_of_tendsto' hSum.norm
  intro D
  have ha : (∑ z ∈ D, a z ^ 2) ≤ C ^ 2 := by
    have hPos (z : ℕ × ℕ) : 0 ≤ 1+(z.1 : ℝ) := by positivity
    simpa only [a, mul_pow, Real.sq_sqrt (hPos _), P, F, C]
      using newton_annular_graph_sum S hh hV hγ hActive hy D
  have hb : (∑ z ∈ D, b z ^ 2) ≤ ‖U‖ ^ 2 :=
    ((trialAnnularProjection_sq_summable F hV 1 U).sum_le_tsum D (fun _ _ => sq_nonneg _)).trans
      (trialAnnularProjection_sq_tsum_le F hV 1 U)
  calc
    ‖∑ z ∈ D, W z‖ ≤ ∑ z ∈ D, ‖W z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ D, a z * b z := Finset.sum_le_sum fun z _ => hTerm z
    _ ≤ Real.sqrt (∑ z ∈ D, a z ^ 2) * Real.sqrt (∑ z ∈ D, b z ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt D a b
    _ ≤ C * ‖U‖ := by
      rw [← Real.sqrt_sq hC, ← Real.sqrt_sq (norm_nonneg U)]
      exact mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
