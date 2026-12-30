import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Strict cone inequality for the integrated momentum direction. -/

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

/-- A nonzero amplitude has strictly positive free cone defect in momentum space. -/
theorem newton_strict_cone {y : Amp} (hy : Amplitude y) (hp : 0 < normAmp y) :
    let v (i : Fin 3) := ∫ k : Space3, ScalarModel.unitDirection k i * ScalarModel.sq y k
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < (normAmp y ^ 2) ^ 2 := by
  let ρ := ScalarModel.sq y
  have hρ : Integrable ρ volume :=
    integrable_finsetSum _ fun i _ => (hy.1 i).integrable_norm_pow (by decide)
  have hρnonneg (k : Space3) : 0 ≤ ρ k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let f (k : Space3) := ρ k • ScalarModel.unitDirection k
  have hf : Integrable f volume := by
    have hdir : Measurable ScalarModel.unitDirection := by
      unfold ScalarModel.unitDirection
      fun_prop
    refine hρ.mono (hρ.aestronglyMeasurable.smul hdir.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun k => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_unitDirection_le_one k)
  let b : Space3 := ∫ k, f k
  have hcoord (i : Fin 3) : b i = ∫ k : Space3, ScalarModel.unitDirection k i * ScalarModel.sq y k := by
    let e : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
    calc
      b i = e b := rfl
      _ = ∫ k, e (f k) := (e.integral_comp_comm hf).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun k => mul_comm (ρ k) (unitDirection k i))
  have hcoords : ‖b‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  dsimp only
  rw [← hcoord 0, ← hcoord 1, ← hcoord 2, ← hcoords]
  by_cases hb : b = 0
  · rw [hb, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact pow_pos (pow_pos hp _) _
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb

  -- Equality in the directional bound forces momentum into the line through b.
  let W := ℝ ∙ b
  have hW : W ≠ ⊤ := by
    intro h
    have hd := congrArg (fun U : Submodule ℝ Space3 => Module.finrank ℝ U) h
    rw [show Module.finrank ℝ W = 1 from finrank_span_singleton hb, finrank_top] at hd
    simp [Space3] at hd
  have hWae : ∀ᵐ k : Space3 ∂volume, k ∉ W := by
    rw [ae_iff]
    simp only [not_not]
    change volume (W : Set Space3) = 0
    exact Measure.addHaar_submodule (volume : Measure Space3) W hW
  have hle (k : Space3) : ⟪b, unitDirection k⟫_ℝ ≤ ‖b‖ :=
    (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unitDirection_le_one k))
  have hlt (k : Space3) (hk : k ∉ W) : ⟪b, unitDirection k⟫_ℝ < ‖b‖ := by
    have hk₀ : k ≠ 0 := fun h => hk (h ▸ W.zero_mem)
    have hunit : ‖unitDirection k‖ = 1 := by
      rw [unitDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk₀)]
    refine lt_of_le_of_ne (hle k) fun he => ?_
    have hcol : b = ‖b‖ • unitDirection k := by
      have heq : ⟪b, unitDirection k⟫_ℝ = ‖b‖ * ‖unitDirection k‖ := by rw [hunit, mul_one, he]
      simpa only [hunit, one_smul] using inner_eq_norm_mul_iff_real.mp heq
    have hscaled : ‖b‖ • unitDirection k ∈ W := hcol ▸ Submodule.mem_span_singleton_self b
    have hdir : unitDirection k ∈ W := by
      simpa only [smul_smul, inv_mul_cancel₀ hbpos.ne', one_smul] using
        W.smul_mem ‖b‖⁻¹ hscaled
    apply hk
    simpa only [unitDirection, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk₀), one_smul]
      using W.smul_mem ‖k‖ hdir

  let g (k : Space3) := (‖b‖ - ⟪b, unitDirection k⟫_ℝ) * ρ k
  have hg₀ (k : Space3) : 0 ≤ g k := mul_nonneg (sub_nonneg.mpr (hle k)) (hρnonneg k)
  have hrep (k : Space3) : g k = ‖b‖ * ρ k - (innerSL ℝ b) (f k) := by
    dsimp only [g, f]
    rw [innerSL_apply_apply, real_inner_smul_right]
    ring
  have hpair : Integrable (fun k => (innerSL ℝ b) (f k)) volume :=
    (innerSL ℝ b).integrable_comp hf
  have hg : Integrable g volume :=
    ((hρ.const_mul ‖b‖).sub hpair).congr (Eventually.of_forall fun k => (hrep k).symm)
  have hmass : (∫ k, ρ k) = normAmp y ^ 2 := energy_annuli_density_norm y hy
  have hpositive : 0 < ∫ k, g k := by
    refine lt_of_le_of_ne (integral_nonneg hg₀) fun hzero => ?_
    have hgzero := (integral_eq_zero_iff_of_nonneg hg₀ hg).mp hzero.symm
    have hρzero : ρ =ᵐ[volume] 0 := by
      filter_upwards [hgzero, hWae] with k hk hkW
      change (‖b‖ - ⟪b, unitDirection k⟫_ℝ) * ρ k = 0 at hk
      exact (mul_eq_zero.mp hk).resolve_left (sub_pos.mpr (hlt k hkW)).ne'
    have hmasszero : normAmp y ^ 2 = 0 := by
      simpa only [Pi.zero_apply, integral_zero, hmass] using integral_congr_ae hρzero
    exact (pow_pos hp 2).ne' hmasszero
  simp_rw [hrep] at hpositive
  rw [integral_sub (hρ.const_mul ‖b‖) hpair, integral_const_mul, hmass,
    (innerSL ℝ b).integral_comp_comm hf, ← show b = ∫ k, f k from rfl,
    innerSL_apply_apply, real_inner_self_eq_norm_sq] at hpositive
  have hnorm : ‖b‖ < normAmp y ^ 2 := by
    apply (mul_lt_mul_iff_right₀ hbpos).mp
    simpa only [pow_two] using sub_pos.mp hpositive
  exact pow_lt_pow_left₀ hnorm (norm_nonneg _) (by decide)

end QG.Scalar.Fields
