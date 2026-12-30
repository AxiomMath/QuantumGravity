import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceContracted

/-! The second energy derivative after the literal cutoff and high-band map. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Insert `χ(tilde e)^2/2` and evaluate the complete contraction at the
same `P⁺` input. The output bound uses the value and the two derivatives
of the actual scalar composite `χ ∘ tilde e`. -/
theorem physicalTrace_cutoff_second (Pplus : E →L[ℝ] E)
    (χ : ℝ → ℝ) (e C : E → ℝ) (hχ : ContDiff ℝ 2 χ)
    (he : ContDiff ℝ 2 e) (hC : ContDiff ℝ 2 C) (z : E) :
    let v := Pplus z
    let a := χ ∘ e
    let J (w : E) := (a (Pplus w)) ^ 2 / 2 * C (Pplus w)
    let a₀ := ‖a v‖
    let a₁ := ‖fderiv ℝ a v‖
    let a₂ := ‖iteratedFDeriv ℝ 2 a v‖
    let C₀ := ‖C v‖
    let C₁ := ‖fderiv ℝ C v‖
    let C₂ := ‖iteratedFDeriv ℝ 2 C v‖
    ContDiff ℝ 2 J ∧ ‖iteratedFDeriv ℝ 2 J z‖ ≤
      (a₀ ^ 2 * C₂ / 2 + 2 * a₀ * a₁ * C₁ + (a₁ ^ 2 + a₀ * a₂) * C₀) * ‖Pplus‖ ^ 2 := by
  intro v a J a₀ a₁ a₂ C₀ C₁ C₂
  let d (w : E) := a w * a w
  let f (w : E) := d w * C w
  have ha : ContDiff ℝ 2 a := hχ.comp he
  have hd : ContDiff ℝ 2 d := ha.mul ha
  have hf : ContDiff ℝ 2 f := hd.mul hC
  have hEq : J = (2 : ℝ)⁻¹ • (f ∘ Pplus) := by
    funext w
    simp only [J, f, d, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hd₀ : ‖d v‖ = a₀ ^ 2 := by simp only [d, a₀, norm_mul, pow_two]
  have hd₁ : ‖fderiv ℝ d v‖ ≤ 2 * a₀ * a₁ := by
    have h := norm_iteratedFDeriv_mul_le ha ha v (n := 1) (by decide)
    norm_num [Finset.sum_range_succ, Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h
    simp only [Nat.sub_zero, Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, ← Real.norm_eq_abs] at h
    exact h.trans_eq (by dsimp only [a₀, a₁]; ring)
  have hd₂ : ‖iteratedFDeriv ℝ 2 d v‖ ≤ 2 * (a₁ ^ 2 + a₀ * a₂) := by
    have h := norm_iteratedFDeriv_mul_le ha ha v (n := 2) (by decide)
    norm_num [Finset.sum_range_succ, Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h
    simp only [Nat.sub_zero, Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, ← Real.norm_eq_abs] at h
    exact h.trans_eq (by dsimp only [a₀, a₁, a₂]; ring)
  have hf₂ : ‖iteratedFDeriv ℝ 2 f v‖ ≤
      a₀ ^ 2 * C₂ + 2 * (2 * a₀ * a₁) * C₁ + (2 * (a₁ ^ 2 + a₀ * a₂)) * C₀ := by
    have h := norm_iteratedFDeriv_mul_le hd hC v (n := 2) (by decide)
    norm_num [Finset.sum_range_succ, Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h
    simp only [Nat.sub_zero, Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, ← Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [hd₀]
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁ (by norm_num)) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hd₂ (norm_nonneg _))
  rw [hEq]
  have hFc := hf.comp Pplus.contDiff
  refine ⟨?_, ?_⟩
  · exact hFc.const_smul ((2 : ℝ)⁻¹)
  · rw [iteratedFDeriv_const_smul_apply hFc.contDiffAt, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
      Pplus.iteratedFDeriv_comp_right hf z (by decide)]
    refine (mul_le_mul_of_nonneg_left
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (by norm_num)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf₂ (sq_nonneg _))
      (by norm_num)).trans_eq ?_
    ring

/-- Equality with the selected translated quotient in the amplitude germ
identifies the white Hessian at the high-band point. The energy extension
may be used to take its two deterministic derivatives. -/
theorem physicalTrace_literal_germ_cutoff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Pplus : E →L[ℝ] E) (χ : ℝ → ℝ) (e C : E → ℝ)
    (hχ : ContDiff ℝ 2 χ) (he : ContDiff ℝ 2 e) (hC : ContDiff ℝ 2 C)
    (z : E) (w : H) (Fext F : H → ℝ) (hGerm : Fext =ᶠ[𝓝 w] F)
    (U : E →L[ℝ] H →L[ℝ] H) (white : HilbertBasis ℕ ℝ H)
    (hTrace : HasSum (fun n => (4 : ℝ)⁻¹ *
      (fderiv ℝ (fderiv ℝ Fext) w (white n) (U (Pplus z) (white n)) +
        fderiv ℝ (fderiv ℝ Fext) w (U (Pplus z) (white n)) (white n) +
        fderiv ℝ (fderiv ℝ Fext) w (U (Pplus z) (white n)) (U (Pplus z) (white n)))) (C (Pplus z))) :
    let a := χ ∘ e
    let J (x : E) := (a (Pplus x)) ^ 2 / 2 * C (Pplus x)
    ContDiff ℝ 2 J ∧ HasSum (fun n => (a (Pplus z)) ^ 2 / 2 * ((4 : ℝ)⁻¹ *
      (fderiv ℝ (fderiv ℝ F) w (white n) (U (Pplus z) (white n)) +
        fderiv ℝ (fderiv ℝ F) w (U (Pplus z) (white n)) (white n) +
        fderiv ℝ (fderiv ℝ F) w (U (Pplus z) (white n)) (U (Pplus z) (white n))))) (J z) := by
  intro a J
  refine ⟨(physicalTrace_cutoff_second Pplus χ e C hχ he hC z).1, ?_⟩
  have hH : fderiv ℝ (fderiv ℝ Fext) w = fderiv ℝ (fderiv ℝ F) w :=
    hGerm.fderiv.fderiv_eq
  rw [hH] at hTrace
  exact hTrace.mul_left ((a (Pplus z)) ^ 2 / 2)


end QG.Scalar.Fields
