import QG.Boson.Removal.Modes
import QG.Boson.TripleBound

/-! A Schur estimate on the two active legs with a shared spectator. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Boson.Removal
open private integral_mul_le_sqrt from QG.Boson.TripleBound

set_option autoImplicit false

section Product

variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
variable {μ : Measure A} {ν : Measure B} {ρ : Measure X} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
variable {D : A × B → ℝ} {C : ℝ}

private theorem schur_weight_right {u : B × X → ℝ}
    (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p) (hu : Integrable u (ν.prod ρ))
    (hu₀ : ∀ q, 0 ≤ u q)
    (hCol : ∀ b, Integrable (fun a => D (a,b)) μ ∧ (∫ a, D (a,b) ∂μ) ≤ C) :
    Integrable (fun p : (A × B) × X => D p.1 * u (p.1.2,p.2)) ((μ.prod ν).prod ρ) ∧
      (∫ p : (A × B) × X, D p.1 * u (p.1.2,p.2) ∂(μ.prod ν).prod ρ) ≤ C * ∫ q, u q ∂ν.prod ρ := by
  let F (p : A × (B × X)) := D (p.1,p.2.1) * u p.2
  have hMeas : AEStronglyMeasurable F (μ.prod (ν.prod ρ)) :=
    (hD.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).aestronglyMeasurable.mul
      hu.aestronglyMeasurable.comp_snd
  have hSection (q : B × X) : Integrable (fun a => F (a,q)) μ :=
    (hCol q.1).1.mul_const (u q)
  have hIntegral (q : B × X) : (∫ a, F (a,q) ∂μ) ≤ C * u q := by
    change (∫ a, D (a,q.1) * u q ∂μ) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hCol q.1).2 (hu₀ q)
  have hF₀ (p : A × (B × X)) : 0 ≤ F p := mul_nonneg (hD₀ _) (hu₀ _)
  have hF : Integrable F (μ.prod (ν.prod ρ)) := by
    refine (integrable_prod_iff' hMeas).2 ⟨ae_of_all _ hSection, ?_⟩
    refine (hu.const_mul C).mono' hMeas.norm.prod_swap.integral_prod_right' (ae_of_all _ fun q => ?_)
    have hEq : (∫ a, ‖F (a,q)‖ ∂μ) = ∫ a, F (a,q) ∂μ :=
      integral_congr_ae (ae_of_all _ fun a => Real.norm_of_nonneg (hF₀ (a,q)))
    change ‖∫ a, ‖F (a,q)‖ ∂μ‖ ≤ _
    rw [hEq, Real.norm_of_nonneg (integral_nonneg fun a => hF₀ (a,q))]
    exact hIntegral q
  let E : (A × B) × X ≃ᵐ A × (B × X) := MeasurableEquiv.prodAssoc
  have hE : MeasurePreserving E ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := measurePreserving_prodAssoc μ ν ρ
  refine ⟨hE.integrable_comp_of_integrable hF, ?_⟩
  calc
    _ = ∫ p, F p ∂μ.prod (ν.prod ρ) := hE.integral_comp' F
    _ = ∫ q, ∫ a, F (a,q) ∂μ ∂ν.prod ρ := integral_prod_symm F hF
    _ ≤ ∫ q, C * u q ∂ν.prod ρ := integral_mono hF.integral_prod_right (hu.const_mul C) hIntegral
    _ = _ := integral_const_mul C _

private theorem schur_weight_left {u : A × X → ℝ}
    (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p) (hu : Integrable u (μ.prod ρ))
    (hu₀ : ∀ q, 0 ≤ u q)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) ν ∧ (∫ b, D (a,b) ∂ν) ≤ C) :
    Integrable (fun p : (A × B) × X => D p.1 * u (p.1.1,p.2)) ((μ.prod ν).prod ρ) ∧
      (∫ p : (A × B) × X, D p.1 * u (p.1.1,p.2) ∂(μ.prod ν).prod ρ) ≤ C * ∫ q, u q ∂μ.prod ρ := by
  let E : (A × B) × X ≃ᵐ (B × A) × X := MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl X)
  have hE : MeasurePreserving E ((μ.prod ν).prod ρ) ((ν.prod μ).prod ρ) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)
  let F (p : (B × A) × X) := D (p.1.2,p.1.1) * u (p.1.2,p.2)
  obtain ⟨hi, hle⟩ := schur_weight_right (D := fun p : B × A => D (p.2,p.1))
    (hD.comp measurable_swap) (fun p => hD₀ (p.2,p.1)) hu hu₀ hRow
  refine ⟨hE.integrable_comp_of_integrable hi, ?_⟩
  exact (hE.integral_comp' F).trans_le hle

private theorem schur_triple_bound {g : A × X → ℂ} {h : B × X → ℂ} {z : (A × B) × X → ℂ}
    (hg : MemLp g 2 (μ.prod ρ)) (hh : MemLp h 2 (ν.prod ρ))
    (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) ν ∧ (∫ b, D (a,b) ∂ν) ≤ C)
    (hCol : ∀ b, Integrable (fun a => D (a,b)) μ ∧ (∫ a, D (a,b) ∂μ) ≤ C)
    (hz : AEStronglyMeasurable z ((μ.prod ν).prod ρ))
    (hDom : ∀ᵐ p ∂(μ.prod ν).prod ρ, ‖z p‖ ≤ D p.1 * ‖g (p.1.1,p.2)‖ * ‖h (p.1.2,p.2)‖) :
    Integrable z ((μ.prod ν).prod ρ) ∧
      ‖∫ p, z p ∂(μ.prod ν).prod ρ‖ ≤
        Real.sqrt (C * ∫ q, ‖g q‖ ^ 2 ∂μ.prod ρ) *
          Real.sqrt (∫ p : (A × B) × X, D p.1 * ‖h (p.1.2,p.2)‖ ^ 2 ∂(μ.prod ν).prod ρ) ∧
      Integrable (fun p : (A × B) × X => D p.1 * ‖h (p.1.2,p.2)‖ ^ 2) ((μ.prod ν).prod ρ) ∧
      (∫ p : (A × B) × X, D p.1 * ‖h (p.1.2,p.2)‖ ^ 2 ∂(μ.prod ν).prod ρ) ≤
        C * ∫ q, ‖h q‖ ^ 2 ∂ν.prod ρ := by
  let U (p : (A × B) × X) := Real.sqrt (D p.1) * ‖g (p.1.1,p.2)‖
  let V (p : (A × B) × X) := Real.sqrt (D p.1) * ‖h (p.1.2,p.2)‖
  have hU₀ (p : (A × B) × X) : 0 ≤ U p := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hV₀ (p : (A × B) × X) : 0 ≤ V p := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hUSq (p : (A × B) × X) : U p ^ 2 = D p.1 * ‖g (p.1.1,p.2)‖ ^ 2 := by
    rw [show U p = _ from rfl, mul_pow, Real.sq_sqrt (hD₀ p.1)]
  have hVSq (p : (A × B) × X) : V p ^ 2 = D p.1 * ‖h (p.1.2,p.2)‖ ^ 2 := by
    rw [show V p = _ from rfl, mul_pow, Real.sq_sqrt (hD₀ p.1)]
  obtain ⟨hUi, hUb⟩ := schur_weight_left hD hD₀
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg) (fun _ => sq_nonneg _) hRow
  obtain ⟨hVi, hVb⟩ := schur_weight_right hD hD₀
    ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh) (fun _ => sq_nonneg _) hCol
  have hDm : AEStronglyMeasurable (fun p : (A × B) × X => Real.sqrt (D p.1)) ((μ.prod ν).prod ρ) :=
    (hD.comp measurable_fst).sqrt.aestronglyMeasurable
  have hU : MemLp U 2 ((μ.prod ν).prod ρ) := by
    have hm : AEStronglyMeasurable U ((μ.prod ν).prod ρ) := hDm.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (triple_fst_quasiMeasurePreserving (ν := ν))).norm
    exact (memLp_two_iff_integrable_sq hm).2 (hUi.congr (ae_of_all _ fun p => (hUSq p).symm))
  have hV : MemLp V 2 ((μ.prod ν).prod ρ) := by
    have hm : AEStronglyMeasurable V ((μ.prod ν).prod ρ) := hDm.mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving (triple_snd_quasiMeasurePreserving (μ := μ))).norm
    exact (memLp_two_iff_integrable_sq hm).2 (hVi.congr (ae_of_all _ fun p => (hVSq p).symm))
  have hUV : Integrable (fun p => U p * V p) ((μ.prod ν).prod ρ) := hU.integrable_mul hV
  have hBound : ∀ᵐ p ∂(μ.prod ν).prod ρ, ‖z p‖ ≤ U p * V p := hDom.mono fun p hp => by
    dsimp only [U, V]
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hD₀ p.1), ← mul_assoc]
    exact hp
  have hZi := hUV.mono' hz hBound
  refine ⟨hZi, ?_, hVi, hVb⟩
  calc
    _ ≤ ∫ p, ‖z p‖ ∂(μ.prod ν).prod ρ := norm_integral_le_integral_norm z
    _ ≤ ∫ p, U p * V p ∂(μ.prod ν).prod ρ := integral_mono_ae hZi.norm hUV hBound
    _ ≤ Real.sqrt (∫ p, U p ^ 2 ∂(μ.prod ν).prod ρ) * Real.sqrt (∫ p, V p ^ 2 ∂(μ.prod ν).prod ρ) :=
      integral_mul_le_sqrt hU hV hU₀ hV₀
    _ ≤ _ := by
      simp_rw [hUSq, hVSq]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hUb) (Real.sqrt_nonneg _)

end Product

/-- The mixed removal Schur estimate retains the weighted square of the
right input on the full active and spectator product measure. -/
theorem labSplitTriple_bound {n : ℕ} {g h : Modes 1 × Modes n → ℂ}
    {D : Modes 1 × Modes 1 → ℝ} {C : ℝ} {z : (Modes 1 × Modes 1) × Modes n → ℂ}
    (hg : MemLp g 2 ((dm 1).prod (dm n))) (hh : MemLp h 2 ((dm 1).prod (dm n)))
    (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) (dm 1) ∧ (∫ b, D (a,b) ∂dm 1) ≤ C)
    (hCol : ∀ b, Integrable (fun a => D (a,b)) (dm 1) ∧ (∫ a, D (a,b) ∂dm 1) ≤ C)
    (hz : AEStronglyMeasurable z (((dm 1).prod (dm 1)).prod (dm n)))
    (hDom : ∀ᵐ p ∂((dm 1).prod (dm 1)).prod (dm n), ‖z p‖ ≤ D p.1 * ‖g (p.1.1,p.2)‖ * ‖h (p.1.2,p.2)‖) :
    Integrable z (((dm 1).prod (dm 1)).prod (dm n)) ∧
      ‖∫ p, z p ∂((dm 1).prod (dm 1)).prod (dm n)‖ ≤
        Real.sqrt (C * ∫ q, ‖g q‖ ^ 2 ∂(dm 1).prod (dm n)) *
          Real.sqrt (∫ p : (Modes 1 × Modes 1) × Modes n,
            D p.1 * ‖h (p.1.2,p.2)‖ ^ 2 ∂((dm 1).prod (dm 1)).prod (dm n)) ∧
      Integrable (fun p : (Modes 1 × Modes 1) × Modes n => D p.1 * ‖h (p.1.2,p.2)‖ ^ 2)
        (((dm 1).prod (dm 1)).prod (dm n)) ∧
      (∫ p : (Modes 1 × Modes 1) × Modes n, D p.1 * ‖h (p.1.2,p.2)‖ ^ 2 ∂((dm 1).prod (dm 1)).prod (dm n)) ≤
        C * ∫ q, ‖h q‖ ^ 2 ∂(dm 1).prod (dm n) :=
  schur_triple_bound hg hh hD hD₀ hRow hCol hz hDom

end QG.Scalar.Fields
