import QG.Scalar.Fields.SplitStress.LabSplitTriple

/-! A Schur estimate with separate row and column envelopes and a shared spectator. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private schur_weight_left schur_weight_right from QG.Scalar.Fields.SplitStress.LabSplitTriple
open private integral_mul_le_sqrt from QG.Boson.TripleBound

set_option autoImplicit false

variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
variable {μ : Measure A} {ν : Measure B} {ρ : Measure X} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

/-- The left and right square integrals use separate envelopes. Each
requires an integral bound only in the other active variable. -/
theorem labSplitWeightedTriple_bound {g : A × X → ℂ} {h : B × X → ℂ} {z : (A × B) × X → ℂ}
    {D E : A × B → ℝ} {C : ℝ}
    (hg : MemLp g 2 (μ.prod ρ)) (hh : MemLp h 2 (ν.prod ρ))
    (hD : Measurable D) (hD₀ : ∀ p, 0 ≤ D p) (hE : Measurable E) (hE₀ : ∀ p, 0 ≤ E p)
    (hRow : ∀ a, Integrable (fun b => D (a,b)) ν ∧ (∫ b, D (a,b) ∂ν) ≤ C)
    (hCol : ∀ b, Integrable (fun a => E (a,b)) μ ∧ (∫ a, E (a,b) ∂μ) ≤ C)
    (hz : AEStronglyMeasurable z ((μ.prod ν).prod ρ))
    (hDom : ∀ᵐ p ∂(μ.prod ν).prod ρ,
      ‖z p‖ ≤ Real.sqrt (D p.1) * Real.sqrt (E p.1) * ‖g (p.1.1,p.2)‖ * ‖h (p.1.2,p.2)‖) :
    Integrable z ((μ.prod ν).prod ρ) ∧
      ‖∫ p, z p ∂(μ.prod ν).prod ρ‖ ≤
        Real.sqrt (C * ∫ q, ‖g q‖ ^ 2 ∂μ.prod ρ) * Real.sqrt (C * ∫ q, ‖h q‖ ^ 2 ∂ν.prod ρ) := by
  let U (p : (A × B) × X) := Real.sqrt (D p.1) * ‖g (p.1.1,p.2)‖
  let V (p : (A × B) × X) := Real.sqrt (E p.1) * ‖h (p.1.2,p.2)‖
  have hU₀ (p : (A × B) × X) : 0 ≤ U p := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hV₀ (p : (A × B) × X) : 0 ≤ V p := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hUSq (p : (A × B) × X) : U p ^ 2 = D p.1 * ‖g (p.1.1,p.2)‖ ^ 2 := by
    rw [show U p = _ from rfl, mul_pow, Real.sq_sqrt (hD₀ p.1)]
  have hVSq (p : (A × B) × X) : V p ^ 2 = E p.1 * ‖h (p.1.2,p.2)‖ ^ 2 := by
    rw [show V p = _ from rfl, mul_pow, Real.sq_sqrt (hE₀ p.1)]
  obtain ⟨hUi, hUb⟩ := schur_weight_left hD hD₀
    ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg) (fun _ => sq_nonneg _) hRow
  obtain ⟨hVi, hVb⟩ := schur_weight_right hE hE₀
    ((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh) (fun _ => sq_nonneg _) hCol
  have hU : MemLp U 2 ((μ.prod ν).prod ρ) := by
    have hm : AEStronglyMeasurable U ((μ.prod ν).prod ρ) :=
      (hD.comp measurable_fst).sqrt.aestronglyMeasurable.mul
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving (triple_fst_quasiMeasurePreserving (ν := ν))).norm
    exact (memLp_two_iff_integrable_sq hm).2 (hUi.congr (ae_of_all _ fun p => (hUSq p).symm))
  have hV : MemLp V 2 ((μ.prod ν).prod ρ) := by
    have hm : AEStronglyMeasurable V ((μ.prod ν).prod ρ) :=
      (hE.comp measurable_fst).sqrt.aestronglyMeasurable.mul
        (hh.aestronglyMeasurable.comp_quasiMeasurePreserving (triple_snd_quasiMeasurePreserving (μ := μ))).norm
    exact (memLp_two_iff_integrable_sq hm).2 (hVi.congr (ae_of_all _ fun p => (hVSq p).symm))
  have hUV : Integrable (fun p => U p * V p) ((μ.prod ν).prod ρ) := hU.integrable_mul hV
  have hBound : ∀ᵐ p ∂(μ.prod ν).prod ρ, ‖z p‖ ≤ U p * V p := hDom.mono fun p hp => by
    dsimp only [U, V]
    rwa [mul_mul_mul_comm, ← mul_assoc]
  have hZi := hUV.mono' hz hBound
  refine ⟨hZi, ?_⟩
  calc
    _ ≤ ∫ p, ‖z p‖ ∂(μ.prod ν).prod ρ := norm_integral_le_integral_norm z
    _ ≤ ∫ p, U p * V p ∂(μ.prod ν).prod ρ := integral_mono_ae hZi.norm hUV hBound
    _ ≤ Real.sqrt (∫ p, U p ^ 2 ∂(μ.prod ν).prod ρ) * Real.sqrt (∫ p, V p ^ 2 ∂(μ.prod ν).prod ρ) :=
      integral_mul_le_sqrt hU hV hU₀ hV₀
    _ ≤ _ := by
      simp_rw [hUSq, hVSq]
      exact mul_le_mul (Real.sqrt_le_sqrt hUb) (Real.sqrt_le_sqrt hVb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end QG.Scalar.Fields
