import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleRankOne
import Mathlib.MeasureTheory.Function.L2Space

/-! Transfer an L² expansion of an exact coefficient to its Cartesian pairing. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open Boson
open private sectionNorm sectionNorm_mem section_mem_ae integral_mul_le_sqrt
  from QG.Boson.TripleBound
open private middle_rankOne_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleRankOne

variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure B} {ρ : Measure X}
  [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

private def middleEndpointKernel (ρ : Measure X) (f : A × X → ℂ) (g : B × X → ℂ)
    (z : A × B) : ℂ := conj (∫ s, conj (f (z.1,s)) * g (z.2,s) ∂ρ)

private theorem middleEndpointKernel_memLp {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ)) :
    MemLp (middleEndpointKernel ρ f g) 2 (μ.prod ν) := by
  let F := sectionNorm ρ f
  let G := sectionNorm ρ g
  let K (z : (A × B) × X) := conj (f (z.1.1,z.2)) * g (z.1.2,z.2)
  have hK : AEStronglyMeasurable K ((μ.prod ν).prod ρ) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (triple_fst_quasiMeasurePreserving (μ := μ) (ν := ν) (ρ := ρ)))).mul
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (triple_snd_quasiMeasurePreserving (μ := μ) (ν := ν) (ρ := ρ)))
  have hProd : MemLp (fun z : A × B => F z.1 * G z.2) 2 (μ.prod ν) := by
    refine (memLp_two_iff_integrable_sq_norm ((sectionNorm_mem hf).aestronglyMeasurable.comp_fst.mul
      (sectionNorm_mem hg).aestronglyMeasurable.comp_snd)).mpr ?_
    simpa only [Pi.mul_apply, norm_mul, mul_pow] using
      ((sectionNorm_mem hf).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
        ((sectionNorm_mem hg).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  refine hProd.mono (Complex.continuous_conj.comp_aestronglyMeasurable hK.integral_prod_right') ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (section_mem_ae hf),
    Measure.quasiMeasurePreserving_snd.ae (section_mem_ae hg)] with z hz₁ hz₂
  have h₀ : 0 ≤ F z.1 * G z.2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [middleEndpointKernel, Complex.norm_conj, Real.norm_of_nonneg h₀]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj, F, G, sectionNorm]
  exact integral_mul_le_sqrt hz₁.norm hz₂.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

/-- The Cartesian matrix is a continuous linear functional of the
L² coefficient, with the original common spectator integrated once. -/
def responseCalibration_middleFunctional {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ)) :
    Lp ℂ 2 (μ.prod ν) →L[ℂ] ℂ :=
  innerSL ℂ ((middleEndpointKernel_memLp hf hg).toLp (middleEndpointKernel ρ f g))

theorem responseCalibration_middleFunctional_apply {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ))
    {K : A × B → ℂ} (hK : MemLp K 2 (μ.prod ν)) :
    responseCalibration_middleFunctional hf hg (hK.toLp K) =
      ∫ z : (A × B) × X, K z.1 * conj (f (z.1.1,z.2)) * g (z.1.2,z.2) ∂((μ.prod ν).prod ρ) := by
  unfold responseCalibration_middleFunctional
  rw [innerSL_apply_apply, L2.inner_def, integral_prod _ (responseCalibration_middle_pair hf hg hK).1]
  apply integral_congr_ae
  filter_upwards [(middleEndpointKernel_memLp hf hg).coeFn_toLp, hK.coeFn_toLp] with z h₁ h₂
  rw [h₁, h₂]
  simp only [RCLike.inner_apply', middleEndpointKernel, RCLike.conj_conj, mul_assoc]
  rw [integral_const_mul, mul_comm]

/-- An L² sum of product kernels passes under the literal Cartesian
matrix element. The identity retains the exact spectator pairing. -/
theorem responseCalibration_middleFunctional_hasSum {T : Type*} {f : A × X → ℂ} {g : B × X → ℂ}
    (hf : MemLp f 2 (μ.prod ρ)) (hg : MemLp g 2 (ν.prod ρ))
    {K : A × B → ℂ} (hK : MemLp K 2 (μ.prod ν))
    (a : T → A → ℂ) (b : T → B → ℂ) (c : T → ℂ)
    (ha : ∀ i, MemLp (a i) 2 μ) (hb : ∀ i, MemLp (b i) 2 ν)
    (hSum : HasSum (fun i => c i • (middle_rankOne_memLp (ha i) (hb i)).toLp
      (fun z => a i z.1 * conj (b i z.2))) (hK.toLp K)) :
    HasSum (fun i => c i * ∫ s, conj (∫ u, conj (a i u) * f (u,s) ∂μ) *
      (∫ v, conj (b i v) * g (v,s) ∂ν) ∂ρ)
      (∫ z : (A × B) × X, K z.1 * conj (f (z.1.1,z.2)) * g (z.1.2,z.2) ∂((μ.prod ν).prod ρ)) := by
  have h := (responseCalibration_middleFunctional hf hg).hasSum hSum
  simp only [map_smul, smul_eq_mul, responseCalibration_middleFunctional_apply] at h
  convert h using 1
  funext i
  exact (congrArg (c i * ·) (responseCalibration_middle_rankOne hf hg (ha i) (hb i))).symm

end QG.Scalar.Fields
