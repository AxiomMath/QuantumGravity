import QG.Recognition.Square
import Mathlib.MeasureTheory.Integral.Prod

/-! An integral bound for three square-integrable factors on overlapping coordinate pairs. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Boson
open Recognition

variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
  {μ : Measure A} {ν : Measure B} {ρ : Measure X} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]

theorem triple_fst_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (fun p : (A × B) × X => (p.1.1, p.2))
      ((μ.prod ν).prod ρ) (μ.prod ρ) :=
  MeasureTheory.QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_fst
    (Measure.QuasiMeasurePreserving.id ρ)

theorem triple_snd_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving (fun p : (A × B) × X => (p.1.2, p.2))
      ((μ.prod ν).prod ρ) (ν.prod ρ) :=
  MeasureTheory.QuasiMeasurePreserving.prodMap Measure.quasiMeasurePreserving_snd
    (Measure.QuasiMeasurePreserving.id ρ)

private theorem integral_mul_le_sqrt {Y : Type} [MeasurableSpace Y] {σ : Measure Y}
    {f g : Y → ℝ} (hf : MemLp f 2 σ) (hg : MemLp g 2 σ)
    (hf₀ : ∀ y, 0 ≤ f y) (hg₀ : ∀ y, 0 ≤ g y) :
    (∫ y, f y * g y ∂σ) ≤ Real.sqrt (∫ y, f y ^ 2 ∂σ) * Real.sqrt (∫ y, g y ^ 2 ∂σ) := by
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hf₀) (ae_of_all _ hg₀) (htwo.symm ▸ hf) (htwo.symm ▸ hg)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

private def sectionNorm {Y : Type} [MeasurableSpace Y] (ρ : Measure X)
    (f : Y × X → ℂ) (y : Y) : ℝ :=
  Real.sqrt (∫ x, ‖f (y, x)‖ ^ 2 ∂ρ)

private theorem sectionNorm_nonneg {Y : Type} [MeasurableSpace Y] (ρ : Measure X)
    (f : Y × X → ℂ) (y : Y) : 0 ≤ sectionNorm ρ f y :=
  Real.sqrt_nonneg _

private theorem sectionNorm_sq {Y : Type} [MeasurableSpace Y] (ρ : Measure X)
    (f : Y × X → ℂ) (y : Y) :
    sectionNorm ρ f y ^ 2 = ∫ x, ‖f (y, x)‖ ^ 2 ∂ρ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

private theorem sectionNorm_mem {Y : Type} [MeasurableSpace Y] {σ : Measure Y}
    [SigmaFinite σ] {f : Y × X → ℂ} (hf : MemLp f 2 (σ.prod ρ)) :
    MemLp (sectionNorm ρ f) 2 σ := by
  have hi := (sqInt hf).integral_prod_left
  have hm : AEStronglyMeasurable (sectionNorm ρ f) σ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  simpa only [sectionNorm_sq] using hi

private theorem sectionNorm_integral {Y : Type} [MeasurableSpace Y] {σ : Measure Y}
    [SigmaFinite σ] {f : Y × X → ℂ} (hf : MemLp f 2 (σ.prod ρ)) :
    (∫ y, sectionNorm ρ f y ^ 2 ∂σ) = ∫ p, ‖f p‖ ^ 2 ∂σ.prod ρ := by
  simp_rw [sectionNorm_sq]
  exact (integral_prod _ (sqInt hf)).symm

private theorem section_mem_ae {Y : Type} [MeasurableSpace Y] {σ : Measure Y}
    [SigmaFinite σ] {f : Y × X → ℂ} (hf : MemLp f 2 (σ.prod ρ)) :
    ∀ᵐ y ∂σ, MemLp (fun x => f (y, x)) 2 ρ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_left, (sqInt hf).prod_right_ae] with y hmeas hi
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hi

/-- A product bound on overlapping pairs controls both integrability and the integral norm. -/
theorem triple_bound {g : A × X → ℂ} {h : B × X → ℂ} {M : A × B → ℂ}
    {Z : (A × B) × X → ℂ}
    (hg : MemLp g 2 (μ.prod ρ)) (hh : MemLp h 2 (ν.prod ρ)) (hm : MemLp M 2 (μ.prod ν))
    (hz : AEStronglyMeasurable Z ((μ.prod ν).prod ρ))
    (hb : ∀ᵐ p ∂(μ.prod ν).prod ρ,
      ‖Z p‖ ≤ ‖M p.1‖ * ‖g (p.1.1, p.2)‖ * ‖h (p.1.2, p.2)‖) :
    Integrable Z ((μ.prod ν).prod ρ) ∧
      ‖∫ p, Z p ∂(μ.prod ν).prod ρ‖ ≤
        Real.sqrt (∫ p, ‖M p‖ ^ 2 ∂μ.prod ν) *
          Real.sqrt (∫ p, ‖g p‖ ^ 2 ∂μ.prod ρ) *
          Real.sqrt (∫ p, ‖h p‖ ^ 2 ∂ν.prod ρ) := by
  let G := sectionNorm ρ g
  let H := sectionNorm ρ h
  let P (p : A × B) := G p.1 * H p.2
  have hG : MemLp G 2 μ := sectionNorm_mem hg
  have hH : MemLp H 2 ν := sectionNorm_mem hh
  have hP₀ (p : A × B) : 0 ≤ P p :=
    mul_nonneg (sectionNorm_nonneg ρ g p.1) (sectionNorm_nonneg ρ h p.2)
  have hP : MemLp P 2 (μ.prod ν) := by
    apply (memLp_two_iff_integrable_sq (f := P) ?_).mpr
    · simpa only [P, mul_pow] using hG.integrable_sq.mul_prod hH.integrable_sq
    · exact (hG.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hH.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hMP : Integrable (fun p => ‖M p‖ * P p) (μ.prod ν) := hm.norm.integrable_mul hP
  have hs : ∀ᵐ p ∂μ.prod ν, Integrable (fun x => Z (p, x)) ρ ∧
      (∫ x, ‖Z (p, x)‖ ∂ρ) ≤ ‖M p‖ * P p := by
    filter_upwards [hz.prodMk_left, Measure.ae_ae_of_ae_prod hb,
      Measure.quasiMeasurePreserving_fst.ae (section_mem_ae hg),
      Measure.quasiMeasurePreserving_snd.ae (section_mem_ae hh)] with p hmeas hp hgp hhp
    have hmajor : Integrable (fun x => ‖M p‖ * ‖g (p.1, x)‖ * ‖h (p.2, x)‖) ρ := by
      simpa only [mul_assoc, Pi.mul_apply] using (hgp.norm.integrable_mul hhp.norm).const_mul ‖M p‖
    have hzp := hmajor.mono' hmeas hp
    refine ⟨hzp, (integral_mono_ae hzp.norm hmajor hp).trans ?_⟩
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mul_le_sqrt hgp.norm hhp.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (norm_nonneg _)
  have hinner : Integrable (fun p => ∫ x, ‖Z (p, x)‖ ∂ρ) (μ.prod ν) := by
    refine hMP.mono' hz.norm.integral_prod_right' (hs.mono fun p hp => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hp.2
  have hZ := (integrable_prod_iff hz).mpr ⟨hs.mono fun _ hp => hp.1, hinner⟩
  refine ⟨hZ, ?_⟩
  calc
    _ ≤ ∫ p, ‖Z p‖ ∂(μ.prod ν).prod ρ := norm_integral_le_integral_norm Z
    _ = ∫ p, ∫ x, ‖Z (p, x)‖ ∂ρ ∂μ.prod ν := integral_prod _ hZ.norm
    _ ≤ ∫ p, ‖M p‖ * P p ∂μ.prod ν := integral_mono_ae hinner hMP (hs.mono fun _ hp => hp.2)
    _ ≤ Real.sqrt (∫ p, ‖M p‖ ^ 2 ∂μ.prod ν) * Real.sqrt (∫ p, P p ^ 2 ∂μ.prod ν) :=
      integral_mul_le_sqrt hm.norm hP (fun _ => norm_nonneg _) hP₀
    _ = _ := by
      simp only [P, mul_pow]
      rw [integral_prod_mul (fun a => G a ^ 2) (fun b => H b ^ 2),
        Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _),
        show (∫ a, G a ^ 2 ∂μ) = _ from sectionNorm_integral hg,
        show (∫ b, H b ^ 2 ∂ν) = _ from sectionNorm_integral hh, mul_assoc]

end QG.Boson
