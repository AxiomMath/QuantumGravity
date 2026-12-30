import Mathlib.Analysis.Fourier.LpSpace
import QG.Recognition.Stone

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal FourierTransform SchwartzMap

namespace QG.Boson.Characteristics
open ScalarModel Recognition

abbrev TimeL2 (H : Hilbert) := Lp H.E 2 (volume : Measure ℝ)

theorem shiftPreserving (t : ℝ) :
    MeasurePreserving (fun s : ℝ => s + t) volume volume :=
  measurePreserving_add_right volume t

def shift {H : Hilbert} (t : ℝ) : TimeL2 H →ₗᵢ[ℂ] TimeL2 H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shiftPreserving t)

theorem coe_shift {H : Hilbert} (t : ℝ) (f : TimeL2 H) :
    shift t f =ᵐ[volume] fun s => f (s + t) :=
  Lp.coeFn_compMeasurePreserving f (shiftPreserving t)

def phase (t ξ : ℝ) : ℂ := wave t (2 * Real.pi * ξ)

theorem phase_norm (t ξ : ℝ) : ‖phase t ξ‖ = 1 := waveNorm _ _

private theorem modulationMeas {H : Hilbert} (t : ℝ) (f : TimeL2 H) :
    AEStronglyMeasurable (fun ξ => phase t ξ • f ξ) volume :=
  (((waveBB t).1.comp (by fun_prop)).aestronglyMeasurable).smul (Lp.aestronglyMeasurable f)

private theorem modulationSeminorm {H : Hilbert} (t : ℝ) (f : TimeL2 H) :
    eLpNorm (fun ξ => phase t ξ • f ξ) 2 volume = eLpNorm f 2 volume :=
  eLpNorm_congr_norm_ae (modulationMeas t f) (Lp.aestronglyMeasurable f)
    (ae_of_all _ fun ξ => by simp [norm_smul, phase_norm])

private theorem modulationMem {H : Hilbert} (t : ℝ) (f : TimeL2 H) :
    MemLp (fun ξ => phase t ξ • f ξ) 2 volume := by
  rw [memLp_iff, modulationSeminorm]
  exact Lp.memLp f

private def modulated {H : Hilbert} (t : ℝ) (f : TimeL2 H) : TimeL2 H :=
  (modulationMem t f).toLp _

private theorem coe_modulated {H : Hilbert} (t : ℝ) (f : TimeL2 H) :
    modulated t f =ᵐ[volume] fun ξ => phase t ξ • f ξ :=
  (modulationMem t f).coeFn_toLp

def modulate {H : Hilbert} (t : ℝ) : TimeL2 H →ₗᵢ[ℂ] TimeL2 H where
  toFun := modulated t
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coe_modulated t (f + g), coe_modulated t f, coe_modulated t g,
      Lp.coeFn_add f g, Lp.coeFn_add (modulated t f) (modulated t g)] with ξ hfg hf hg ha hb
    change modulated t (f + g) ξ = (modulated t f + modulated t g) ξ
    rw [hfg, hb, Pi.add_apply, hf, hg, ha, Pi.add_apply, smul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coe_modulated t (c • f), coe_modulated t f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (modulated t f)] with ξ hcf hf ha hb
    change modulated t (c • f) ξ = (c • modulated t f) ξ
    rw [hcf, hb, Pi.smul_apply, hf, ha, Pi.smul_apply, smul_comm]
  norm_map' f := by
    change ‖modulated t f‖ = ‖f‖
    rw [modulated, Lp.norm_toLp, Lp.norm_def, modulationSeminorm]

theorem coe_modulate {H : Hilbert} (t : ℝ) (f : TimeL2 H) :
    modulate t f =ᵐ[volume] fun ξ => phase t ξ • f ξ :=
  coe_modulated t f

private theorem fourier_comp_add {H : Hilbert} (f : ℝ → H.E) (t ξ : ℝ) :
    𝓕 (f ∘ fun s => s + t) ξ = phase t ξ • 𝓕 f ξ := by
  have h (g : ℝ → H.E) (x : ℝ) : 𝓕 g x = Fourier.fourierIntegral Real.fourierChar volume g x := by
    rw [Real.fourier_real_eq]
    rfl
  rw [h, h, Fourier.fourierIntegral_comp_add_right]
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 1
  unfold phase wave
  congr 1
  push_cast
  ring

private theorem shift_schwartz {H : Hilbert} (t : ℝ) (f : 𝓢(ℝ, H.E)) :
    shift t (f.toLp 2) = (SchwartzMap.compSubConstCLM ℂ (-t) f).toLp 2 := by
  apply Lp.ext
  filter_upwards [coe_shift t (f.toLp 2),
    (shiftPreserving t).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 2),
    (SchwartzMap.compSubConstCLM ℂ (-t) f).coeFn_toLp 2] with s h₁ h₂ h₃
  rw [h₁, h₃, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  exact h₂

theorem fourier_shift {H : Hilbert} (t : ℝ) (f : TimeL2 H) :
    𝓕 (shift t f) = modulate t (𝓕 f) := by
  apply DenseRange.induction_on (p := fun g : TimeL2 H => 𝓕 (shift t g) = modulate t (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · have hc : Continuous (fun g : TimeL2 H => 𝓕 g) :=
      (Lp.fourierTransformₗᵢ ℝ H.E).continuous
    exact isClosed_eq (hc.comp (shift t).continuous) ((modulate t).continuous.comp hc)
  intro g
  change 𝓕 (shift t (g.toLp 2)) = modulate t (𝓕 (g.toLp 2))
  rw [shift_schwartz, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (SchwartzMap.compSubConstCLM ℂ (-t) g)).coeFn_toLp 2,
    (𝓕 g).coeFn_toLp 2, coe_modulate t ((𝓕 g).toLp 2)] with ξ h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  simp only [SchwartzMap.fourier_coe]
  have hg : ⇑(SchwartzMap.compSubConstCLM ℂ (-t) g) = g ∘ fun s => s + t := by
    ext s
    simp [SchwartzMap.compSubConstCLM_apply]
  rw [hg, fourier_comp_add]

end QG.Boson.Characteristics
