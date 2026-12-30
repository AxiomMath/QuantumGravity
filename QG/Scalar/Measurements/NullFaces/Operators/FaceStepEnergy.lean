import QG.Scalar.Measurements.NullFaces.Operators.FaceMomentumCount
import QG.Boson.AmpSpace
import QG.Recognition.Fourier

/-! Additive shell energy for an arbitrary measurable one-body step symbol. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition

variable {H : Hilbert} {hbar : ℝ} {e : Space3 → ℝ}

/-- The total energy is the sum of the actual one-body multiplier on the shell. -/
def faceStepEnergyShell (e : Space3 → ℝ) (he : Measurable e) : ShellObservable ℝ where
  value _ k := ∑ j, e (k j)
  measurable _ := Finset.measurable_sum _ fun j _ => he.comp (measurable_pi_apply j)
  perm _ σ k := Equiv.sum_comp σ fun j => e (k j)

def faceStepEnergy (F : Fock H hbar) (he : Measurable e) : Spectrum H :=
  (faceStepEnergyShell e he).spectral (faceFockSectors F)

def faceStepPhase (e : Space3 → ℝ) (t : ℝ) (f : Amp) : Amp :=
  fun k => wave t (e k) • f k

theorem faceStepPhase_valid (he : Measurable e) (t : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (faceStepPhase e t f) := by
  constructor
  · intro i
    have hm := (waveBB t).1.comp he
    have hMeas : AEStronglyMeasurable (fun k => wave t (e k) * f k i) volume :=
      hm.aestronglyMeasurable.mul ((hf.1 i).aestronglyMeasurable)
    exact (hf.1 i).mono hMeas (Eventually.of_forall fun k => by
      change ‖wave t (e k) * f k i‖ ≤ ‖f k i‖
      rw [norm_mul, waveNorm, one_mul])
  · filter_upwards [hf.2] with k hk
    exact screen_smul _ hk

private theorem faceEnergy_wave_sum {d : ℕ} (q : Fin d → ℝ) (t : ℝ) :
    wave t (∑ j, q j) = ∏ j, wave t (q j) := by
  simp only [wave, ← Complex.exp_sum, Finset.mul_sum, Complex.ofReal_sum]

theorem faceStepEnergy_exp (F : Fock H hbar) (he : Measurable e) (t : ℝ)
    {f : Amp} (hf : Amplitude f) :
    (faceStepEnergy F he).bounded (wave t) (F.expVec f) =
      F.expVec (faceStepPhase e t f) := by
  apply (faceFockSectors F).ext
  intro n
  filter_upwards [(faceStepEnergyShell e he).spectral_bounded (faceFockSectors F) (waveBB t) n
    (F.expVec f), F.exponential f hf n, F.exponential _ (faceStepPhase_valid he t hf) n]
    with k hF hInput hOutput
  change F.wave n ((faceStepEnergy F he).bounded (wave t) (F.expVec f)) k =
    F.wave n (F.expVec (faceStepPhase e t f)) k
  change F.wave n ((faceStepEnergy F he).bounded (wave t) (F.expVec f)) k =
    wave t (∑ j : Fin n, e (k j)) • F.wave n (F.expVec f) k at hF
  rw [hF, hInput, hOutput]
  funext i
  change wave t (∑ j : Fin n, e (k j)) * ((∏ j, f (k j) (i j)) / (Real.sqrt n.factorial : ℂ)) =
    (∏ j, wave t (e (k j)) * f (k j) (i j)) / (Real.sqrt n.factorial : ℂ)
  rw [faceEnergy_wave_sum, Finset.prod_mul_distrib, mul_div_assoc]

/-- A mode supported at a single step value is a one-body phase eigenvector. -/
theorem faceStepPhase_eigen (t energy : ℝ) {f : Amp}
    (hSupport : ∀ᵐ k ∂volume, e k ≠ energy → f k = 0) :
    faceStepPhase e t f =ᵐ[volume] wave t energy • f := by
  filter_upwards [hSupport] with k hk
  by_cases h : e k = energy
  · simp [faceStepPhase, h]
  · change wave t (e k) • f k = wave t energy • f k
    rw [hk h, smul_zero, smul_zero]

end QG.Scalar.Laboratory
