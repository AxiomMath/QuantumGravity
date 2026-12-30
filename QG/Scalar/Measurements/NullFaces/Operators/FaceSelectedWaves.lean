import QG.Scalar.Measurements.NullFaces.Operators.FacePrefixOccupation

/-! The finite selected one-body projection and its exact complement. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson

variable {ι : Type} {u : ι → Amp} {s : Finset ι}

def faceModeWave (u : ι → Amp) (s : Finset ι) (c : s → ℂ) : Amp :=
  ∑ i, c i • u i

theorem faceModeWave_valid (hu : ∀ i, Amplitude (u i)) (c : s → ℂ) :
    Amplitude (faceModeWave u s c) :=
  faceAmplitude_sum Finset.univ fun i => amplitude_smul _ (hu i)

theorem faceModeWave_coord (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (c : s → ℂ) (i : s) : pairAmp (u i) (faceModeWave u s c) = c i := by
  rw [← ampLp_inner (hu i) (faceModeWave_valid hu c), faceModeWave,
    faceAmpLp_sum _ (fun j : s => amplitude_smul (c j) (hu j)), inner_sum, Finset.sum_eq_single i]
  · rw [ampLp_smul _ (hu i), inner_smul_right, ampLp_inner (hu i) (hu i), hOrtho,
      ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [ampLp_smul _ (hu j), inner_smul_right, ampLp_inner (hu i) (hu j), hOrtho,
      ite_eq_right ((Ne.symm hj) ∘ Subtype.ext), mul_zero]
  · simp

@[simp] theorem faceModeWave_zero (u : ι → Amp) (s : Finset ι) :
    faceModeWave u s 0 = 0 := by simp [faceModeWave]

theorem faceFamilyAmplitude_modeWave (u : ι → Amp) (s : Finset ι) (f : Amp) :
    faceFamilyAmplitude u s f = faceModeWave u s fun i => pairAmp (u i) f := by
  rw [faceFamilyAmplitude, faceModeWave, ← Finset.sum_attach, Finset.attach_eq_univ]

theorem faceModeWave_self (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (c : s → ℂ) : faceFamilyAmplitude u s (faceModeWave u s c) = faceModeWave u s c := by
  rw [faceFamilyAmplitude_modeWave]
  simp_rw [faceModeWave_coord hu hOrtho c]

theorem faceFamilyAmplitude_zero_of_orthogonal {f : Amp}
    (hf : ∀ i ∈ s, pairAmp (u i) f = 0) : faceFamilyAmplitude u s f = 0 := by
  unfold faceFamilyAmplitude
  exact Finset.sum_eq_zero fun i hi => by rw [hf i hi, zero_smul]

theorem faceFamilyAmplitude_zero (u : ι → Amp) (s : Finset ι) :
    faceFamilyAmplitude u s 0 = 0 := by
  apply faceFamilyAmplitude_zero_of_orthogonal
  intro i _
  simp [pairAmp]

theorem faceFamilyAmplitude_remainder_orthogonal (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    {f : Amp} (hf : Amplitude f) (i : ι) (hi : i ∈ s) :
    pairAmp (u i) (f - faceFamilyAmplitude u s f) = 0 := by
  have hP := faceFamilyAmplitude_valid hu s f
  rw [← ampLp_inner (hu i) (amplitude_sub hf hP), ampLp_sub hf hP, inner_sub_right,
    ampLp_inner (hu i) hf, ampLp_inner (hu i) hP,
    faceFamilyAmplitude_pair_self hu s f hOrtho hi, sub_self]

theorem faceFamilyAmplitude_add (hu : ∀ i, Amplitude (u i))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    faceFamilyAmplitude u s (f + g) = faceFamilyAmplitude u s f + faceFamilyAmplitude u s g := by
  unfold faceFamilyAmplitude
  simp_rw [pair_add_right hf hg (hu _), add_smul, Finset.sum_add_distrib]

theorem faceFamilyAmplitude_symmetric (hu : ∀ i, Amplitude (u i))
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (faceFamilyAmplitude u s f) g = pairAmp f (faceFamilyAmplitude u s g) := by
  rw [← pair_conj g, faceFamilyAmplitude_pair hu s hf, faceFamilyAmplitude_pair hu s hg, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, pair_conj (u i) f, pair_conj g (u i), mul_comm]

theorem faceFamilyAmplitude_split_pair (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    pairAmp (faceFamilyAmplitude u s f) (faceFamilyAmplitude u s g) +
      pairAmp (f - faceFamilyAmplitude u s f) (g - faceFamilyAmplitude u s g) = pairAmp f g := by
  let p := faceFamilyAmplitude u s
  have hpf := faceFamilyAmplitude_valid hu s f
  have hpg := faceFamilyAmplitude_valid hu s g
  have hSelf : p (p g) = p g := by
    change faceFamilyAmplitude u s (faceFamilyAmplitude u s g) = faceFamilyAmplitude u s g
    rw [faceFamilyAmplitude_modeWave u s g, faceModeWave_self hu hOrtho]
  rw [← ampLp_inner (amplitude_sub hf hpf) (amplitude_sub hg hpg), ampLp_sub hf hpf,
    ampLp_sub hg hpg, inner_sub_left, inner_sub_right, inner_sub_right, ampLp_inner hf hg,
    ampLp_inner hf hpg, ampLp_inner hpf hg, ampLp_inner hpf hpg]
  have h := faceFamilyAmplitude_symmetric (s := s) hu hf hpg
  change pairAmp (p f) (p g) = pairAmp f (p (p g)) at h
  rw [hSelf] at h
  rw [faceFamilyAmplitude_symmetric (s := s) hu hf hg, h]
  ring

end QG.Scalar.Laboratory
