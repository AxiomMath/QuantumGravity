import QG.Scalar.Measurements.NullFaces.Operators.FaceModeTightness
import QG.Boson.AmpSpace

/-! The zero-particle subspace of a prescribed family of one-body modes. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Boson

variable {H : Hilbert} {hbar : ℝ} {ι : Type*}

theorem faceAmplitude_sum {u : ι → Amp} (s : Finset ι) (hu : ∀ i, Amplitude (u i)) :
    Amplitude (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert i s hi h =>
    rw [Finset.sum_insert hi]
    exact amplitude_add (hu i) h

theorem faceAmpLp_sum {u : ι → Amp} (s : Finset ι) (hu : ∀ i, Amplitude (u i)) :
    ampLp (∑ i ∈ s, u i) = ∑ i ∈ s, ampLp (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi h =>
    rw [Finset.sum_insert hi, ampLp_add (hu i) (faceAmplitude_sum s hu), h, Finset.sum_insert hi]

def faceFamilyAmplitude (u : ι → Amp) (s : Finset ι) (f : Amp) : Amp :=
  ∑ i ∈ s, pairAmp (u i) f • u i

theorem faceFamilyAmplitude_valid {u : ι → Amp} (hu : ∀ i, Amplitude (u i))
    (s : Finset ι) (f : Amp) : Amplitude (faceFamilyAmplitude u s f) :=
  faceAmplitude_sum s fun i => amplitude_smul _ (hu i)

theorem faceFamilyAmplitude_pair {u : ι → Amp} (hu : ∀ i, Amplitude (u i))
    (s : Finset ι) {f g : Amp} (hg : Amplitude g) :
    pairAmp g (faceFamilyAmplitude u s f) = ∑ i ∈ s, pairAmp (u i) f * pairAmp g (u i) := by
  rw [← ampLp_inner hg (faceFamilyAmplitude_valid hu s f), faceFamilyAmplitude,
    faceAmpLp_sum s (fun i => amplitude_smul _ (hu i)), inner_sum]
  simp_rw [ampLp_smul _ (hu _), inner_smul_right, ampLp_inner hg (hu _)]

theorem faceFamilyAmplitude_pair_self [DecidableEq ι] {u : ι → Amp} (hu : ∀ i, Amplitude (u i))
    (s : Finset ι) (f : Amp)
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    {i : ι} (hi : i ∈ s) :
    pairAmp (u i) (faceFamilyAmplitude u s f) = pairAmp (u i) f := by
  classical
  rw [faceFamilyAmplitude_pair hu s (hu i), Finset.sum_eq_single i]
  · simp [hOrtho]
  · intro j _ hji
    simp [hOrtho, Ne.symm hji]
  · exact fun h => False.elim (h hi)

/-- The unoccupied subspace is the symmetric Fock space over the
orthogonal complement of the selected one-body family. -/
def faceFamilyVacuumSpace (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) : Submodule ℂ H.E :=
  (Submodule.span ℂ {v | ∃ f : Amp, Amplitude f ∧
    (∀ i ∈ s, pairAmp (u i) f = 0) ∧ v = F.expVec f}).topologicalClosure

instance (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) :
    (faceFamilyVacuumSpace F u s).HasOrthogonalProjection := by
  have h : IsClosed (faceFamilyVacuumSpace F u s : Set H.E) := Submodule.isClosed_topologicalClosure _
  let := h.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

def faceFamilyOccupation (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) : Op H :=
  1 - (faceFamilyVacuumSpace F u s).starProjection

theorem faceFamilyOccupation_projection (F : Fock H hbar) (u : ι → Amp) (s : Finset ι) :
    IsStarProjection (faceFamilyOccupation F u s) :=
  (isStarProjection_starProjection (U := faceFamilyVacuumSpace F u s)).one_sub

theorem faceFamilyOccupation_nested (F : Fock H hbar) (u : ι → Amp) :
    Monotone (fun s : Finset ι => (faceFamilyOccupation F u s).range) := by
  intro s t hst
  simp only [faceFamilyOccupation, ← Submodule.starProjection_orthogonal',
    Submodule.range_starProjection]
  apply Submodule.orthogonal_le
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨f, hf, hOrtho, rfl⟩
  exact ⟨f, hf, fun i hi => hOrtho i (hst hi), rfl⟩

/-- The actual finite-prefix unused occupation operators, before strong
exhaustion, using all canonical particle sectors. -/
def faceFamilyExhaustion (F : Fock H hbar) (u : ℕ → Amp) : FaceModeExhaustion H where
  finiteOccupation n := faceFamilyOccupation F u (Finset.range n)
  finiteProjection n := faceFamilyOccupation_projection F u (Finset.range n)
  nested := (faceFamilyOccupation_nested F u).comp Finset.range_mono

theorem faceFock_exp_pair (F : Fock H hbar) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ⟪F.expVec f, F.expVec g⟫_ℂ = Complex.exp (pairAmp f g) :=
  (F.inner _ _).unique ((exponential_sum f g).congr_fun fun n =>
    sectorInner_congr (F.exponential f hf n) (F.exponential g hg n))

/-- Removing the finite occupation event acts on coherent waves by
projecting the one-body amplitude away from the selected modes. -/
theorem faceFamilyOccupation_keep_coherent [DecidableEq ι] (F : Fock H hbar) {u : ι → Amp}
    (hu : ∀ i, Amplitude (u i)) (s : Finset ι)
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0) {f : Amp}
    (hf : Amplitude f) :
    (1 - faceFamilyOccupation F u s) (F.expVec f) =
      F.expVec (f - faceFamilyAmplitude u s f) := by
  let p := faceFamilyAmplitude u s f
  let K := faceFamilyVacuumSpace F u s
  have hp : Amplitude p := faceFamilyAmplitude_valid hu s f
  have hNew := amplitude_sub hf hp
  have hResidual (i : ι) (hi : i ∈ s) : pairAmp (u i) (f - p) = 0 := by
    rw [← ampLp_inner (hu i) hNew, ampLp_sub hf hp, inner_sub_right,
      ampLp_inner (hu i) hf, ampLp_inner (hu i) hp, faceFamilyAmplitude_pair_self hu s f hOrtho hi,
      sub_self]
  simp only [faceFamilyOccupation, sub_sub_cancel]
  have hMem : F.expVec (f - p) ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, hNew, hResidual, rfl⟩)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hMem
  let L := innerSL ℂ (F.expVec f - F.expVec (f - p))
  have hK : K ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨g, hg, hOrth, rfl⟩
      change ⟪F.expVec f - F.expVec (f - p), F.expVec g⟫_ℂ = 0
      have hZero : pairAmp g p = 0 := by
        rw [faceFamilyAmplitude_pair hu s hg]
        apply Finset.sum_eq_zero
        intro i hi
        have hg0 := hOrth i hi
        rw [← pair_conj (u i) g, hg0, map_zero, mul_zero]
      have hPair : pairAmp (f - p) g = pairAmp f g := by
        rw [← ampLp_inner hNew hg, ampLp_sub hf hp, inner_sub_left, ampLp_inner hf hg,
          ampLp_inner hp hg, ← pair_conj g p, hZero, map_zero, sub_zero]
      rw [inner_sub_left, faceFock_exp_pair F hf hg, faceFock_exp_pair F hNew hg, hPair, sub_self]
    · exact L.isClosed_ker
  exact fun g hg => hK hg

end QG.Scalar.Laboratory
