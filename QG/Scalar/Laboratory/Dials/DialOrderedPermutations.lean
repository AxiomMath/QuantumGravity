import QG.Scalar.Laboratory.Dials.DialOrderedBlocks
import QG.Scalar.Fields.Occupation.FockSector

/-! Simultaneous permutations of the original momentum and screen coordinates. -/

noncomputable section

set_option maxHeartbeats 1000000

open Filter MeasureTheory QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private AmbientSector sectorRep sectorRep_memLp from QG.Boson.Completion
open private ambientWave ambientWave_rep ambient_eq permuted_product
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

variable {n : ℕ}

private def dialSpinPerm (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Spins n) →L[ℂ] EuclideanSpace ℂ (Spins n) :=
  let e := Equiv.piCongrLeft (fun _ : Fin n => Component) σ
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toLinearIsometry.toContinuousLinearMap

private theorem dialSpinPerm_apply (σ : Equiv.Perm (Fin n))
    (v : EuclideanSpace ℂ (Spins n)) (i : Spins n) : dialSpinPerm σ v i = v (i ∘ σ) := by
  let e := Equiv.piCongrLeft (fun _ : Fin n => Component) σ
  have he : e.symm i = i ∘ σ := by
    funext j
    exact Equiv.piCongrLeft_symm_apply (fun _ : Fin n => Component) σ i j
  change v (e.symm i) = _
  rw [he]

private def dialAmbientPerm (σ : Equiv.Perm (Fin n)) : AmbientSector n →L[ℂ] AmbientSector n :=
  ((dialSpinPerm σ).compLpL 2 volume).comp
    (Lp.compMeasurePreservingₗᵢ ℂ _ (shell_perm_preserving σ)).toContinuousLinearMap

private theorem dialAmbientPerm_rep (σ : Equiv.Perm (Fin n)) (v : AmbientSector n) :
    sectorRep (dialAmbientPerm σ v) =ᵐ[volume]
      fun k i => sectorRep v (k ∘ σ) (i ∘ σ) := by
  let U : AmbientSector n →ₗᵢ[ℂ] AmbientSector n :=
    Lp.compMeasurePreservingₗᵢ ℂ _ (shell_perm_preserving σ)
  filter_upwards [(dialSpinPerm σ).coeFn_compLpL (U v),
    Lp.coeFn_compMeasurePreserving v (shell_perm_preserving σ)] with k h₁ h₂
  funext i
  change dialAmbientPerm σ v k i = v (k ∘ σ) (i ∘ σ)
  change (dialSpinPerm σ).compLpL 2 volume (U v) k i = _
  change U v k = v (k ∘ σ) at h₂
  rw [h₁, dialSpinPerm_apply, h₂]

/-- Simultaneously permute the momentum and spin coordinates on the ordered sector. -/
def dialOrderedPerm (σ : Equiv.Perm (Fin n)) : dialOrderedSpace n →L[ℂ] dialOrderedSpace n :=
  ((dialAmbientPerm σ).comp (dialOrderedSpace n).subtypeL).codRestrict (dialOrderedSpace n)
    fun v => by
      have hv : ∀ᵐ k ∂volume, ∀ i j, Screen (k j)
          fun a => sectorRep (v : AmbientSector n) k (Function.update i j a) := v.property
      change ∀ᵐ k ∂volume, ∀ i j, Screen (k j)
        fun a => sectorRep (dialAmbientPerm σ (v : AmbientSector n)) k (Function.update i j a)
      filter_upwards [dialAmbientPerm_rep σ (v : AmbientSector n),
        (shell_perm_preserving σ).quasiMeasurePreserving.ae hv] with k hP hScreen i j
      rw [hP]
      simp_rw [show ∀ a, Function.update i j a ∘ σ = Function.update (i ∘ σ) (σ.symm j) a by
        intro a
        simpa only [Equiv.apply_symm_apply] using
          Function.update_comp_eq_of_injective i σ.injective (σ.symm j) a]
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hScreen (i ∘ σ) (σ.symm j)

theorem dialOrderedPerm_rep (σ : Equiv.Perm (Fin n)) (v : dialOrderedSpace n) :
    sectorRep (dialOrderedPerm σ v : AmbientSector n) =ᵐ[volume]
      fun k i => sectorRep (v : AmbientSector n) (k ∘ σ) (i ∘ σ) :=
  dialAmbientPerm_rep σ v

theorem dialOrderedPerm_point (σ : Equiv.Perm (Fin n)) (f : Fin n → dialScreen) :
    dialOrderedPerm σ (dialOrderedPoint n f) = dialOrderedPoint n (f ∘ σ.symm) := by
  apply Subtype.ext
  apply ambient_eq
  filter_upwards [dialOrderedPerm_rep σ (dialOrderedPoint n f),
    (shell_perm_preserving σ).quasiMeasurePreserving.ae (dialOrderedPoint_rep n f),
    dialOrderedPoint_rep n (f ∘ σ.symm)] with k hp hf hg
  rw [hp, hg]
  funext i
  rw [hf]
  exact permuted_product _ σ _ _

theorem dialOrderedMap_perm (A : dialScreen →L[ℂ] dialScreen) (σ : Equiv.Perm (Fin n)) :
    (dialOrderedMap A n).comp (dialOrderedPerm σ) = (dialOrderedPerm σ).comp (dialOrderedMap A n) := by
  apply onTotal (dialOrderedPoint_total n)
  intro f
  simp only [ContinuousLinearMap.comp_apply, dialOrderedPerm_point, dialOrderedMap_point,
    Function.comp_assoc]

/-- Take the ordered L² class of an exact original symmetric sector wave. -/
def dialOrderedOfWave (f : Sector n) (hf : SymmetricSector f) : dialOrderedSpace n :=
  ⟨ambientWave f hf.1, by
    filter_upwards [ambientWave_rep f hf.1, hf.2.2] with k he hScreen
    simpa only [he] using hScreen⟩

theorem dialOrderedOfWave_rep (f : Sector n) (hf : SymmetricSector f) :
    sectorRep (dialOrderedOfWave f hf : AmbientSector n) =ᵐ[volume] f :=
  ambientWave_rep f hf.1

private theorem dialOrderedOfWave_perm (f : Sector n) (hf : SymmetricSector f)
    (σ : Equiv.Perm (Fin n)) : dialOrderedPerm σ (dialOrderedOfWave f hf) = dialOrderedOfWave f hf := by
  let v := dialOrderedOfWave f hf
  apply Subtype.ext
  apply ambient_eq
  filter_upwards [dialOrderedPerm_rep σ v, dialOrderedOfWave_rep f hf,
    (shell_perm_preserving σ).quasiMeasurePreserving.ae (dialOrderedOfWave_rep f hf), hf.2.1 σ]
    with k hp he hσ hs
  rw [hp, he]
  funext i
  rw [hσ, hs]

/-- The transported repeated one-body map preserves the original symmetric Fock wave conditions. -/
theorem dialOrderedMap_symmetric (A : dialScreen →L[ℂ] dialScreen) (f : Sector n)
    (hf : SymmetricSector f) :
    SymmetricSector (sectorRep (dialOrderedMap A n (dialOrderedOfWave f hf) : AmbientSector n)) := by
  let v := dialOrderedMap A n (dialOrderedOfWave f hf)
  refine ⟨sectorRep_memLp (v : AmbientSector n), fun σ => ?_, v.property⟩
  have h := DFunLike.congr_fun (dialOrderedMap_perm A σ) (dialOrderedOfWave f hf)
  change dialOrderedMap A n (dialOrderedPerm σ (dialOrderedOfWave f hf)) = dialOrderedPerm σ v at h
  rw [dialOrderedOfWave_perm] at h
  filter_upwards [dialOrderedPerm_rep σ v] with k hk i
  rw [← h] at hk
  exact (congrFun hk i).symm

/-- Realize the mapped wave as a vector on the original Fock carrier in the same sector. -/
theorem exists_dialOrderedMap_singleSector {H : Hilbert} (s : Sectors H)
    (A : dialScreen →L[ℂ] dialScreen) (v : H.E) :
    ∃ w, s.wave n w =ᵐ[volume]
        sectorRep (dialOrderedMap A n (dialOrderedOfWave (s.wave n v) (s.valid n v)) : AmbientSector n) ∧
      ∀ m, m ≠ n → s.wave m w =ᵐ[volume] 0 :=
  QG.Scalar.Fields.single_sector s (dialOrderedMap_symmetric A (s.wave n v) (s.valid n v))

end QG.Scalar.Laboratory
