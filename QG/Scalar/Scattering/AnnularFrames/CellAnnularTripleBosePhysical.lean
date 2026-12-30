import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseLp

/-! The sorted-wave identification on the physical three-particle cut. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson

local instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤

open private ae_tripleLabelProduct_iff from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseLp

abbrev triplePhysicalMeasure (b : Bool) : Measure (tripleLabelledPiece b) :=
  Measure.comap (Subtype.val : tripleLabelledPiece b → Shell 3) (occupationRestMeasure 1)

def triplePhysicalPerm (b : Bool) (τ : Equiv.Perm (Fin 3))
    (q : tripleLabelledPiece b) : tripleLabelledPiece b :=
  ⟨q.val ∘ τ, (tripleLabelledPiece_perm b τ q.val).mpr q.property⟩

theorem sortedTripleLabelChart_perm (b : Bool) (τ : Equiv.Perm (Fin 3)) (z : TripleLabelSpace b) :
    sortedTripleLabelChart b (z.1, τ.trans z.2) =
      triplePhysicalPerm b τ (sortedTripleLabelChart b z) :=
  Subtype.ext rfl

private def triplePhysicalToLabel (b : Bool) :
    Lp (FixedTotalSpin 1) 2 (triplePhysicalMeasure b) →ₗᵢ[ℂ]
      Lp (FixedTotalSpin 1) 2 (tripleLabelProduct b) :=
  Lp.compMeasurePreservingₗᵢ ℂ (sortedTripleLabelChart b)
    (sortedTripleLabelChart_measurePreserving b)

private theorem ae_triplePhysicalToLabel (b : Bool) (f : Lp (FixedTotalSpin 1) 2
    (triplePhysicalMeasure b)) :
    ⇑(triplePhysicalToLabel b f) =ᵐ[tripleLabelProduct b] f ∘ sortedTripleLabelChart b :=
  Lp.coeFn_compMeasurePreserving f (sortedTripleLabelChart_measurePreserving b)

private theorem ae_triplePhysicalToLabel_perm (b : Bool)
    (f : Lp (FixedTotalSpin 1) 2 (triplePhysicalMeasure b)) (τ : Equiv.Perm (Fin 3)) :
    ∀ᵐ z ∂tripleLabelProduct b, triplePhysicalToLabel b f (z.1, τ.trans z.2) =
      f (triplePhysicalPerm b τ (sortedTripleLabelChart b z)) := by
  apply ae_tripleLabelProduct_iff.mpr
  intro σ
  have h := ae_tripleLabelProduct_iff.mp (ae_triplePhysicalToLabel b f) (τ.trans σ)
  filter_upwards [h] with q hq
  change triplePhysicalToLabel b f (q, τ.trans σ) =
    f (sortedTripleLabelChart b (q, τ.trans σ)) at hq
  have hperm := sortedTripleLabelChart_perm b τ (q, σ)
  rw [← hperm]
  exact hq

/-- The ordinary screened Bose submodule over the physical restricted cut. -/
def triplePhysicalBoseSpace (b : Bool) : Submodule ℂ
    (Lp (FixedTotalSpin 1) 2 (triplePhysicalMeasure b)) :=
  (tripleBoseLabelSpace b).comap (triplePhysicalToLabel b).toLinearMap

theorem mem_triplePhysicalBoseSpace_iff (b : Bool)
    (f : Lp (FixedTotalSpin 1) 2 (triplePhysicalMeasure b)) :
    f ∈ triplePhysicalBoseSpace b ↔
      (∀ᵐ q ∂triplePhysicalMeasure b, SpinScreened q.val (f q).ofLp) ∧
      ∀ τ : Equiv.Perm (Fin 3), ∀ᵐ q ∂triplePhysicalMeasure b,
        f (triplePhysicalPerm b τ q) = tripleSpinRelabel τ (f q) := by
  let e : TripleLabelSpace b ≃ᵐ tripleLabelledPiece b := sortedTripleLabelChart b
  have hme : Measure.map e (tripleLabelProduct b) = triplePhysicalMeasure b :=
    (sortedTripleLabelChart_measurePreserving b).map_eq
  have hae {P : tripleLabelledPiece b → Prop} :
      (∀ᵐ q ∂triplePhysicalMeasure b, P q) ↔ ∀ᵐ z ∂tripleLabelProduct b, P (e z) := by
    rw [← hme]
    exact e.measurableEmbedding.ae_map_iff
  change triplePhysicalToLabel b f ∈ tripleBoseLabelSpace b ↔ _
  rw [mem_tripleBoseLabelSpace_iff]
  constructor
  · intro h
    refine ⟨hae.mpr ?_, fun τ => hae.mpr ?_⟩
    · filter_upwards [h.1, ae_triplePhysicalToLabel b f] with z hs hz
      rwa [hz] at hs
    · filter_upwards [h.2 τ, ae_triplePhysicalToLabel b f, ae_triplePhysicalToLabel_perm b f τ]
        with z hb h₁ h₂
      rwa [h₁, h₂] at hb
  · intro h
    refine ⟨?_, fun τ => ?_⟩
    · filter_upwards [hae.mp h.1, ae_triplePhysicalToLabel b f] with z hs hz
      rwa [hz]
    · filter_upwards [hae.mp (h.2 τ), ae_triplePhysicalToLabel b f, ae_triplePhysicalToLabel_perm b f τ]
        with z hb h₁ h₂
      rwa [h₁, h₂]

private def triplePhysicalBoseToLabel (b : Bool) : triplePhysicalBoseSpace b →ₗᵢ[ℂ] tripleBoseLabelSpace b where
  toFun f := ⟨triplePhysicalToLabel b f.val, f.property⟩
  map_add' f g := Subtype.ext ((triplePhysicalToLabel b).map_add f.val g.val)
  map_smul' c f := Subtype.ext ((triplePhysicalToLabel b).map_smul c f.val)
  norm_map' f := (triplePhysicalToLabel b).norm_map f.val

/-- The actual Bose subspace on the cut is onto the six-label coordinate
subspace, with precisely the occupation rest measure on both sides. -/
def triplePhysicalBoseLabelEquiv (b : Bool) : triplePhysicalBoseSpace b ≃ₗᵢ[ℂ] tripleBoseLabelSpace b := by
  apply LinearIsometryEquiv.ofSurjective (triplePhysicalBoseToLabel b)
  intro f
  let e : TripleLabelSpace b ≃ᵐ tripleLabelledPiece b := sortedTripleLabelChart b
  let he : MeasurePreserving e (tripleLabelProduct b) (triplePhysicalMeasure b) :=
    sortedTripleLabelChart_measurePreserving b
  let g := Lp.compMeasurePreserving e.symm (MeasurePreserving.symm e he) f.val
  have hg : triplePhysicalToLabel b g = f.val := by
    apply Lp.ext
    filter_upwards [ae_triplePhysicalToLabel b g,
      he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f.val (MeasurePreserving.symm e he))]
      with z h₁ h₂
    rw [h₁]
    change g (e z) = f.val z
    simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h₂
  have h : g ∈ triplePhysicalBoseSpace b := by
    change triplePhysicalToLabel b g ∈ tripleBoseLabelSpace b
    rw [hg]
    exact f.property
  exact ⟨⟨g, h⟩, Subtype.ext hg⟩

/-- The whole physical screened Bose cut is identified with one sorted copy
carrying six times the sorted restriction of the occupation rest measure. -/
def tripleSortedPhysicalBoseEquiv (b : Bool) : TripleSortedBoseLp b ≃ₗᵢ[ℂ] triplePhysicalBoseSpace b :=
  (tripleBoseLabelEquiv b).trans (triplePhysicalBoseLabelEquiv b).symm

end QG.Scalar.Scattering.AnnularFrame
