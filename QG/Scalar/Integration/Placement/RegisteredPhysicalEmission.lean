import QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionFactor
import QG.Scalar.Integration.Registered

/-! The original physical emission factor on the common final registration. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation
open QG.Scalar.Microscopic.EmissionBanks (Key)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs physicalEmbed physicalLevels
  factorUnitary embedSource embedding)
open QG.Scalar.Microscopic.RadialInsertion
open private piece from QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionParity

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}

section Sources

variable (S : PhysicalSources (elementaryInputs c).witness)
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

/-- The final registration preserves the Fock space and its physical actions,
so each recoil source keeps its original closed subspace. -/
def registeredPhysicalSources : PhysicalSources (finalCut F p o) where
  source i :=
    let Q := S.source i
    { space := Q.space
      positiveNumber := Q.positiveNumber
      recoil := Q.recoil
      momentum := Q.momentum
      sign := Q.sign
      mate := Q.mate
      rotation := Q.rotation }
  closed := S.closed

theorem registeredPhysicalSources_space (i : Key) :
    ((registeredPhysicalSources S F p o).source i).space = (S.source i).space :=
  rfl

private theorem registeredPhysicalSources_embed (out : Bool) (d j : ℕ) :
    physicalEmbed (registeredPhysicalSources S F p o) out d j = physicalEmbed S out d j := by
  apply LinearIsometry.ext
  intro u
  unfold physicalEmbed embedSource piece embedding insertRealFrameSum insertFrameSum
  rfl

private theorem levels_congr {H : Hilbert} {C : ℕ → Hilbert}
    {e₁ e₂ : ℕ → ∀ j : ℕ, (C j).E →ₗᵢ[ℂ] H.E}
    (h : e₁ = e₂)
    (o₁ : OrthogonalFamily ℂ (fun k : ℕ × ℕ => (C k.2).E) (fun k => e₁ k.1 k.2))
    (o₂ : OrthogonalFamily ℂ (fun k : ℕ × ℕ => (C k.2).E) (fun k => e₂ k.1 k.2)) :
    QG.Scalar.Binding.BindingCopyShift.levels e₁ o₁ = QG.Scalar.Binding.BindingCopyShift.levels e₂ o₂ := by
  subst e₂
  rfl

/-- Both radial banks keep their original levels and successor maps. -/
theorem registeredPhysicalSources_levels (out : Bool) :
    physicalLevels (registeredPhysicalSources S F p o) out = physicalLevels S out := by
  unfold physicalLevels
  exact levels_congr (funext fun d => funext fun j =>
    registeredPhysicalSources_embed S F p o out d j) _ _

end Sources

open private full_source_sum from QG.Scalar.BlackHoles.Microscopic.Emission.RadialEmissionFactor

private theorem emissionUnitary_congr {H : Hilbert} (Z V : Op H)
    (hZ : IsStarProjection Z) (hV : ∀ v, ‖V v‖ = ‖Z v‖)
    (source : QG.Scalar.Binding.ShiftLevels H (ℕ × Bool)) {target₁ target₂ : QG.Scalar.Binding.ShiftLevels H ℕ}
    (h : target₁ = target₂)
    (hs : ∀ v, HasSum (fun i => source.level 0 i v) (Z v))
    (ht₁ : ∀ v, HasSum (fun i => target₁.level 0 i v) ((V * V.adjoint) v))
    (ht₂ : ∀ v, HasSum (fun i => target₂.level 0 i v) ((V * V.adjoint) v)) :
    QG.Scalar.Binding.BindingCompletion.unitary (QG.Scalar.Microscopic.EmissionCompletion.data Z V hZ hV source target₁ hs ht₁) =
      QG.Scalar.Binding.BindingCompletion.unitary (QG.Scalar.Microscopic.EmissionCompletion.data Z V hZ hV source target₂ hs ht₂) := by
  subst target₂
  rfl

section Emission

variable {S : PhysicalSources (elementaryInputs c).witness}
    (E : FactorInputs S)
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)

/-- Reuse the original source chain, enclosure and head on the final cut. -/
def registeredPhysicalEmission : FactorInputs (registeredPhysicalSources S F p o) where
  source := E.source
  sourceActions :=
    { vacuum := E.sourceActions.vacuum
      momentum := E.sourceActions.momentum
      sign := E.sourceActions.sign
      mate := E.sourceActions.mate
      rotation := E.sourceActions.rotation }
  defectLevel := by
    rw [registeredPhysicalSources_levels S F p o false]
    exact E.defectLevel
  enclosure := E.enclosure
  enclosureProjection := E.enclosureProjection
  head := E.head
  headNorm := E.headNorm
  sourceSum := E.sourceSum
  targetSum := by
    rw [registeredPhysicalSources_levels S F p o true]
    exact E.targetSum
  headActions :=
    { momentum := E.headActions.momentum
      sign := E.headActions.sign
      mate := E.headActions.mate
      rotation := E.headActions.rotation }

theorem registeredPhysicalEmission_fields :
    let E' := registeredPhysicalEmission E F p o
    E'.source = E.source ∧ E'.enclosure = E.enclosure ∧ E'.head = E.head :=
  ⟨rfl, rfl, rfl⟩

theorem registeredPhysicalEmission_unitary :
    factorUnitary (registeredPhysicalEmission E F p o) = factorUnitary E := by
  exact emissionUnitary_congr E.enclosure E.head E.enclosureProjection E.headNorm E.source
    (registeredPhysicalSources_levels S F p o true) (full_source_sum E)
    (registeredPhysicalEmission E F p o).targetSum E.targetSum

end Emission

end QG.Scalar.Integration
