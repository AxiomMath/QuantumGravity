import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalVisitContinuationBudget
import QG.Scalar.Integration.Emission.RegisteredStationaryCoefficients

/-! The stationary signed continuation before packed polygon synthesis. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live polygonMeasure)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis (jointContinuation synthesis)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalVisitContinuationBudget (continued_sum_sq_le transform_norm)
open private ContinuedSquare continuedMap transformMap coefficientMap coefficientMap_ae
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private slotEquiv from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} (A : Family B) (key : Live B)
  (G : Feed p (A.table.atKey key))

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot
local notation "P" => A.table.atKey key

private abbrev stationarySquare (z : Slot) : ContinuedSquare G z := fun v e =>
  QG.Scalar.Microscopic.PhysicalSignedAdmissionMeasurable.fieldContinued_memLp A.charts A.copy
    (late A.charts A.floor key) (A.atKey key) G v e z

/-- The continued incident in one slot and sign, after the joint recoil Fourier transform. -/
def stationarySignal (z : Slot) (e : PartnerFrame.Signs) :
    x.H.E →L[ℂ] Lp x.H.E 2 ((P).frame.μ.prod (volume : Measure Four)) :=
  (transformMap G).comp (continuedMap G z (stationarySquare A key G z) e)

/-- The representative is exactly the transformed canonical continuation. -/
theorem stationarySignal_ae (z : Slot) (e : PartnerFrame.Signs) (v : x.H.E) :
    ⇑(stationarySignal A key G z e v) =
      (jointContinuation G v z (fun a =>
        QG.Scalar.Microscopic.PhysicalSignedAdmissionMeasurable.fieldContinued_memLp A.charts A.copy
          (late A.charts A.floor key) (A.atKey key) G v a z)).transform e :=
  rfl

/-- The transformed signs and any finite collection of slots spend one input norm. -/
theorem stationarySignal_bound (v : x.H.E) (S : Finset Slot) :
    (∑ z ∈ S, ∑ e, ‖stationarySignal A key G z e v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  let residentRows : Finset (ℕ × ℕ) := S.image fun z => match z with
    | .resident _ m k => (m, k)
    | .departed _ _ => (0, 0)
  let departedRows : Finset (Option ℕ) := S.image fun z => match z with
    | .resident _ _ _ => none
    | .departed _ a => a
  let R := (Finset.univ : Finset (Fin 2)).product residentRows
  let D := (Finset.univ : Finset (Fin 3)).product departedRows
  have hSubset : S ⊆ (R.disjSum D).map slotEquiv.toEmbedding := by
    intro z hz
    cases z with
    | resident i m k =>
        exact Finset.mem_map.mpr ⟨.inl (i, m, k), Finset.inl_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩), rfl⟩
    | departed i a =>
        exact Finset.mem_map.mpr ⟨.inr (i, a), Finset.inr_mem_disjSum.mpr
          (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hz⟩), rfl⟩
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : PartnerFrame.Signs, (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro e _
      let U (z : Slot) := ‖stationarySignal A key G z e v‖ ^ 2
      change (∑ z ∈ S, U z) ≤ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hSubset (fun z _ _ => sq_nonneg _)).trans ?_
      rw [Finset.sum_map, Finset.sum_disjSum]
      change (∑ i ∈ (Finset.univ : Finset (Fin 2)) ×ˢ residentRows, U (.resident i.1 i.2.1 i.2.2)) +
        (∑ i ∈ (Finset.univ : Finset (Fin 3)) ×ˢ departedRows, U (.departed i.1 i.2)) ≤ _
      rw [Finset.sum_product, Finset.sum_product]
      simp only [U, stationarySignal, ContinuousLinearMap.comp_apply, transform_norm]
      exact continued_sum_sq_le A key G v e (fun _ => residentRows) (fun _ => departedRows)
        (fun z => stationarySquare A key G z v e)
    _ = _ := by simp [PartnerFrame.Signs]

/-- Packed synthesis of the stationary signals is the literal registered coefficient. -/
theorem stationarySignal_synthesis (z : Slot) (v : x.H.E) :
    ⇑(registeredStationaryCoefficient A key G z v) =ᵐ[polygonMeasure (P).frame.μ]
      synthesis P z (fun e => stationarySignal A key G z e v) := by
  let hk := QG.Scalar.Microscopic.PhysicalOpeningContinuation.packed_key_memLp A.charts A.copy
    (late A.charts A.floor key) (A.atKey key)
  change ⇑(coefficientMap G z (stationarySquare A key G z) hk v) =ᵐ[_] _
  simpa only [stationarySignal_ae] using coefficientMap_ae G z (stationarySquare A key G z) hk v

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
