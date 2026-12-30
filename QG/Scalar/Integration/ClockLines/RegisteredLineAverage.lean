import QG.Scalar.Integration.Splitting.RegisteredSplittingHaar
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint
import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Scalar.Integration.Placement.RegisteredClockBlocks

/-! The fitted energy, the counterterm and the fraction have even
momentum-reversal parity. The order of integration is the physical
rotation law followed by the two commuting involutions. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson Witness Fields RegisteredSplitting
open Scattering (RadialMotion)
open private average_spatial from QG.Scalar.Integration.Splitting.RegisteredSplittingHaar
open private wickVertexDyadic_restFrame from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private wickVertexDyadic_signConjugate wickVertexDyadic_mateConjugate
  wickVertexDyadic_signConjugate_norm wickVertexDyadic_mateConjugate_norm from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSymmetry
open private wickVertexDyadic_rotationAverage_selfAdjoint wickVertexDyadic_half_selfAdjoint
  wickVertexDyadic_signConjugate_selfAdjoint wickVertexDyadic_mateConjugate_selfAdjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedAdjoint

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} (S : Sectors H) (T : Op H)

/-- Volumes I and IV · Apply the estimate to the entire translated operator including its
two probe legs, before the outer radial windows. -/
def lineAverage : Op H :=
  let A := wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  (2⁻¹ : ℂ) • (B + wickVertexDyadic_mateConjugate S B)

theorem lineAverage_selfAdjoint (hT : IsSelfAdjoint T) : IsSelfAdjoint (lineAverage S T) := by
  let A := wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) T
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  have hA : IsSelfAdjoint A := wickVertexDyadic_rotationAverage_selfAdjoint _ _ _ T hT
  have hB : IsSelfAdjoint B := wickVertexDyadic_half_selfAdjoint _
    (hA.add (wickVertexDyadic_signConjugate_selfAdjoint S A hA))
  exact wickVertexDyadic_half_selfAdjoint _ (hB.add (wickVertexDyadic_mateConjugate_selfAdjoint S B hB))

theorem lineAverage_norm : ‖lineAverage S T‖ ≤ ‖T‖ := by
  have half (U V : Op H) (h : ‖V‖ ≤ ‖U‖) : ‖(2⁻¹ : ℂ) • (U + V)‖ ≤ ‖U‖ := by
    rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num]
    linarith only [norm_add_le U V, h]
  exact (half _ _ (wickVertexDyadic_mateConjugate_norm S _)).trans
    ((half _ _ (wickVertexDyadic_signConjugate_norm S _)).trans
      (wickVertexDyadic_rotationAverage_norm _ _ _ T))

theorem lineAverage_subpower (D : ℕ → Op H)
    (h : subpower atTop ScalarModel.BH.r (fun j => ‖D j‖) 0) :
    subpower atTop ScalarModel.BH.r (fun j => ‖lineAverage S (D j)‖) 0 := by
  intro ε hε
  filter_upwards [h ε hε] with j hj
  rw [abs_of_nonneg (norm_nonneg _)] at hj ⊢
  exact (lineAverage_norm S _).trans hj

/-- All four radial motions hold on the elementary carrier as soon
as translation holds on the original operator. -/
theorem lineAverage_motion (c : Constants) (U : Op completedHilbert)
    (hU : ∀ y, Function.Commute U ((RadialMotion.spatial y).act (elementaryInputs c).witness))
    (m : RadialMotion) :
    Function.Commute (lineAverage completedSectors U) (m.act (elementaryInputs c).witness) := by
  let S := completedSectors
  let A := wickVertexDyadic_rotationAverage (wickVertexDyadic_physicalRotation S)
    (wickVertexDyadic_physicalRotation_continuous S) (wickVertexDyadic_physicalRotation_inv_continuous S) U
  let B := (2⁻¹ : ℂ) • (A + wickVertexDyadic_signConjugate S A)
  let M := lineAverage S U
  have eval (u : completedHilbert.E) : M u = (2⁻¹ : ℂ) • (B u + S.mate (B (S.mate u))) := rfl
  have preserve (P : Op completedHilbert) (hA : ∀ v, A (P v) = P (A v))
      (hs : ∀ v, S.sign (P v) = P (S.sign v))
      (hm : ∀ v, S.mate (P v) = P (S.mate v)) (v : completedHilbert.E) : M (P v) = P (M v) := by
    have hB (u : completedHilbert.E) : B (P u) = P (B u) := by
      change (2⁻¹ : ℂ) • (A (P u) + S.sign (A (S.sign (P u)))) =
        P ((2⁻¹ : ℂ) • (A u + S.sign (A (S.sign u))))
      rw [map_smul, map_add, hA, hs, hA, hs]
    rw [eval, eval, map_smul, map_add, hB, hm, hB, hm]
  intro v
  cases m with
  | sign =>
    have hB (u : completedHilbert.E) : S.sign (B u) = B (S.sign u) := by
      change S.sign ((2⁻¹ : ℂ) • (A u + S.sign (A (S.sign u)))) =
        (2⁻¹ : ℂ) • (A (S.sign u) + S.sign (A (S.sign (S.sign u))))
      rw [map_smul, map_add, S.sign_sq, S.sign_sq, add_comm]
    change M (S.sign v) = S.sign (M v)
    rw [eval, eval, map_smul, map_add, hB]
    rw [← S.sign_commutes (B (S.mate v)), hB, ← S.sign_commutes v]
  | mate =>
    change M (S.mate v) = S.mate (M v)
    rw [eval, eval, S.mate_smul, S.mate_add, S.mate_sq, S.mate_sq, map_inv₀, map_ofNat, add_comm]
  | spatial y =>
    exact preserve (unitaryOp (spatialTranslation S c.hbar y))
      (average_spatial S c.quantum.ne' U hU y) (sign_spatial S c.hbar y)
      (mate_spatial S c.quantum.ne' y) v
  | rotate R hR =>
    obtain ⟨g, rfl⟩ := rest_frame R hR
    have hg := wickVertexDyadic_restFrame_fixes_time g 1
    exact preserve (unitaryOp (S.boost (wickVertexDyadic_restFrame g)))
      (fun u => (wickVertexDyadic_physicalHaar_commutes S U g u).symm)
      (fun u => (rotation_sign S c.hbar _ hg u).symm)
      (fun u => (rotation_mate S c.hbar _ hg u).symm) v

end QG.Scalar.Integration.RegisteredClockBlocks
