import QG.Scalar.Integration.Shapes.RegisteredShapeCarrier
import QG.Scalar.Integration.Shapes.RegisteredShapeInner

/-! Synthesize an ordered coefficient on its original chart. Both
particle counts contribute before passing to a fitted opening. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw QG.Boson
open Canonical.BH.IdleLaw (polygonMeasure)
open Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonRead (jacobianWeight)
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding (polygonCoefficient rowProduct shiftedSectors)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (selectedRealized selectedRealized_joint polygonCoefficient_aemeasurable)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (Admitted hTag ScalarClockBand)
open QG.Scalar.Microscopic.PhysicalPolygonPackedColumn (branch rowMass)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (branchSet packed_rowMass_hasSum)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree)
open private coefficient_norm_sq from QG.Scalar.Integration.Shapes.RegisteredShapeInner

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {c : Constants} (x : Realized c) {s : ScalarModel.BH.IdleLaw.Setting}
    {μ : Measure Mat3} {shape : Shape41 → Order} [IsProbabilityMeasure μ]
    (A : Chart s μ shape)

/-- The literal symmetrized sectors have a common Fock preimage of the
full coefficient norm, for any square-integrable screened section. -/
theorem exists_column (z : ScalarModel.BH.IdleLaw.Slot) (U : Lp x.H.E 2 (polygonMeasure μ))
    (source : ∀ᵐ q ∂polygonMeasure μ, U q ≠ 0 →
      A.armAt q.2.2.2 = arm z ∧ A.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (clear : ∀ᵐ q ∂polygonMeasure μ, ClockFree x s (U q))
    (band : ScalarClockBand A)
    (pole : ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))
    (sets : ∀ odd, MeasurableSet (branchSet A z odd))
    (jacobian : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd))) :
    ∃ v, Column x A z U v := by
  let X := selectedRealized x
  let V := sectionOf x μ
  have rows odd n σ : AEMeasurable
      (polygonCoefficient A c odd n (x := X) z (V U) σ) (rowProduct A odd n) :=
    polygonCoefficient_aemeasurable A x z (Lp.memLp U) odd (pole odd) (sets odd) n σ
  have ordered (odd : Bool) (n : ℕ) :=
    orderedCarrier x A U z source clear band pole sets odd n (jacobian odd)
  have mass := packed_rowMass_hasSum A X z (V U) (selectedRealized_joint x (Lp.memLp U))
    source sets rows V U rfl (Lp.memLp U) (coefficient_norm_sq x U).symm
  have valid (odd : Bool) (n : ℕ) : SymmetricSector (branch A X z V odd U n) :=
    QG.Scalar.Microscopic.PhysicalPolygonEmbedding.symmetricCarrier_valid (ordered odd n)
  have energy (odd : Bool) (n : ℕ) :
      (sectorInner (branch A X z V odd U n) (branch A X z V odd U n)).re =
        rowMass A X z V odd n U :=
    QG.Scalar.Microscopic.PhysicalPolygonEmbedding.polygonSector_mass A c odd n (ordered odd n) (jacobian odd)
      (rows odd n)
  have nonneg (odd : Bool) (n : ℕ) : 0 ≤ rowMass A X z V odd n U :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have evenSum : Summable fun n => rowMass A X z V false n U :=
    mass.summable.of_nonneg_of_le (nonneg false) (fun n => le_add_of_nonneg_right (nonneg true n))
  have oddSum : Summable fun n => rowMass A X z V true n U :=
    mass.summable.of_nonneg_of_le (nonneg true) (fun n => le_add_of_nonneg_left (nonneg false n))
  have apart (N : ℕ) : ∀ᵐ k : Shell N ∂volume, ∀ σ,
      shiftedSectors (branch A X z V false U) N k σ = 0 ∨
      shiftedSectors (branch A X z V true U) N k σ = 0 :=
    QG.Scalar.Microscopic.PhysicalPolygonBranchSupport.branch_separation A X z
      (fun _ : (coefficientHilbert x μ).E => V U) (r s.1) (Admitted A c)
      (fun odd n _ => ordered odd n) (fun odd n _ _ => hTag A c odd n) U N
  obtain ⟨v, wave, norm⟩ := QG.Scalar.Microscopic.PhysicalPolygonEmbedding.exists_allPolygonOccupations x
    (branch A X z V false U) (branch A X z V true U) (valid false) (valid true)
    (evenSum.congr fun n => (energy false n).symm)
    (oddSum.congr fun n => (energy true n).symm) apart
  refine ⟨v, wave, ordered, source, sets, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  calc
    ‖v‖ ^ 2 = (∑' n, rowMass A X z V false n U) + ∑' n, rowMass A X z V true n U := by
      rw [norm]
      exact congrArg₂ (· + ·) (tsum_congr (energy false)) (tsum_congr (energy true))
    _ = ‖U‖ ^ 2 := by rw [← evenSum.tsum_add oddSum, mass.tsum_eq]

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
