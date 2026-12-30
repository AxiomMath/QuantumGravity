import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLiteralAdmission
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighRestTransfer
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedDetectorUpperCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLargeBodyThreshold

/-! All original stationary slot columns in the zeroth emission copy. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Live)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalStationaryAdmission

open PhysicalStationaryOpening (Family)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalPolygonRead (OrderedCoordinates)
open PhysicalOrderedSlotRealization (literalColumn literalColumn_invalid_resident)
open PhysicalOrderedDetector (literalColumn_resident_zero_above_entry)
open PhysicalPackedCoefficientSynthesis (jointContinuation)
open QG.Scalar.Integration (registeredStationaryPolygon_key_memLp registeredStationaryJacobian_measurable)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private zero_mass_le from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedLowResidual

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

/-- Every literal slot of the selected opening lies in the original
zeroth admitted span on dyads where the precut and high bands fit. -/
theorem literalColumn_mem_span {IZ : Iso x.H x.H}
    (D : EmissionSpace.Copies p (O).initial G.bodies.τ G.bodies.C
      (O).d (O).polygonShapes IZ)
    (v : x.H.E) (z : Slot) (hw : Windows key.val G.bodies.C)
    (hDyad : 8 ≤ key.val.1)
    (hSeparation : ∀ m ≤ (O).initial, threshold key.val < mass key.val m →
      LargeBodyReads.Separation key.val (mass key.val m) G.bodies.C) :
    literalColumn A key G v hw z ∈ Submodule.span ℂ (D.generators 0) := by
  have C : OrderedCoordinates (c := c) (x := x) (O).polygonChart :=
    ⟨registeredStationaryJacobian_measurable A key, PhysicalPolygonReconstruction.determines (O).polygonChart⟩
  by_cases hLow : mass key.val z.amount ≤ threshold key.val
  · exact PhysicalLiteralAdmission.literalColumn_mem_span_of_low A key G D C v z hw hDyad hLow
  cases z with
  | departed i d =>
    exact (hLow (zero_mass_le key.val)).elim
  | resident i m k =>
    by_cases hv : 0 < m ∧ k < dimension (O).d m
    swap
    · rw [literalColumn_invalid_resident A key G v hw i m k hv]
      exact Submodule.zero_mem _
    by_cases hTop : m ≤ (O).initial
    swap
    · rw [literalColumn_resident_zero_above_entry A key G v hw i m k (lt_of_not_ge hTop)]
      exact Submodule.zero_mem _
    have hHigh : threshold key.val < mass key.val m := lt_of_not_ge hLow
    let z := Slot.resident i m k
    let U := jointContinuation G v z (fun e =>
      PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
        A.charts A.copy (late A.charts A.floor key) (A.atKey key) G v e z)
    have hk := registeredStationaryPolygon_key_memLp A key
    apply PhysicalLiteralAdmission.literalColumn_mem_span A key G D C v z hw U hk
    intro e j
    exact PhysicalHighRestTransfer.recoilKey_highResidual_of_precut G i ⟨k,hv.2⟩
      hv.1 hTop hHigh (hSeparation m hTop hHigh)
      (fun u => (PhysicalOpeningContinuation.join_continuous x B.H key.val u).stronglyMeasurable)
      (PhysicalRecoilPrecutSupport.precut_radius_le key.val.1 hDyad) U e j (hk j)

/-- One threshold supplies the high-level tests uniformly at the chosen
body width and allowance, independently of the original incident vector. -/
theorem exists_threshold_admission {τ C : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (hC : 22 ≤ C) :
    ∃ M > (0 : ℝ), ∀ {key : Live B} (G : Feed p (A.table.atKey key)),
      G.bodies.C = C → M ≤ threshold key.val → 8 ≤ key.val.1 →
      ∀ {IZ : Iso x.H x.H}
        (D : EmissionSpace.Copies p (A.table.atKey key).initial G.bodies.τ G.bodies.C
          (A.table.atKey key).d (A.table.atKey key).polygonShapes IZ)
        (v : x.H.E) (z : Slot) (hw : Windows key.val G.bodies.C),
      literalColumn A key G v hw z ∈ Submodule.span ℂ (D.generators 0) := by
  obtain ⟨M, hM, hGeom⟩ := PhysicalLargeBodyThreshold.geometry p hτ hτ' hC
  refine ⟨M, hM, ?_⟩
  intro key G hmatch hT hDyad IZ D v z hw
  apply literalColumn_mem_span A key G D v z hw hDyad
  intro m _ hHigh
  rw [hmatch]
  exact (hGeom hT).separation ⟨m, hHigh⟩

end QG.Scalar.Microscopic.PhysicalStationaryAdmission
