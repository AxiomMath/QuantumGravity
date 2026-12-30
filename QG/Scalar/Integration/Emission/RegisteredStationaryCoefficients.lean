import QG.Scalar.Integration.Emission.RegisteredStationaryPolygon
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

/-! The physical coefficient map on the installed stationary table and its
comparison with the read of a focused placement. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open QG.Canonical.BH.IdleLaw
open QG.Canonical.PolygonView (rows)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalPolygonRead (Coefficients)
open QG.Scalar.Microscopic.PhysicalPolygonResidualCoefficients (CoefficientIdentity coefficientIdentity_of_places)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree Windows)
open QG.Scalar.Microscopic.PhysicalOrderedCoefficientMap (coefficientIdentity_unique orderedCoefficientMap
  orderedCoefficientMap_identity orderedCoefficientMap_clockFree)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} (A : Family B)
  {radius : Radius} {cal : Body.Calibration radius}

local notation "Slot" => ScalarModel.BH.IdleLaw.Slot

/-- The bounded coefficient operator uses the stationary table's original
probability Haar measure, recoil variables and packed radial keys. -/
def registeredStationaryCoefficient (key : Live B) (G : Feed cal (A.table.atKey key))
    (z : Slot) : x.H.E →L[ℂ] Coefficients (A.table.atKey key) :=
  orderedCoefficientMap A.charts A.copy (late A.charts A.floor key) (A.atKey key) G z

theorem registeredStationaryCoefficient_identity (key : Live B) (G : Feed cal (A.table.atKey key))
    (z : Slot) (v : x.H.E) : CoefficientIdentity G v z (registeredStationaryCoefficient A key G z v) :=
  orderedCoefficientMap_identity A.charts A.copy (late A.charts A.floor key) (A.atKey key) G z v

theorem registeredStationaryCoefficient_clockFree (key : Live B) (G : Feed cal (A.table.atKey key))
    (z : Slot) (v : x.H.E) (hCut : Windows key.val G.bodies.C) :
    ∀ᵐ q ∂polygonMeasure (A.table.atKey key).frame.μ,
      ClockFree x key.val (registeredStationaryCoefficient A key G z v q) :=
  orderedCoefficientMap_clockFree A.charts A.copy (late A.charts A.floor key) (A.atKey key) G z v hCut

/-- The actual chart of the stationary table has a measurable half-density
on the restricted original Haar and Cartesian row measure. -/
theorem registeredStationaryJacobian_measurable (key : Live B) (odd : Bool) :
    let P := A.table.atKey key
    AEMeasurable (QG.Scalar.Microscopic.PhysicalPolygonRead.jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)) := by
  let l := late A.charts A.floor key
  let _ : Countable (QG.Scalar.Microscopic.PhysicalShapeDemand.LiveKey B l.val.val.1) :=
    (A.charts.dyad _ l.property).countable
  dsimp only
  unfold Family.table QG.Scalar.Microscopic.PhysicalStationaryOpening.opening QG.Scalar.Microscopic.PhysicalShapeDyads.Family.chart
    QG.Scalar.Microscopic.PhysicalShapeDyads.Dyad.chart QG.Scalar.Microscopic.PhysicalQuantitativeShapes.chart
  exact QG.Scalar.Microscopic.PhysicalPolygonCarrier.jacobianWeight_aemeasurable _ _
    ((A.charts.dyad _ l.property).window ⟨key, rfl⟩) QG.Scalar.Microscopic.PhysicalOpeningFrames.frameHaar_uniform odd

/-- The installed scalar band and half-density discharge the geometric
premises of the ordered screen. The feed retains its original recoil cut. -/
theorem registeredStationaryCoefficient_admitted (key : Live B) (G : Feed cal (A.table.atKey key))
    (z : Slot) (v : x.H.E) (hCut : Windows key.val G.bodies.C) (odd : Bool) (n : ℕ) :
    let P := A.table.atKey key
    ∀ᵐ k ∂volume, ∀ σ,
      QG.Scalar.Microscopic.PhysicalPolygonEmbedding.orderedRaw P.polygonChart c odd n
        (QG.Scalar.Microscopic.PhysicalPolygonEmbedding.polygonCoefficient P.polygonChart c odd n
          (x := QG.Scalar.Microscopic.PhysicalPolygonJointWave.selectedRealized x)
          z (⇑(registeredStationaryCoefficient A key G z v)) σ) k ≠ 0 →
      QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen.Admitted P.polygonChart c odd n k σ :=
  QG.Scalar.Microscopic.PhysicalOrderedCoefficientMap.orderedCoefficientMap_orderedRaw_admitted
    A.charts A.copy (late A.charts A.floor key) (A.atKey key) G z v hCut
    (A.scalarClockBand key) odd n (registeredStationaryJacobian_measurable A key odd)

/-- The exact coefficient equality on every slot and the original focus
condition characterize the placement on this opening. -/
theorem registeredStationaryPlaces_iff (key : Live B) (G : Feed cal (A.table.atKey key))
    (K : PolygonRead (A.table.atKey key)) (v out : x.H.E) :
    places G K v out ↔
      K.focus out = out ∧ ∀ z : Slot, K.view z out = registeredStationaryCoefficient A key G z v := by
  constructor
  · intro h
    exact ⟨h.1, fun z => coefficientIdentity_unique G (coefficientIdentity_of_places G K h z)
      (registeredStationaryCoefficient_identity A key G z v)⟩
  · rintro ⟨hFocus, hRead⟩
    refine ⟨hFocus, fun z => ?_⟩
    have h : CoefficientIdentity G v z (K.view z out) := by
      rw [hRead]
      exact registeredStationaryCoefficient_identity A key G z v
    exact h

/-- A focused placement is determined by the literal bounded coefficients.
Their total squared norm is the squared norm of the placed vector. -/
theorem registeredStationaryPlaces_unique_norm (key : Live B) (G : Feed cal (A.table.atKey key))
    (K : PolygonRead (A.table.atKey key)) {v out : x.H.E} (h : places G K v out) :
    (∀ out', places G K v out' → out' = out) ∧
      HasSum (fun z => ‖registeredStationaryCoefficient A key G z v‖ ^ 2) (‖out‖ ^ 2) := by
  obtain ⟨hFocus, hRead⟩ := (registeredStationaryPlaces_iff A key G K v out).mp h
  constructor
  · intro out' h'
    obtain ⟨hFocus', hRead'⟩ := (registeredStationaryPlaces_iff A key G K v out').mp h'
    have hZero : HasSum (fun _ : Slot => (0 : ℝ)) (‖out' - out‖ ^ 2) := by
      simpa only [map_sub, hFocus', hFocus, hRead', hRead, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        using K.total (out' - out)
    have hNorm : ‖out' - out‖ ^ 2 = 0 := hZero.unique hasSum_zero
    simp only [pow_two, mul_eq_zero, or_self] at hNorm
    exact sub_eq_zero.mp (norm_eq_zero.mp hNorm)
  · simpa only [hFocus, hRead] using K.total out

/-- The original packed insertion realizes the continued incident precisely
when the literal coefficient belongs to each installed slot range and the
sum of its squared norms is finite. -/
theorem registeredStationaryPlaces_exists_iff (key : Live B) (G : Feed cal (A.table.atKey key))
    (K : PhysicalPolygonReadData (A.table.atKey key)) (v : x.H.E) :
    (∃ out, places G K.read v out) ↔
      (∀ z : Slot, registeredStationaryCoefficient A key G z v ∈ Set.range (K.insertion.read z)) ∧
      Summable (fun z => ‖registeredStationaryCoefficient A key G z v‖ ^ 2) := by
  constructor
  · rintro ⟨out, hOut⟩
    have hRead := ((registeredStationaryPlaces_iff A key G K.read v out).mp hOut).2
    refine ⟨fun z => ⟨(K.insertion.put.toContinuousLinearMap.adjoint out) z, hRead z⟩, ?_⟩
    exact (registeredStationaryPlaces_unique_norm A key G K.read hOut).2.summable
  · rintro ⟨hRange, hSum⟩
    choose u hu using hRange
    have hLp : Memℓp u 2 := by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, ← hu, LinearIsometry.norm_map] using hSum
    let slots : K.Slots := ⟨u, hLp⟩
    refine ⟨K.insertion.put slots, (registeredStationaryPlaces_iff A key G K.read _ _).mpr
      ⟨K.focus_put slots, fun z => ?_⟩⟩
    change K.insertion.read z ((K.insertion.put.toContinuousLinearMap.adjoint
      (K.insertion.put slots)) z) = _
    rw [show K.insertion.put.toContinuousLinearMap.adjoint (K.insertion.put slots) = slots from
      DFunLike.congr_fun K.insertion.put.adjoint_comp_self slots]
    exact hu z

end QG.Scalar.Integration
