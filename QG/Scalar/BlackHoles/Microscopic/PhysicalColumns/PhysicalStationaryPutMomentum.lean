import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryInsertionMomentum

/-! Reduction of the original positive put test to stationary coefficient
covariance and the matching comparison for the complementary put. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical.BH.IdleLaw (Feed Live places)
open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient
  registeredStationaryPlaces_iff)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalStationaryInsertionMomentum

open PhysicalStationaryOpening (Family)
open PhysicalStationaryPackedInsertion (SameArmGram)
open PhysicalStationaryPackedRead (readData)
open PhysicalPolygonResidualSupport (Windows)
open private momentumCut from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} (A : Family B)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

/-- The original stationary placement equations identify both strong
slot sums from their registered coefficients. The remaining input action
is the row-dependent momentum identity on every original incident slot. -/
theorem places_momentum (key : Live B) (G : Feed p (A.table.atKey key))
    (K : PhysicalPolygonReadData (A.table.atKey key)) {U : Set Space3} (hU : MeasurableSet U)
    {v v' y y' : x.H.E} (hy : places G K.read v y) (hy' : places G K.read v' y')
    (hCoefficients : ∀ z : Slot, CoefficientMomentum U
      (registeredStationaryCoefficient A key G z v)
      (registeredStationaryCoefficient A key G z v')) :
    momentumCut U y = y' := by
  obtain ⟨hFocus, hRead⟩ := (registeredStationaryPlaces_iff A key G K.read v y).mp hy
  obtain ⟨hFocus', hRead'⟩ := (registeredStationaryPlaces_iff A key G K.read v' y').mp hy'
  let D := K.insertion
  have hs := D.parts_sum y
  have hs' := D.parts_sum y'
  change D.focus y = y at hFocus
  change D.focus y' = y' at hFocus'
  rw [hFocus] at hs
  rw [hFocus'] at hs'
  apply ((hs.mapL (momentumCut U)).congr_fun ?_).unique hs'
  intro z
  symm
  change momentumCut U (D.part z y) = D.part z y'
  rw [D.part_apply, D.part_apply]
  apply slotInsertion_momentum K hU
  change CoefficientMomentum U (K.read.view z y) (K.read.view z y')
  rw [hRead, hRead']
  exact hCoefficients z

/-- With the literal stationary insertion, a matching put decomposition
on elementary tensors and the unused-store action give the original
positive late and released put tests. Both cuts stay on the same clock. -/
theorem positivePut_of_stationaryCoefficients {j : ℕ} (hj : B.clock.s.floor ≤ j)
    {U : Set Space3} (hU : MeasurableSet U) (L : Op x.H)
    (G : ∀ key : Live B, Feed p (A.table.atKey key))
    (windows : ∀ key : Live B, Windows key.val (G key).bodies.C)
    (gram : ∀ key : Live B, SameArmGram A key (G key))
    (incident : Live B → x.H.E → B.clock.line.H.E → x.H.E)
    (complement : x.H.E → B.clock.line.H.E → x.H.E)
    (hPut : ∀ u t, ∃ out : Live B → x.H.E,
      HasSum out (B.clock.put j ((B.clock.join j).pair u t) - complement u t) ∧
        ∀ key, places (G key) (readData A key (G key) (windows key) (gram key)).read
          (incident key u t) (out key))
    (hCoefficients : ∀ key u t z, CoefficientMomentum U
      (registeredStationaryCoefficient A key (G key) z (incident key u t))
      (registeredStationaryCoefficient A key (G key) z (incident key (L u) t)))
    (hComplement : ∀ u t, momentumCut U (complement u t) = complement (L u) t)
    (hStore : Commute L (B.clockEntry.reversal j hj).negative) :
    OpeningPhysicalReduction.PositivePut B hj (momentumCut U) := by
  apply OpeningPhysicalReduction.positivePut_of_join (momentumCut U) L _ hStore
  intro u t
  obtain ⟨out, hs, hp⟩ := hPut u t
  obtain ⟨out', hs', hp'⟩ := hPut (L u) t
  have hsum := (hs.mapL (momentumCut U)).congr_fun (fun key =>
    (places_momentum A key (G key) (readData A key (G key) (windows key) (gram key))
      hU (hp key) (hp' key) (hCoefficients key u t)).symm)
  have hEq := hsum.unique hs'
  rw [map_sub, hComplement] at hEq
  exact sub_left_injective hEq

end QG.Scalar.Microscopic.PhysicalStationaryInsertionMomentum
