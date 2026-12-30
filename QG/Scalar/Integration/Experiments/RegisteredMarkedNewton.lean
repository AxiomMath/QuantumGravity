import QG.Scalar.Integration.Experiments.RegisteredPrincipalSquare
import QG.Scalar.Integration.Experiments.RegisteredMarkedSquare
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement

/-! The strict square of the sourced slab for the five chronological
maps. The threshold and opening floor precede every row, calibration,
placement and choice of operating data. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.RegisteredSlab

open ScalarModel ScalarModel.BH Boson Witness QG.Approximation Fields Scattering
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PhysicalTuples)

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

local notation "J₀" => Barriers.threshold c (D.e.bound * D.e.small)
local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

private theorem newtonSquare_of_late {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) {J : ℝ}
    (d : Canonical.BH.HighClock (finalCut F p o) (registeredFactors F p o) J)
    (E : FieldPrincipalEnclosure d) (threshold : J₀/2 ≤ J)
    (reserve : ∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
      (fun _ k _ => J₀/2 ≤ ∑ i, frequency c (k i) ^ 2))
    (late : ∀ w, SquareCap X₀ (Real.sqrt (J₀/2)) w → finalLateMap F w = w) :
    NewtonLowSquare (D.factors F p o) completedSectors J₀ := by
  have hJ := (Barriers.threshold_pos c (D.e.bound * D.e.small)).le
  have hs : Real.sqrt (J₀/2) ^ 2 = J₀/2 := Real.sq_sqrt (div_nonneg hJ (by norm_num))
  intro v
  let w := (responseSquareObservable.spectral completedSectors).P (Iio ((J₀/2)/c.length^2)) v
  have low : SquareCap X₀ (Real.sqrt (J₀/2)) w :=
    SquareCap.spectral (x := X₀) completedSectors rfl hJ v
  have hV : (registeredFactors F p o).placement w = w :=
    SquareCap.placement (R := Real.sqrt (J₀/2)) (v := w) E (hs.trans_le threshold)
      (by rw [hs]; exact reserve) low
  exact (congrArg (registeredFactors F p o).placement (late w low)).trans hV

set_option backward.isDefEq.respectTransparency false in
/-- The auxiliary copies need square support at J₀/2. The principal
guard needs only its own threshold J ≥ J₀/2. -/
theorem eventually_newtonSquare :
    ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
      (L : Marked.Opening O) (H : L.Bounds) (P : PrincipalFactors c)
      {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan (L.family H P).finalLaws axes m)
      (o : OperatingData completedHilbert) {J : ℝ}
      (d : Canonical.BH.HighClock (finalCut (L.family H P) p o)
        (registeredFactors (L.family H P) p o) J) (E : FieldPrincipalEnclosure d),
      N ≤ d.s.floor → (ofClock (L.family H P) p o d).OnCarrier P.placement →
      O.Q = (ofClock (L.family H P) p o d).Q P.placement.map →
      PhysicalTuples X₀ C₀ N L.generators.generators → J₀/2 ≤ J →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
        (fun _ k _ => J₀/2 ≤ ∑ i, frequency c (k i) ^ 2)) →
      NewtonLowSquare (D.factors (L.family H P) p o) completedSectors J₀ := by
  refine (Marked.eventually_late_square c (Real.sqrt (J₀/2)) (Real.sqrt_nonneg _)).mono ?_
  intro N hN τ C₀ S T O L H P axes m p o J d E floor carrier head tuples threshold reserve
  exact D.newtonSquare_of_late (L.family H P) p o d E threshold reserve fun _ low =>
    (hN L H P (Z := ofClock (L.family H P) p o d) floor carrier head tuples low).2.2.2.2.1

end QG.Scalar.Integration.RegisteredSlab
