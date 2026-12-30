import QG.Scalar.Integration.Experiments.RegisteredDatedFloor
import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement

/-! The same strict square supports the Newton placement identity and
the six dated fixes on a positive energy interval. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredSlab

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields Scattering
open RegisteredClockBlocks (ofClock)
open RegisteredEmission (PolygonCopies)
open private square_interval from QG.Scalar.Integration.Experiments.RegisteredDatedFloor

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

set_option backward.isDefEq.respectTransparency false in
/-- Both cutoffs use the original placed blocks. Only their full two-sided
projection and the carrier support enter the comparison. -/
theorem eventually_blockSquare {b : ℝ} (hb : 0 < b) :
    let J := Barriers.threshold c (D.e.bound * D.e.small)
    ∃ a > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
      (L : Marked.Opening O) (H : L.Bounds) (P : PrincipalFactors c)
      {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan (L.family H P).finalLaws axes m)
      (o : OperatingData completedHilbert)
      (blocks : RegisteredClockBlocks), N ≤ blocks.s.floor →
      blocks.OnCarrier P.placement → O.Q = blocks.Q P.placement.map →
      PolygonCopies L.generators C₀ N →
      (∀ v, SquareCap X₀ (Real.sqrt (J/2)) v → P.placement.map v = v) →
      ∀ Q : FactorMap (elementaryBoundary c), (∀ v, boundedEnergy X₀ b v → Q.map v = v) →
      let F := L.family H P
      let f := registeredFactors F p o
      NewtonLowSquare (D.factors F p o) completedSectors J ∧
        ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
          ∀ v, boundedEnergy (finalCut F p o) a v → U v = v := by
  intro J
  have hJ : 0 < J := Barriers.threshold_pos c (D.e.bound * D.e.small)
  obtain ⟨a, ⟨ha, hab⟩, interval⟩ := square_interval (c := c) hJ hb
  refine ⟨a, ha, (Marked.eventually_late_square c (Real.sqrt (J/2)) (Real.sqrt_nonneg _)).mono ?_⟩
  intro N hN τ C₀ S T O L H P axes m p o blocks floor carrier head copies place Q outer F f
  have fixes {w : completedHilbert.E} (hw : SquareCap X₀ (Real.sqrt (J/2)) w) :=
    hN L H P (Z := blocks) floor carrier head copies.tuples hw
  refine ⟨?_, ?_⟩
  · intro v
    let w := (responseSquareObservable.spectral completedSectors).P (Iio ((J/2)/c.length^2)) v
    have hw : SquareCap X₀ (Real.sqrt (J/2)) w :=
      SquareCap.spectral (x := X₀) completedSectors rfl hJ.le v
    have hPlace : f.placement w = w := place w hw
    exact (congrArg f.placement (fixes hw).2.2.2.2.1).trans hPlace
  · intro U hU v hv
    have low := interval v hv
    have fix := fixes low
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fix.1
    · exact fix.2.1
    · exact fix.2.2.1
    · exact fix.2.2.2.1
    · exact place v low
    · exact outer v (boundedEnergy_mono hab hv)

set_option backward.isDefEq.respectTransparency false in
/-- Choose the interval and opening floor before the dated data. Square
fixation of the actual placement suffices for both conclusions. -/
theorem eventually_sharedSquare {b : ℝ} (hb : 0 < b) :
    let J := Barriers.threshold c (D.e.bound * D.e.small)
    ∃ a > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ {τ C₀ : ℝ}
      {S : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table S N} {O : RegisteredReserveInputs (.marked T)}
      (L : Marked.Opening O) (H : L.Bounds) (P : PrincipalFactors c)
      {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan (L.family H P).finalLaws axes m)
      (o : OperatingData completedHilbert)
      (d : Canonical.BH.HighClock (finalCut (L.family H P) p o)
        (registeredFactors (L.family H P) p o) J),
      N ≤ d.s.floor → (ofClock (L.family H P) p o d).OnCarrier P.placement →
      O.Q = (ofClock (L.family H P) p o d).Q P.placement.map →
      PolygonCopies L.generators C₀ N →
      (∀ v, SquareCap X₀ (Real.sqrt (J/2)) v → P.placement.map v = v) →
      ∀ Q : FactorMap (elementaryBoundary c), (∀ v, boundedEnergy X₀ b v → Q.map v = v) →
      let F := L.family H P
      let f := registeredFactors F p o
      NewtonLowSquare (D.factors F p o) completedSectors J ∧
        ∀ U ∈ [f.emission, f.occupied, f.clockRotation.symm, f.binding, f.placement, Q.map],
          ∀ v, boundedEnergy (finalCut F p o) a v → U v = v := by
  intro J
  obtain ⟨a, ha, tail⟩ := D.eventually_blockSquare hb
  refine ⟨a, ha, tail.mono ?_⟩
  intro N hN τ C₀ S T O L H P axes m p o d
  exact hN L H P p o (ofClock (L.family H P) p o d) (C₀ := C₀)

end QG.Scalar.Integration.RegisteredSlab
