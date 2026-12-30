import QG.Scalar.Integration.Registered
import QG.Scalar.Geometry.Flow.EinsteinComparison

/-! Install the signed Einstein evolution and its history tangents on the same cutoff used
for the final Borel registration. -/

noncomputable section

namespace QG.Scalar.Integration
open ScalarModel Construction Witness Boson QG.Approximation

variable {c : Constants} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- The registered approximation retains the tested series' regulator, which
was constructed with the Einstein chart before selecting the placement. -/
theorem finalCut_chart : (finalCut F p o).Q.cutoff.chart = QG.Geometry.einsteinChart c := by
  change p.blocks.data.regulator.chart = QG.Geometry.einsteinChart c
  rfl

open Set QG.Canonical QG.Canonical.CommonDevelopment in
/-- Use the smaller common entrance cap on the same signed flow. All
ordered comparison waits of this installed background have the forward
consistency supplied by the marked overlap theorem. -/
theorem registeredBackgroundWithOverlap :
    let R := QG.Scalar.Geometry.solveEinsteinFlow c
    ∃ e : Canonical.Background (finalCut F p o), e.flow = R.flow ∧ e.lift = R.base.lift ∧
      (∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1,
          ∀ h ∈ D, QG.Scalar.Geometry.TangentBound B (S h)) ∧
      ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Ioc 0 e.small →
        ∀ z ε, SmoothEnergy z → xNorm 6 z ≤ ε → ε ∈ Ioc 0 e.small →
          ∀ t (ht : t ∈ comparisonTimes e δ) s (hs : s ∈ comparisonTimes e ε)
            O O', IsOpen O → IsOpen O' → ∀ σ : SliceIdentification O O',
            QG.Scalar.Geometry.ForwardConsistency (comparisonWait e y δ t ht) (comparisonWait e z ε s hs) σ :=
  (QG.Scalar.Geometry.solveEinsteinFlow c).canonical_background_with_overlap
    (finalCut F p o) (finalCut_chart F p o)

/-- Use the chosen signed evolution and stationary lift at the actual final cut. One
history tangent linearizes the evolution and is bounded in both directions uniformly on
each good family. -/
theorem registeredBackground :
    let R := QG.Scalar.Geometry.solveEinsteinFlow c
    ∃ e : Canonical.Background (finalCut F p o), e.flow = R.flow ∧ e.lift = R.base.lift ∧
      ∃ S : History → ScalarModel.Tangent, Canonical.Linearizes e S ∧
        ∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1,
          ∀ h ∈ D, QG.Scalar.Geometry.TangentBound B (S h) := by
  obtain ⟨e, hf, hl, hS, _⟩ := registeredBackgroundWithOverlap F p o
  exact ⟨e, hf, hl, hS⟩

end QG.Scalar.Integration
