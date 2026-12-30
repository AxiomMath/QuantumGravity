import QG.Scalar.Fields.Reconstruction.SourcedEinsteinBackground
import QG.Scalar.Geometry.Flow.WeightedEntrance

/-! The physical sourced lift stays available on the full signed slab of
the selected Einstein evolution. -/

noncomputable section

namespace QG.Scalar.Geometry

open ScalarModel Dirichlet Canonical.BH.RegularFlow

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The same source half-radius works on every signed solved interval.
At zero source the stationary value is the actual lift of the evolution. -/
theorem sourcedFlow_interior {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
    {B : StationaryEnergy c} (P : Fields.PhysicalSourcedLift B e.stationaryBranch.auxRadius)
    (hLift : e.lift = B.lift) (hSource : e.bound * e.small < P.radius / 2)
    {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y) (hSize : xNorm 6 y ≤ δ)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) e.small) (ht : |t| ≤ e.time / δ) :
    let u := e.flow y t
    SmoothEnergy u ∧ inBall (min e.radius (P.radius / 2)) u ∧
      realizeAux (P.lift (coordinates 2 u, 0)) = e.lift u := by
  obtain ⟨hFlow, _, hEvolution⟩ := e.evolution y δ hy hSize hδ
  obtain ⟨hBall, hSmooth, _⟩ := hFlow.2 t (abs_le.mp ht)
  have hTwo := (lower_X (by decide : 2 ≤ 6) (hSmooth 6)).2
  have hSource' : xNorm 2 (e.flow y t) < P.radius / 2 :=
    (hTwo.trans ((hEvolution t ht).1.trans
      (mul_le_mul_of_nonneg_left hδ.2 (zero_le_one.trans e.positive.2.2.2.1)))).trans_lt hSource
  refine ⟨hSmooth, ⟨hBall.1, lt_min hBall.2 hSource'⟩, ?_⟩
  rw [P.unsourced _ hSmooth (hSource'.trans (half_lt_self P.positive)), hLift]
  rfl

/-- One elimination gives the sourced slab, its common tangent and the
whole weighted-ball entrance. The source witness is indexed by the very
stationary branch used by the returned evolution. -/
theorem EinsteinFlow.sourcedWeightedEntrance {c : Constants} (A : EinsteinFlow c)
    (x : Realized c) (hChart : x.Q.cutoff.chart = QG.Geometry.einsteinChart c)
    {cap horizon : ℝ} (hCap : 0 < cap) (hHorizon : 0 < horizon) :
    ∃ (e : Canonical.Background x) (S : History → Tangent)
        (P : Fields.PhysicalSourcedLift A.base e.stationaryBranch.auxRadius),
      e.flow = A.flow ∧ e.lift = A.base.lift ∧ e.grad = A.gradient.grad ∧
      e.radius = A.radius ∧ e.small ≤ cap ∧ e.time ≤ horizon ∧
      Canonical.Linearizes e S ∧
      (∀ D, Canonical.GoodFamily e D → ∃ B ≥ 1, ∀ h ∈ D, TangentBound B (S h)) ∧
      Canonical.FiniteDependence e ∧ e.bound * e.small < P.radius / 2 ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) e.small, ∃ s > (0 : ℝ), s ≤ x.Q.cutoff.chart.radius ∧
        ∀ z, smallData s z → X 6 (energyData c z) ∧ xNorm 6 (energyData c z) ≤ δ ∧
          inBall e.radius (energyData c z) ∧
          |e.E (energyData c z) - QG.Geometry.freeEnergy z| ≤
            (1/2 : ℝ) * QG.Geometry.freeEnergy z := by
  obtain ⟨e, hFlow, hLift, hGrad, hRadius, hSize, hTime, ⟨S, hS, hBound⟩, hFinite,
      P, hSource⟩ := Fields.EinsteinFlow.sourcedBackground A x hChart hCap hHorizon
  refine ⟨e, S, P, hFlow, hLift, hGrad, hRadius, hSize, hTime, hS, hBound, hFinite, hSource, ?_⟩
  have entrance (C : Chart c) (hC : C = QG.Geometry.einsteinChart c)
      (eC : Canonical.Evolution C) :
      ∃ δ ∈ Set.Ioo (0 : ℝ) eC.small, ∃ s > (0 : ℝ), s ≤ C.radius ∧
        ∀ z, smallData s z → X 6 (energyData c z) ∧ xNorm 6 (energyData c z) ≤ δ ∧
          inBall eC.radius (energyData c z) ∧
          |eC.E (energyData c z) - QG.Geometry.freeEnergy z| ≤
            (1/2 : ℝ) * QG.Geometry.freeEnergy z := by
    subst C
    exact weightedEntrance_onEvolution eC
  exact entrance _ hChart e

end QG.Scalar.Geometry
