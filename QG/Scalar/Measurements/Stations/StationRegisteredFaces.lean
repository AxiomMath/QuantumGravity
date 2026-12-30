import QG.Scalar.Fields.Flight.Optics.FlightRegisteredTrace
import QG.Scalar.Measurements.Stations.StationDevelopment
import QG.Scalar.Measurements.Stations.Optics.StationEntranceRegistered

/-! Price the selected optical pair and return both flights on the same registered slab. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Canonical.Stations Witness Boson Fields QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open QG.Scalar.Geometry (solveEinsteinFlow)
open Barriers (modes)
open QG.Scalar.Dynamics.Einstein (ExtractedMarks)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {χ : Test} {hχ : Completion χ} {τ : ℝ}

/-- The geometry, energy bills, vacuum and physical probes use one choice
of affine band. The two compact-source comparisons suffice for both faces. -/
def StationFaceChoices (w : Field x) (U : Geometry.Optical.Annulus e hχ τ)
    {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (δ : ℝ) : Prop :=
    let cap := min (min (min δ (min e.small (e.time/τ))) (stationVaryCap hF hS hτ))
      (stationSphericalCap e hτ)
    ∃ f₀ : StationCellBasis 55, ∃ y ∈ U.Y, ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ (ε : ℝ) (O : Set Param) (Q : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O Q ∧
      ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∃ B : SeedBox e hχ b τ p, B.r = r ∧
      ∃ (A : StationOpticalPair B (2*b) ε cap O Q)
        (T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
          (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r)
        (I : Band) (patch : StationCellPatch b y B.r I),
        U.Z.optical B I Q ∧ ∃ cost, B.EntrancePrices w cost ∧
        ∀ C ≥ max B.C A.large.C, (∀ θ hθ, (A.small.family θ hθ).comparison C) →
        (∀ θ hθ, (A.outer.family θ hθ).comparison C) →
        (∃ d : Diamond e b 0, HEq d (B.D (0,a)) ∧ ∃ V₀ : Inverse modes d false C,
          ∀ R > 0, FlatWardData V₀ S R ∧ FlatAccess w V₀ S R) ∧
        ∃ (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
          (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
          StationPhysicalProbes w S U hτ A T patch V V₁ ∧
          let P := B.prior hτ V I patch.top
          P.center = p ∧ BothFaces w S P

/-- The two-dimensional launch estimate holds eventually for every radius
inside the chosen optical box. Apply it there before installing the inverses.
The marked return comparison covers every compact in the two actual slabs. -/
theorem stationRegisteredFaces {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    (upper : PathUpperCore (D.final F p o))
    (hχ : Completion χ)
    (hOpen : ∀ K : Set Label, IsCompact K →
      K ⊆ Submodule.span ℝ (Set.range (stationEntrance_seedDirections χ)) →
      (∀ z ∈ K, smallData D.s z) → ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ z ∈ K,
        rms (D.final F p o).D.energy (launch (D.field F p o) z L)
          (L * (D.final F p o).Q.cutoff.chart.energy z) (L * ε))
    (hτ : 0 < τ) :
    let w := D.field F p o
    let e := D.background F p o
    let hF : PilotBounds (solveEinsteinFlow c) e D.S :=
      ⟨D.pilot.size,D.pilot.time,D.pilot.singletons,D.pilot.intervals,D.pilot.hessian⟩
    ∃ U : Geometry.Optical.Annulus e hχ τ,
      ∀ δ > (0:ℝ), StationFaceChoices w U hF D.linearizes hτ δ := by
  intro w e hF
  obtain ⟨_,hc,form⟩ := upper.form
  have hRad : e.radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← D.base]
    exact D.radius.le.trans (D.A.subset.trans D.A.gradient.subset)
  obtain ⟨U,select⟩ := stationPhysicalArrays w hχ hF D.linearizes D.flow D.lift_eq hRad
    (D.green _ rfl rfl le_rfl le_rfl le_rfl) hτ
  refine ⟨U,?_⟩
  intro δ hδ
  obtain ⟨f₀,y,hy,h⟩ := select δ hδ
  refine ⟨f₀,y,hy,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨ε,O,Q,hQ,hb⟩ := ha
  refine ⟨ε,O,Q,hQ,hb.mono ?_⟩
  intro b hη
  filter_upwards [hη, stationEntrance_seedSmallData c χ a D.positive,
    stationEntrance_seedBounds (D.final F p o).Q.cutoff.chart hχ a] with η hr hs ht
  filter_upwards [hr,hs,ht] with r hBox hSmall hBounds
  obtain ⟨B,hB,A,T,I,patch,hOpt,hInv⟩ := hBox
  obtain ⟨hK,_,hm,_,hM,hSeeds⟩ := hBounds
  have hLaunch := hOpen _ hK (stationEntrance_seedImage_span c χ _) hSmall
  subst r
  obtain ⟨cost,price⟩ := B.entrance_prices (newton_slab_assigned D F p o)
    w completedSectors (lateShear c) whiteBasis rfl rfl rfl hc form hm hM hSeeds hLaunch
  refine ⟨B,rfl,A,T,I,patch,hOpt,cost,price,?_⟩
  intro C hC hIn hOut
  obtain ⟨⟨d,hd,⟨V₀⟩⟩,V,V₁,hProbe⟩ := hInv C hC hIn hOut
  refine ⟨⟨d,hd,V₀,?_⟩,V,V₁,hProbe,rfl,?_⟩
  · intro R hR
    exact ⟨flatWardData_stationaryEquator V₀ D.linearizes hR (solveEinsteinFlow c).base D.lift_eq,
      flatAccess_stationaryEquator w V₀ D.linearizes hR (solveEinsteinFlow c).base D.lift_eq⟩
  · have trace := flight_registered_trace D F p o hτ A.small
      ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..)))
      ((le_max_left ..).trans hC) hIn
    exact flight_both_faces D F p o orders low marks B hτ price hd V₀ V I patch.top
      A.small.family trace

end QG.Scalar.Measurements.Stations
