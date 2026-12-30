import QG.Scalar.Measurements.NullFaces.Flux.SeedReadEnergy
import QG.Scalar.Measurements.Stations.Variation.StationEquatorBoxes

/-! Choose the physical profiles and the restored Cauchy representatives together. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff Topology NNReal ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}
  {τ B : ℝ} {χ : Test} {θ : Param}

open scoped Matrix.Norms.Frobenius

/-- Witnesses of the zero extension retained for the polar current calculation.
Each harmonic system reads the same displacement of the same signed solution. -/
def StationRegularRead (D : Diamond e b z) (h : Source)
    (F : Harmonics → Profile) : Prop :=
  ∃ (ξ : Four → Four) (Y : Harmonics → ModeIndex → ℝ → Duo),
    let v := movePoints D.g D.field h ξ
    polarGauge D.q D.patch ξ v ∧ Bondi D v.1 ∧
    ∀ H, F H = seedPhysicalAffineRead D H h v (Y H) ∧
      (∀ j, Y H j 0 = 0 ∧
        (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m (Y H j) r) ∧
        ∀ r ∈ Ioc 0 D.rim, Y H j =ᶠ[𝓝 r] rawEven D H v j) ∧
      ∃ M ≥ (0 : ℝ), ∀ j r, r ∈ Icc 0 D.rim →
        ‖Y H j r‖ ≤ M/((j.degree:ℝ)+1)^4 ∧ ‖deriv (Y H j) r‖ ≤ M/((j.degree:ℝ)+1)^4

/-- One source choice before restricting to the particular harmonics of the network. -/
structure StationEnergyFamily (D : Diamond e b z) (positive : Bool)
    extends StationEquatorFamily D where
  read : Harmonics → Source → Profile
  trace : ∀ (J : Source) (hJ : completeIn D J),
    let h := A ⟨J,hJ.1⟩ - R ⟨J,hJ.1⟩
    StationRegularRead D h (fun H => read H J) ∧
    ∀ H, NullData D H positive h (read H J) ∧ energyDomain positive D.B (read H J)

private theorem station_regular_read (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ (h : Source) (ξ : Four → Four) (K : FlatFaceRayPoint → Tensor) (E : FlatFaceRayPoint → ℝ),
      let v := movePoints D.g D.field h ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      (∀ a ∈ P.U ×ˢ P.S, 0 ≤ a.2 → ∀ n : Space3, ∀ m : ℕ, ContDiffAt ℝ m K (a,n)) →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → v.1 (radialMap D.q a n) = a.2^2 • K (a,n)) →
      (∀ r ∈ Icc 0 P.rim, ∀ n : Angle, ∀ m : ℕ, ContDiffAt ℝ m E ((0,r),n.val)) →
      (∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → E (a,n) = v.2 (radialMap D.q a n)) →
      StationRegularRead D h
        (fun H => seedPhysicalAffineRead D H h v (seedTraceRawEven P K E H)) := by
  intro D h ξ K E v hg hb hK hMetric hE hScalar
  refine ⟨ξ,seedTraceRawEven P K E,hg,hb,fun H => ⟨rfl,?_,seedTraceRawEven_decay P hK hE H⟩⟩
  intro j
  exact ⟨(P.traceRawEven_vertex hK H j (E := E)).1,
    fun _ hr m => P.traceRawEven_smoothAt hK hE H j hr m,
    fun _ hr => P.traceRawEven_agrees hχ hz v K E hMetric hScalar H j hr⟩

private theorem station_energy_family (U : StationEquatorFamily D)
    (h : ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ F : Harmonics → Profile, StationRegularRead D (A-R) F ∧
        ∀ H, NullData D H positive (A-R) (F H) ∧ energyDomain positive D.B (F H)) :
    ∃ V : StationEnergyFamily D positive, V.toStationEquatorFamily = U := by
  have hx (J : Source) (hJ : completeIn D J) :=
    h hJ (U.green ⟨J,hJ.1⟩).1 (U.green ⟨J,hJ.1⟩).2.1
  let read (H : Harmonics) (J : Source) := if hJ : completeIn D J then (hx J hJ).choose H else 0
  refine ⟨⟨U,read,?_⟩,rfl⟩
  intro J hJ
  simp only [read,dite_eq_left hJ]
  exact (hx J hJ).choose_spec

variable {hχ : Completion χ} {center : Param}

/-- Retain the original family of Green solutions on every positive diamond. -/
theorem SeedBox.energy_family (B : SeedBox e hχ b τ center)
    (hθ : θ ∈ Metric.closedBall center B.r) (U : StationEquatorFamily (B.D θ)) :
    ∃ V : StationEnergyFamily (B.D θ) true, V.toStationEquatorFamily = U := by
  apply station_energy_family U
  intro J R A hJ hR hA
  have hD := B.certified θ (B.covers hθ)
  have hStrict := B.strict.2 θ hθ
  obtain ⟨P,hs,hP⟩ := B.raw θ (B.covers hθ)
  rw [← hP] at hD hStrict hJ hR hA ⊢
  obtain ⟨ξ,K,E,hg,hb,hK,hMetric,hE,hScalar,h⟩ :=
    signedGreen_physical_energy P hχ hs hD hStrict hJ hR hA
  exact ⟨_,station_regular_read P hχ hs (A-R) ξ K E hg hb hK hMetric hE hScalar,h⟩

/-- The vacuum member uses exactly the same source choice, at strength zero. -/
theorem SeedBox.vacuum_energy_family (B : SeedBox e hχ b τ center)
    (U : StationEquatorFamily (B.D (0,center.2))) :
    ∃ V : StationEnergyFamily (B.D (0,center.2)) false, V.toStationEquatorFamily = U := by
  apply station_energy_family U
  intro J R A hJ hR hA
  have hD := B.certified _ B.reference
  have hz := (B.label _ B.reference).trans (seedLabel_zero_strength χ center.2)
  obtain ⟨P,hs,hP⟩ := B.raw _ B.reference
  rw [← hP] at hD hJ hR hA ⊢
  clear hP
  generalize B.z (0,center.2) = z' at hz P hs hD hJ hR hA ⊢
  subst z'
  obtain ⟨ξ,K,E,hg,hb,hK,hMetric,hE,hScalar,h⟩ :=
    signedGreen_vacuum_energy P hχ hs hD hJ hR hA
  exact ⟨_,station_regular_read P hχ hs (A-R) ξ K E hg hb hK hMetric hE hScalar,
    fun H => ⟨(h H).1,(h H).2.1⟩⟩

open QG.Scalar.Geometry

/-- Retain both physical faces with the same arbitrary smallness cap
and cone control for the two-source Stokes calculation. -/
theorem prescribed_energy_boxes (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
          (StationConeControl (B.D (0,a)) ∧ StationSourceKernel (B.D (0,a)) ∧
            Nonempty (StationEnergyFamily (B.D (0,a)) false)) ∧
          ∀ θ ∈ Metric.closedBall (Real.pi*c.G*η^2,a) r,
            StationConeControl (B.D θ) ∧ StationSourceKernel (B.D θ) ∧
              Nonempty (StationEnergyFamily (B.D θ) true) ∧ xNorm 6 (energyData c (B.z θ)) < cap := by
  obtain ⟨δ,hδ,_,hctrl⟩ := stationConeControl_small G hFlow hLift ht hτ
  filter_upwards [prescribed_equator_boxes hχ G hFlow hLift hSize hRadius ht hGreen hτ
    (lt_min hδ.1 hcap)] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  obtain ⟨B,rfl,⟨_,hK,⟨U⟩⟩,hAll⟩ := hr
  obtain ⟨V,_⟩ := B.vacuum_energy_family U
  have hzero := (B.label _ B.reference).trans (seedLabel_zero_strength χ a)
  have hsize : xNorm 6 (energyData c (B.z (0,a))) < δ := by
    rw [hzero,energyData_zero,xNorm_zero]
    exact hδ.1
  refine ⟨B,rfl,⟨hctrl _ (B.slab _) hsize,hK,⟨V⟩⟩,?_⟩
  intro θ hθ
  obtain ⟨_,hk,⟨u⟩,hz⟩ := hAll θ hθ
  obtain ⟨v,_⟩ := B.energy_family hθ u
  exact ⟨hctrl _ (B.slab θ) (lt_min_iff.mp hz).1,hk,⟨v⟩,(lt_min_iff.mp hz).2⟩

end QG.Scalar.Measurements.Stations
