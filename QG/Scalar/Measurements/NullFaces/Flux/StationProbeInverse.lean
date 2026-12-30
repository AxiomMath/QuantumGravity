import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatInverse
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeReading

/-! The two incident estimates and the labelled readings on a prescribed positive box. -/

noncomputable section

open Filter Set MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson
open Barriers (modes)
open QG.Scalar.Geometry (EinsteinFlow)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {χ : Test} {hχ : Completion χ} {u θ : Param}

/-- Two comparisons on individual compact sources, in the original
incident variables and in the restored equatorial energy variables. -/
def StationEnergyFamily.comparison {z : Label} {D : Diamond e b z}
    (W : StationEnergyFamily D true) (C : ℝ) : Prop :=
  ∀ J : StationCompactSource D,
    let F := W.read modes J.val
    let d := c.hbar * (energyForm true D.B F).toReal
    (halfNorm F / C ≤ normAmp (W.incident J) ∧ normAmp (W.incident J) ≤ C * halfNorm F) ∧
      d / C ≤ normAmp (W.v J.slab)^2 ∧ normAmp (W.v J.slab)^2 ≤ C*d

/-- The source family, including its actual signed displacements, is fixed
before the norm comparison. The resulting inverse reads every odd probe. -/
theorem SeedBox.probe_inverse (B : SeedBox e hχ b τ u) (hθ : θ ∈ closedBall u B.r)
    (hd : Canonical.Regular e (stripHistory (B.z θ) τ)) :
    let D := B.D θ
    StationConeControl D → StationSourceKernel D → ∀ E : StationEquatorFamily D,
      ∃ W : StationEnergyFamily D true, W.toStationEquatorFamily = E ∧
        (∃ (P : SeedDiamondRawInputs e (B.z θ) τ b) (hz : Seed c χ θ (B.z θ)),
          P.realize hχ hz = D ∧ ∀ J : StationCompactSource D,
            ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
              ∀ H, W.read H J.val = U.read H) ∧
        ∀ C ≥ B.C, W.comparison C →
          ∃ V : Inverse modes D true C, V.read = W.read modes ∧
            (∀ J : StationCompactSource D, V.f (V.read J.val) =ᵐ[volume] W.incident J) ∧
            (∀ F, ¬completed D.B F → V.f F = 0) ∧ StationWaveReading V (stationProbeFace D) := by
  have hs := B.strict.2 θ hθ
  have hf := B.certified θ (B.covers hθ)
  have hi := fun C (hC : B.C ≤ C) => B.inverse_of_bounds (positive := true) (θ := θ) hC hθ
  obtain ⟨P,hz,hP⟩ := B.raw θ (B.covers hθ)
  rw [← hP] at hs hf hi ⊢
  intro D hc hk E
  obtain ⟨W,U,hW,hU,hDense⟩ := stationMaster_density P hχ hz hs (by simp) hf hc E
  refine ⟨W,hW,⟨P,hz,rfl,fun J => ⟨U J,hU J⟩⟩,?_⟩
  intro C hC hBounds
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  obtain ⟨V,hV,hJ,hZero⟩ := hi C hC hc hk W
    (fun G _ hG => hDense modes G (faceEnergyDomain_smooth hB hG))
    (fun J => (hBounds J).1) (fun J => (hBounds J).2)
  exact ⟨V,hV,hJ,hZero,stationProbeReading P hχ hz hd hf hc W U (fun J => hU J modes) V hV⟩

/-- One harmonic system and one box serve the control and every positive
member, with the prescribed quantifier order. -/
theorem prescribed_probe_inverse (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
        (∃ D : Diamond e b 0, HEq D (B.D (0,a)) ∧
          ∀ C ≥ B.C, Nonempty (Inverse modes D false C)) ∧
        ∀ θ ∈ closedBall (Real.pi*c.G*η^2,a) r,
          StationConeControl (B.D θ) ∧ StationSourceKernel (B.D θ) ∧
          xNorm 6 (energyData c (B.z θ)) < cap ∧ Canonical.Regular e (stripHistory (B.z θ) τ) ∧
          ∃ W : StationEnergyFamily (B.D θ) true,
            (∃ (P : SeedDiamondRawInputs e (B.z θ) τ b) (hz : Seed c χ θ (B.z θ)),
              P.realize hχ hz = B.D θ ∧ ∀ J : StationCompactSource (B.D θ),
                ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
                  ∀ H, W.read H J.val = U.read H) ∧
            ∀ C ≥ B.C, W.comparison C →
              ∃ V : Inverse modes (B.D θ) true C, V.read = W.read modes ∧
                (∀ J : StationCompactSource (B.D θ), V.f (V.read J.val) =ᵐ[volume] W.incident J) ∧
                (∀ F, ¬completed (B.D θ).B F → V.f F = 0) ∧
                StationWaveReading V (stationProbeFace (B.D θ)) := by
  filter_upwards [self_mem_nhdsWithin,
    prescribed_vacuum_inverse hχ G hFlow hLift hSize hRadius ht hGreen hτ hcap] with a ha ha'
  obtain ⟨δ,_,_,hStrip⟩ := eventually_stripHistory e χ a hτ
  have hBall := eventually_prescribed_closedBall c (show 0 < a from ha)
    (hStrip.filter_mono nhdsWithin_le_nhds)
  filter_upwards [ha'] with b hb
  filter_upwards [hb,hBall] with η hη hη'
  obtain ⟨R,hR,_,_,h⟩ := hη'
  filter_upwards [hη,Ioo_mem_nhdsGT hR] with r hr hr'
  obtain ⟨B,rfl,hVac,hPos⟩ := hr
  refine ⟨B,rfl,hVac,?_⟩
  intro θ hθ
  obtain ⟨hc,hk,⟨E⟩,hN⟩ := hPos θ hθ
  have hd := (h θ (closedBall_subset_closedBall hr'.2.le hθ)).1
  rw [← B.label θ (B.covers hθ)] at hd
  obtain ⟨W,_,hW⟩ := B.probe_inverse hθ hd hc hk E.toStationEquatorFamily
  exact ⟨hc,hk,hN,hd,W,hW⟩

end QG.Scalar.Measurements.Stations
