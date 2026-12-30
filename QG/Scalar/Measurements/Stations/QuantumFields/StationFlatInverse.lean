import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatProbe
import QG.Scalar.Measurements.NullFaces.Curvature.StationMasterDensity
import QG.Scalar.Measurements.NullFaces.Flux.StationIncidentPairing

/-! The marked vacuum inverse of the prescribed physical family. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Boson
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {χ : Test} {hχ : Completion χ} {u : Param}

/-- Use the zero-strength member itself, preserving the equatorial
solution, the trace and the incident representative before choosing C. -/
theorem SeedBox.vacuum_inverse (B : SeedBox e hχ b τ u)
    (A : StationaryEnergy c) (hLift : e.lift = A.lift) :
    let D₀ := B.D (0,u.2)
    StationConeControl D₀ → StationSourceKernel D₀ → ∀ E : StationEquatorFamily D₀,
      ∃ D : Diamond e b 0, HEq D D₀ ∧ ∃ W : StationEnergyFamily D false,
        HEq W.toStationEquatorFamily E ∧
        ∀ C ≥ B.C, ∃ I : Inverse modes D false C,
          I.read = W.read modes ∧
          (∀ J : StationCompactSource D, I.f (I.read J.val) =ᵐ[volume] W.incident J) ∧
          (∀ F, ¬completed D.B F → I.f F = 0) := by
  have hz := (B.label _ B.reference).trans (seedLabel_zero_strength χ u.2)
  have hd := B.certified _ B.reference
  have hs := (B.incident_kernel (positive := false) (θ := (0,u.2)) le_rfl rfl).1
  have hi := fun C (hC : B.C ≤ C) =>
    B.inverse_of_bounds (positive := false) (θ := (0,u.2)) hC rfl
  obtain ⟨P,hSeed,hP⟩ := B.raw _ B.reference
  rw [← hP] at hd hs hi ⊢
  clear hP
  generalize B.z (0,u.2) = z at hz P hSeed hd hs hi ⊢
  subst z
  intro D hc hk E
  obtain ⟨W,V,hW,hV,hDense⟩ := stationMaster_density P hχ hSeed hs
    (fun _ => ⟨rfl,rfl⟩) hd hc E
  have hNorm (J : StationCompactSource D) :=
    stationFlat_incident P hχ hSeed A hLift hd hc W J (V J) (hV J modes)
  refine ⟨D,HEq.rfl,W,heq_of_eq hW,?_⟩
  intro C hC
  have h₂ : 2 ≤ C := (by norm_num : (2:ℝ) ≤ 4).trans (B.strict.1.trans hC)
  have h₁ : 1 ≤ C := one_le_two.trans h₂
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  refine hi C hC hc hk W (fun G _ hG =>
    hDense modes G (faceEnergyDomain_smooth hB hG)) ?_ ?_
  · intro i
    rw [(hNorm i).1]
    exact ⟨div_le_self (Real.sqrt_nonneg _) h₁,le_mul_of_one_le_left (Real.sqrt_nonneg _) h₁⟩
  · intro i d
    have hd₀ : 0 ≤ d := mul_nonneg c.quantum.le ENNReal.toReal_nonneg
    have he : normAmp (W.v i.slab)^2 = d/2 := by
      rw [(hNorm i).2]
      unfold d
      ring
    rw [he]
    exact ⟨div_le_div_of_nonneg_left hd₀ (by norm_num) h₂,
      (half_le_self hd₀).trans (le_mul_of_one_le_left hd₀ h₁)⟩

open QG.Scalar.Geometry

/-- Both marked members are selected before the common comparison
constant. Every enlargement of the strictness constant already works
on the zero-strength member, for the installed harmonic system. -/
theorem prescribed_vacuum_inverse (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
          (∃ D : Diamond e b 0, HEq D (B.D (0,a)) ∧
            ∀ C ≥ B.C, Nonempty (Inverse modes D false C)) ∧
          ∀ θ ∈ Metric.closedBall (Real.pi*c.G*η^2,a) r,
            StationConeControl (B.D θ) ∧ StationSourceKernel (B.D θ) ∧
              Nonempty (StationEnergyFamily (B.D θ) true) ∧ xNorm 6 (energyData c (B.z θ)) < cap := by
  filter_upwards [prescribed_energy_boxes hχ G hFlow hLift hSize hRadius ht hGreen hτ hcap]
    with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  obtain ⟨B,hB,⟨hc,hk,⟨U⟩⟩,hAll⟩ := hr
  obtain ⟨D,hD,W,_,hI⟩ := B.vacuum_inverse G.base hLift hc hk U.toStationEquatorFamily
  exact ⟨B,hB,⟨D,hD,fun C hC => ⟨(hI C hC).choose⟩⟩,hAll⟩

end QG.Scalar.Measurements.Stations
