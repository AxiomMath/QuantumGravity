import QG.Scalar.Fields.Flight.Corrections.FlightFrameInverseSpeed
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogSlope
import QG.Scalar.Geometry.Flow.EinsteinTensorEvolution
import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalSlices
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient

/-! The gradient used in the Cartesian weak tests and the rotation
law use one Hamiltonian branch on the entire signed chart. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Time" => Param × ℝ

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

open private buffer_mono from QG.Scalar.Geometry.Flow.CanonicalEinsteinEvolution
open private diamond_regular_date from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private hasDerivAt_timeSlice from QG.Scalar.Fields.Flight.Corrections.FlightFrameSumSlope

theorem flight_frame_evolution (F : EinsteinFlow c) :
    ∃ E : Canonical.Evolution (einsteinChart c),
      E.grad = F.gradient.grad ∧ E.radius = F.radius := by
  obtain ⟨g,hg,_,hR,hEq⟩ := F.geometric_evolution
  obtain ⟨d,hd,hdF,t,ht,htF,hBuf⟩ := F.tangent_buffer_of_reconstructs_below hg hR
  have hd' : min d g ≤ F.size := (min_le_left ..).trans hdF
  have hcap := (mul_le_mul_of_nonneg_left hd'
    (zero_le_one.trans (F.bound_ge_one.trans F.sizes.2.2.1))).trans_lt F.sizes.2.2.2
  let E := F.toHamiltonianBranch.evolution ⟨lt_min hd hg,ht,F.sizes.2.2.1,hcap⟩
    (buffer_mono F hBuf (min_le_left ..) le_rfl) fun y δ hy hs hδ s hst => by
      have hsF := hst.trans (div_le_div_of_nonneg_right htF hδ.1.le)
      exact ⟨((F.dynamics hy hs ⟨hδ.1,hδ.2.trans hd'⟩).2.2 s hsF).1,
        hEq y δ hy hs ⟨hδ.1,hδ.2.trans (min_le_right ..)⟩ s
          (abs_lt.mp (hsF.trans_lt (F.public_time hδ.1)))⟩
  exact ⟨E,rfl,rfl⟩

theorem flight_frame_signed_slice (F : EinsteinFlow c) (B : SeedBox e hχ b τ center)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    {θ : Param} (hθ : θ ∈ B.V) {t : ℝ} (ht : t ∈ Ioo (-τ) τ) :
    let y := F.flow (energyData c (seedLabel c χ θ)) t
    let H := baseDensityValues c y (F.base.lift y)
    (∀ O : Rot, facePastRotateAmp O y =ᵐ[volume] y) ∧
      ∀ (O : Rot) z, flightFrameInverseSpeed (H (O z)) = flightFrameInverseSpeed (H z) := by
  intro y H
  have hmem : t ∈ (B.D θ).slab := by rw [B.slab]; exact ht
  obtain ⟨d,hd,_,hsize,hEnd⟩ := diamond_regular_date hmem
  have he : Canonical.restart e [(B.z θ,0)] 0 = energyData c (seedLabel c χ θ) := by
    simp [Canonical.restart,Canonical.follow,B.label θ hθ]
  rw [he] at hsize
  constructor
  · intro O
    have h := facePast_seed_flow_orthogonal e O hχ (seedLabel_spec c χ θ) hd hsize hEnd
    rw [hFlow] at h
    exact h
  have hr := (flight_frame_inverse_speed B θ ht).2.1
  rw [hFlow,hLift,B.label θ hθ] at hr
  exact hr

theorem flight_frame_radial_slope {I : Set (Time)} (hI : IsOpen I)
    {p : Time → Function3} (hp : FlightFrameCoefficient I p)
    {θ : Param} {t : ℝ} (ht : (θ,t) ∈ I) (O : Rot)
    (h : ∀ᶠ s in 𝓝 t, ∀ z, p (θ,s) (O z) = p (θ,s) z) (z : Space3) :
    fderiv ℝ (fun q => p q (O z)) (θ,t) (0,1) = fderiv ℝ (fun q => p q z) (θ,t) (0,1) := by
  have hReg (x : Space3) : ContDiffOn ℝ ∞ (fun q => p q x) I :=
    hp.smooth.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun q hq => ⟨hq,mem_univ x⟩)
  have hNear : (fun s => p (θ,s) z) =ᶠ[𝓝 t] fun s => p (θ,s) (O z) :=
    h.mono fun _ hs => (hs z).symm
  exact ((hasDerivAt_timeSlice hI ht (hReg (O z))).congr_of_eventuallyEq hNear).unique
    (hasDerivAt_timeSlice hI ht (hReg z))

end QG.Scalar.Fields
