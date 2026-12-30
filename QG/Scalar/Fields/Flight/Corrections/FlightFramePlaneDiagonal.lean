import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneMode
import QG.Scalar.Fields.Flight.Corrections.FlightFrameHalo
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingADM

/-! Identification with the actual signed cone on every noncentral
spatial point, on both real characteristic modes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped InnerProductSpace
open private tt_scale from QG.Scalar.Fields.Flight.Corrections.FlightFramePlanePrincipal

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

theorem flight_frame_plane_slice (B : SeedBox e hχ b τ center) (θ : Param)
    {t : ℝ} (ht : t ∈ Ioo (-τ) τ) {z : Space3} (hz : z ≠ 0) :
    let y := e.flow (energyData c (B.z θ)) t
    let H := baseDensityValues c y (e.lift y) z
    let ψ := (B.A θ).ψ (t,‖z‖)
    0 < ψ ∧ H.metric = ψ^4 • (1 : Mat3) ∧
      ∀ k : Space3, ScalarModel.Stations.coneFrequency (B.D θ).g t z k =
        (1+H.lapseCorrection)/ψ^2 * ‖k‖ - ∑ i, H.shift i * k i := by
  intro y H ψ
  have hr : (t,‖z‖) ∈ (B.A θ).region := by
    rw [B.pilot_region]
    exact ⟨ht,mem_univ _⟩
  obtain ⟨hs,_,he⟩ := flight_frame_halo B θ ht
  obtain ⟨hψ,hN,hV⟩ := he z hz
  have hpos : 0 < ψ := (B.A θ).ψ_pos _ hr
  refine ⟨hpos,?_,fun k => ?_⟩
  · change spatialMetric c y (e.lift y) z = _
    exact (hs z).trans (congrArg (fun r : ℝ => r • (1:Mat3)) hψ)
  · rw [pilotGrazing_coneFrequency_of_ADM hpos ((B.A θ).lapse_pos _ hr)
      ((B.A θ).metric _ _ hr (norm_pos_iff.mpr hz)),
      ← hN,grazingInner_coords,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun u : Space3 => u i) hV
    change H.shift i = (B.A θ).shift (t,‖z‖) * grazingUnitRadius z i at h
    rw [h,mul_assoc]

/-- At either sign the full principal Hessian against every
symmetric configuration and arbitrary auxiliary test is the
characteristic frequency times the normalized Euclidean pairing. -/
theorem flight_frame_plane_diagonal (B : SeedBox e hχ b τ center) (θ : Param)
    {t : ℝ} (ht : t ∈ Ioo (-τ) τ) {z : Space3} (hz : z ≠ 0) (k : Space3)
    {ε : ℝ} (hε : ε^2 = 1) {Q R : Mat3} (hQ : FlightFrameTT (fun i => k i) Q)
    (hR : R.IsSymm) (S : Mat3) (u r s : ℝ) (a : AuxiliarySlot → ℝ) :
    let y := e.flow (energyData c (B.z θ)) t
    let ψ := (B.A θ).ψ (t,‖z‖)
    let D := flightFramePlaneMode c ψ k Q ((-ε) • Q) u (-ε*u)
    let E := (flightFramePlaneMode c ψ k R S r s).shiftBy (flightFramePlaneAux (fun i => k i) a) 1
    fderiv ℝ (fderiv ℝ (flightFrameLagrangian c)) (flightFrameBase c y (e.lift y) z)
        (0,D.entry) (0,E.entry) =
      ‖k‖ * ScalarModel.Stations.coneFrequency (B.D θ).g t z (ε • k) *
        (dot3 Q R - ε * dot3 Q S + u*(r-ε*s)) := by
  intro y ψ D E
  let H := baseDensityValues c y (e.lift y) z
  obtain ⟨hpos,hH,cone⟩ := flight_frame_plane_slice B θ ht hz
  have hNorm : ‖ε‖ = 1 := by
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs,hε,Real.sqrt_one]
  have hShift : (∑ i, H.shift i * (ε • k) i) = ε * ∑ i, H.shift i * k i := by
    simp only [Finset.mul_sum,PiLp.smul_apply,smul_eq_mul,mul_left_comm]
  refine (flight_frame_plane_mode c H hpos hH (baseDensityRates c y (e.lift y) z)
    k hQ (tt_scale hQ (-ε)) hR S u (-ε*u) r s a).trans ?_
  rw [cone,norm_smul,hNorm,one_mul,dot3_scale,dot3_scale,hShift]
  linear_combination (-‖k‖ * (∑ i, H.shift i * k i) * (dot3 Q S + u*s)) * hε

end QG.Scalar.Fields
