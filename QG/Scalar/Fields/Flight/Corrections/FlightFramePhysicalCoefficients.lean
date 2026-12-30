import QG.Scalar.Fields.Flight.Grazing.FlightFrameOpenStrip
import QG.Scalar.Fields.Flight.Corrections.FlightFrameHessianCoefficient
import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphRoots
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogCoefficient
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableInverse
import QG.Scalar.Fields.Flight.Corrections.FlightFrameInterior

/-! Common domain for the local generator, the constraint solve
and the reciprocal of the even characteristic speed. The open
strip contains a compact neighborhood for both signed tests. -/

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
open scoped InnerProductSpace ContDiff

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

local notation "Point" => (Param × ℝ) × Space3
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

open Metric QG.Scalar.Laboratory.PilotGrazingAmbient

theorem flight_frame_physical_coefficients (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
    ∃ (O : Set Param) (ρ : ℝ), IsOpen O ∧ O ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧ 0 < ρ ∧
      let I := O ×ˢ Ioo (-τ) τ
      let K := cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2)
      let y := fun q : Param × ℝ => F.flow (energyData c (seedLabel c χ q.1)) q.2
      let H := fun q z => baseDensityValues c (y q) (F.base.lift (y q)) z
      let ψ := fun q z => flightFrameRoot (H q z)
      let A := fderiv ℝ (fderiv ℝ (flightFrameLagrangian c))
      let M := fun (P : DensityValues) (k : Space3) => flightFramePlaneMatrix c P (fun i => k i)
      IsOpen I ∧ IsCompact K ∧ K ⊆ I ∧
      (∀ q ∈ I, ∀ z, 0 < ψ q z ∧ (H q z).metric = (ψ q z)^4 • (1:Mat3) ∧
        0 < 1+(H q z).lapseCorrection) ∧
      FlightFrameAtInfinity I ψ 1 ∧ FlightFrameAtInfinity I (fun q z => (ψ q z)⁻¹) 1 ∧
      FlightFrameAtInfinity I (fun q z => (ψ q z)^2 / (1+(H q z).lapseCorrection)) 1 ∧
      FlightFrameCoefficient I (fun q z => Real.log ((H q z).metric 0 0)) ∧
      (∀ u v : Jet, FlightFrameAtInfinity I
        (fun q z => A (flightFrameBase c (y q) (F.base.lift (y q)) z) u v)
        (A (flatValues.coords,0) u v)) ∧
      (∀ i j, FlightFrameSeparable I (fun q z k => (M (H q z) k i j : ℂ))
        (fun k => (M flatValues k i j : ℂ))) ∧
      ∀ i j, FlightFrameSeparable I (fun q z k => ((M (H q z) k)⁻¹ i j : ℂ))
        (fun k => ((M flatValues k)⁻¹ i j : ℂ)) := by
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hA,hψ,hlog,hM⟩ := (hpos.and
    ((flight_frame_hessian_coefficient (E := Param × ℝ) F.base).and
      ((flight_frame_graph_roots (E := Param × ℝ) F.base).and
        ((flight_frame_log_coefficient (E := Param × ℝ) F.base).and
          (flight_frame_separable_matrix (E := Param × ℝ) F.base))))).exists
  obtain ⟨cap,hcap,strip⟩ := flight_frame_open_strip F hτ hr
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hFlow hLift hB
  obtain ⟨O,hO,hIn,⟨ρ,hρ,hK⟩,hy,hcoords⟩ := strip B hB
  refine ⟨O,ρ,hO,hIn,hρ,?_⟩
  intro I K y H ψ A M
  have hI : IsOpen I := hO.prod isOpen_Ioo
  have hH (q : Param × ℝ) (hq : q ∈ I) (z : Space3) :
      0 < ψ q z ∧ (H q z).metric = (ψ q z)^4 • (1:Mat3) ∧ 0 < 1+(H q z).lapseCorrection := by
    obtain ⟨he,hp,_⟩ := flight_frame_halo B q.1 hq.2
    rw [hFlow,hLift,B.label q.1 (hIn hq.1).1] at he hp
    let w := 1 + (F.base.lift (y q)).1.1 z
    have hw : 0 < w := (hp z).1
    have hmetric : (H q z).metric = w • (1:Mat3) := he z
    have hroot : ψ q z = Real.sqrt (Real.sqrt w) := by
      change Real.sqrt (Real.sqrt ((H q z).metric 0 0)) = _
      rw [hmetric]
      simp
    rw [hroot]
    refine ⟨by positivity,?_,(hp z).2⟩
    rw [show (4:ℕ) = 2 * 2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hw.le]
    exact hmetric
  obtain ⟨hp,hi,hl⟩ := hψ hy hcoords
  have hm := hM hy hcoords
  have ht := half_lt_self hτ
  exact ⟨hI,(isCompact_closedBall center B.r).cthickening.prod isCompact_Icc,
    Set.prod_mono hK (Icc_subset_Ioo (neg_lt_neg ht) ht),hH,hp,hi,hl,hlog hy hcoords,hA hI hy hcoords,hm,
    flight_frame_separable_inverse c (H := H) hp hi
      (fun q hq z => ⟨(hH q hq z).1,(hH q hq z).2.1⟩) hm⟩

end QG.Scalar.Fields
