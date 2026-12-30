import QG.Scalar.Fields.Flight.Corrections.FlightFrameGraphCone
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowSeriesAction
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneDiagonal
import QG.Scalar.Fields.Flight.Grazing.FlightFrameOpenStrip

/-! The positive-frequency term of the physical window on the
signed chart agrees locally with either ray extension. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian
open ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

local notation "Time" => Param × ℝ
local notation "Phase" => Space3 × Space3

def flightFrameFrequency (F : EinsteinFlow c) (χ : Test) (q : Time) (z : Space3) :=
  let y := F.flow (energyData c (seedLabel c χ q.1)) q.2
  flightFrameCone (baseDensityValues c y (F.base.lift y) z)

theorem flight_frame_cone_germ (F : EinsteinFlow c) (B : SeedBox e hχ b τ center)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    {θ : Param} (hθ : θ ∈ B.V) {t : ℝ} (ht : t ∈ Ioo (-τ) τ)
    {y p : Space3} (hy : y ≠ 0) (hp : 1/2 ≤ ‖p‖) (hp' : ‖p‖ ≤ 2)
    {d : ℝ} (hd : 0 < d) {A : Phase → ℂ}
    (hA : ∀ v ∈ ball (0:Phase) d, A v =
      (ScalarModel.Stations.coneFrequency (B.D θ).g t (y+v.1) (p+v.2) : ℂ)) :
    A =ᶠ[𝓝 0] flightFrameWindowAt (flightFrameFrequency F χ (θ,t)) (y,p) := by
  have hNear : ∀ᶠ v : Phase in 𝓝 0, y+v.1 ≠ 0 :=
    (continuous_const.add continuous_fst).continuousAt.eventually_ne (by simpa using hy)
  have hBand : ∀ᶠ v : Phase in 𝓝 0, ‖v.2‖ < 1/4 :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hNear,hBand,ball_mem_nhds (0:Phase) hd] with v hv hb hd'
  obtain ⟨hψ,hH,hF⟩ := flight_frame_plane_slice B θ ht hv
  rw [hFlow,hLift] at hH hF
  rw [hA v hd',flightFrameWindowAt,flight_frame_window.2.2.2.2.2 p hp hp' v.2 hb.le,
    one_mul,hF]
  let ψ := (B.A θ).ψ (t,‖y+v.1‖)
  let u := F.flow (energyData c (B.z θ)) t
  let H := baseDensityValues c u (F.base.lift u) (y+v.1)
  have he : flightFrameRoot H = ψ := by
    have hm : H.metric = ψ^4 • (1:Mat3) := hH
    have hx : 0 < ψ := hψ
    rw [flightFrameRoot,hm,show ψ^4 = (ψ^2)^2 by ring]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hx.le]
  dsimp only [flightFrameFrequency]
  rw [← B.label θ hθ]
  change _ = flightFrameCone H (p+v.2)
  rw [flightFrameCone,he]

theorem flight_frame_frequency (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
      (∀ β ∈ closedBall center B.r, xNorm 6 (energyData c (B.z β)) < cap) →
      ∃ O : Set Param, IsOpen O ∧ O ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
        (∃ ρ > (0:ℝ), cthickening ρ (closedBall center B.r) ⊆ O) ∧
        FlightFrameDegree (O ×ˢ Ioo (-τ) τ) 1 (flightFrameFrequency F χ)
          (fun k => (‖k‖:ℂ)) := by
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (hpos.and (flight_frame_graph_cone (E := Time) F.base)).exists
  obtain ⟨cap,hcap,hStrip⟩ := flight_frame_open_strip F hτ hr
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hB
  obtain ⟨O,hO,hIn,hCover,hy,hcoords⟩ := hStrip B hB
  exact ⟨O,hO,hIn,hCover,h hy hcoords⟩

end QG.Scalar.Fields
