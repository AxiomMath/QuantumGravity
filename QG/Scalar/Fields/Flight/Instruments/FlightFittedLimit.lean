import QG.Scalar.Fields.Flight.Instruments.FlightSeedImage
import QG.Scalar.Measurements.Stations.StationFittedFaces
import QG.Scalar.Measurements.Stations.AngularModes.StationAzimuthReturn

/-! Strong continuity of the inverse tangent from the fitted Weyl return. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (mapValid)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem flight_fitted_limit {c : Constants} {x : Realized c} {w : Field x}
    {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p} {hτ : 0 < τ}
    (fit : StationFittedMarks w S B hτ) {F : Sectors x.H} (hF : x.F = F.fock c.hbar)
    {θ : ℕ → ↥(Metric.closedBall p B.r)} {β : ↥(Metric.closedBall p B.r)}
    (hθ : Tendsto θ atTop (𝓝 β)) {t : ℕ → ℝ} {s : ℝ} (ht : Tendsto t atTop (𝓝 s))
    (hd : ∀ n, t n ∈ Icc (-τ) τ) (hs : s ∈ Icc (-τ) τ) (a : Amp) (ha : Amplitude a) :
    Tendsto (fun n => ampLp ((S [(B.z (θ n).val,t n)]).inverse a)) atTop
      (𝓝 (ampLp ((S [(B.z β.val,s)]).inverse a))) := by
  have hValid (u : Param) (d : ℝ) := mapValid (S [(B.z u,d)]).continuous.2 ha
  apply flight_overlap_control F (fun n => hValid _ _) (hValid _ _)
  obtain ⟨_,_,_,_,_,hFit⟩ := fit (fun _ => {a})
    (fun _ => by simp only [Set.image_singleton]; exact isCompact_singleton)
    (by rintro _ f hf; rwa [mem_singleton_iff.mp hf])
  intro ε hε
  obtain ⟨l,hl,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hFit 0 {F.vac} isCompact_singleton ε hε)).exists
  have hCol := flight_seed_sequence w B hl hθ ht (fun _ => ha) ha tendsto_const_nhds F.vac
  have hFit' (u : ↥(Metric.closedBall p B.r)) (d : ℝ) (hd : d ∈ Icc (-τ) τ) :=
    (h (u,⟨d,hd⟩) a (mem_singleton a) F.vac (mem_singleton _)).1
  simp only [hF] at hFit'
  exact ⟨_,_,hCol,⟨_,hFit' β s hs⟩,fun n => ⟨_,hFit' (θ n) (t n) (hd n)⟩⟩

end QG.Scalar.Fields
