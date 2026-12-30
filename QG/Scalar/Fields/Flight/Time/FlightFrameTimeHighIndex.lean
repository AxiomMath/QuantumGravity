import QG.Scalar.Fields.Flight.Time.FlightFrameTimeUniformCurve
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRapid
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRayFamily
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHomogeneous

/-! All large time frequencies of the literal Cartesian moment.
The energy order depends on the cutoff and observation, and can
be chosen before constructing any of the ordered corrections. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint}

open Canonical.TangentBuffer

local notation "Sample" => Param × ℝ × ℝ × ℝ × Space3

theorem flight_frame_time_high_index (A : StationOpticalPair B (2*b) ε cap O Q)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : tsupport ψ ⊆ Ioo 0 T) (m : ℕ) :
    ∃ j : ℕ, ∃ C ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∀ w u : Label,
    ∀ r ∈ Icc 0 (2*b), ∀ i : Axis, ∀ a : Angle, ∀ k : ℤ,
      (1+|(k:ℝ)|)^m * ‖flightFrameTimeMoment e (B.z θ) (fun p => Q (θ,p))
        T ψ k w u r i a.val‖ ≤ C * (1 + xNorm j (energyData c w) + xNorm j (energyData c u)) := by
  let ι := ↥(closedBall center B.r) × ↥(Icc (0:ℝ) (2*b)) × Axis × Angle × ℤ
  let F (w u : Label) (j : ι) :=
    let k := j.2.2.2.2
    (1+|(k:ℝ)|)^m * ‖flightFrameTimeMoment e (B.z j.1.val) (fun p => Q (j.1.val,p))
      T ψ k w u j.2.1.val j.2.2.1 j.2.2.2.1.val‖
  have scale (r : ℝ) (hr : 0 < r) (w u : Label) (i : ι) :
      F (r • w) (r • u) i = r * F w u i := by
    dsimp only [F]
    rw [flight_frame_time_homogeneous,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,
      mul_left_comm]
  suffices bound : ∀ w u : ℝ → Label, SmoothFamily (fun t => energyData c (w t)) univ →
      SmoothFamily (fun t => energyData c (u t)) univ →
      ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 4, ∀ s ∈ Icc (0:ℝ) 4, ∀ i, F (w t) (u s) i ≤ C by
    obtain ⟨j,C,hC,h⟩ := flight_frame_time_uniform_curve c F scale bound
    exact ⟨j,C,hC,fun θ hθ w u r hr i a k => h w u (⟨θ,hθ⟩,⟨r,hr⟩,i,a,k)⟩
  intro w u hw hu
  let K : Set (Sample) := closedBall center B.r ×ˢ Icc 0 4 ×ˢ Icc 0 4 ×ˢ Icc 0 (2*b) ×ˢ sphere 0 1
  have hK : IsCompact K := (isCompact_closedBall ..).prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_sphere ..))))
  let R := fun (v : ℝ → Label) (d : Sample → ℝ) (i : Axis) (q : Sample × ℝ) =>
    flightFrameTimeRay e (B.z q.1.1) (fun p => Q (q.1.1,p)) (v (d q.1))
      q.1.2.2.2.1 q.2 i q.1.2.2.2.2
  have read {v : ℝ → Label} (hv : SmoothFamily (fun t => energyData c (v t)) univ)
      {d : Sample → ℝ} (hd : ContDiff ℝ ∞ d) (i : Axis)
      (q : Sample × ℝ) (hq : q ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ (R v d i) q := by
    let J := fun q : Sample × ℝ => ((q.1.1,d q.1),(q.2,q.1.2.2.2.1),q.1.2.2.2.2)
    have hJ : ContDiff ℝ ∞ J := (contDiff_fst.fst.prodMk (hd.comp contDiff_fst)).prodMk
      ((contDiff_snd.prodMk contDiff_fst.snd.snd.snd.fst).prodMk contDiff_fst.snd.snd.snd.snd)
    have ht : q.2 ∈ Icc 0 b := ⟨hq.2.1,hq.2.2.trans hT.2⟩
    exact (flight_frame_time_ray_family A E hLift hRadius hv hq.1.1 ht hq.1.2.2.2.1
      (d q.1) q.1.2.2.2.2 i).comp (f := J) q hJ.contDiffAt
  let d := fun q : Sample => q.2.1
  let d' := fun q : Sample => q.2.2.1
  let f (i : Axis) (q : Sample × ℝ) : ℂ :=
    ((R w d i q : ℂ) + Complex.I * (R u d' i q : ℂ)) * (ψ q.2 : ℂ)
  have hf (i) (q) (hq : q ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ (f i) q := by
    have cast := Complex.ofRealCLM.contDiff (n := ∞)
    exact ((cast.contDiffAt.comp q (read hw contDiff_snd.fst i q hq)).add
      (contDiffAt_const.mul (cast.contDiffAt.comp q (read hu contDiff_snd.snd.fst i q hq)))).mul
        ((cast.comp hψ).comp contDiff_snd).contDiffAt
  have supp (i) (q) (_ : q ∈ K) : tsupport (fun t => f i (q,t)) ⊆ Ioo 0 T := by
    refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans hs
    intro t ht
    refine subset_tsupport ψ ?_
    intro hz
    exact ht (by simp only [f,hz,Complex.ofReal_zero,mul_zero])
  choose C hC estimate using fun i => flight_frame_time_rapid hK hT.1 (f i) (hf i) (supp i) m
  refine ⟨∑ i, C i,?_⟩
  rintro t ht s hs ⟨⟨θ,hθ⟩,⟨r,hr⟩,i,a,k⟩
  exact (estimate i (θ,t,s,r,a.val) ⟨hθ,ht,hs,hr,a.property⟩ k).trans
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

end QG.Scalar.Fields
