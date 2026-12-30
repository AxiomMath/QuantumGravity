import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetPhysical
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeVectorRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTrack
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeProfiles

/-! The Cartesian field requires one physical time derivative.
A single factor 1+|k| pays for this on the positive-speed track. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false


variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Poly" => MvPolynomial Axis ℂ

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}


local notation "View" => Param × ℝ × Space3 × Space3
open Records


local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Place" => Param × ℝ × Space3

theorem FlightFrameTimeScreen.field_rate (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    {T : ℝ} (hT : T ∈ Ioc 0 b) (j : ℕ)
    {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ) (w u : Ξ → Label)
    (hs : ∀ x, 1 ≤ s x) :
    let K := flightFrameTimePlaces (closedBall center B.r) b
    (∀ x, q x ∈ K) →
    let J := flightFrameTimeTrack Q
    let φ := fun x (t : ℝ) => (fourier (k x) (t : AddCircle T) : ℂ)
    let H := fun (i : Index) (a : Axis) x (r : ℝ × Space3) =>
      (flightFrameTimeMetric e (B.z (q x).1) (w x) r i a.succ : ℂ) +
        Complex.I * (flightFrameTimeMetric e (B.z (q x).1) (u x) r i a.succ : ℂ)
    (∀ i a, FlightFrameTimeJetRate K q s T j (fun p => (J p).2) φ
      (fun x t r => H i a x ((J (q x,t)).1,r))) →
    ∀ i : Axis, FlightFrameTimeRate K q s T j (fun x t =>
      let O := Q ((q x).1,t,(q x).2.1)
      let Z := fun f => (flightFrameTimeField e (B.z (q x).1) (f x) O i (q x).2.2 : ℂ)
      (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹) * ((fourier (k x) (t : AddCircle T) : ℂ) *
        (Z w + Complex.I * Z u))) := by
  intro K hq J φ H hJet a
  let P := fun p : Place × ℝ => Q (p.1.1,p.2,p.1.2.1)
  let d := fun p : Place × ℝ => p.1.2.2
  let C := fun p : Place × ℝ => flightFrameTimeCoefficients e (B.z p.1.1) (P p)
  let W := fun (f : Ξ → Label) x => flightFrameTimeMetric e (B.z (q x).1) (f x)
  let U := flightFrameTimeVelocity Q
  obtain ⟨hK,track⟩ := h.track hτ A hT
  have hTime (p) (hp : p ∈ K ×ˢ Icc 0 T) : (P p).1 ∈ Ioo (-τ) τ :=
    abs_lt.mp (((track p hp).2.2.2.2.1).trans (by linarith only [hτ]))
  have hCoeff (p) (hp : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ C p := by
    have hQ := (flight_frame_time_sight A hp.1.1 ⟨hp.2.1,hp.2.2.trans hT.2⟩
      hp.1.2.1 (d p)).1
    have hP : ContDiffAt ℝ ∞ P p := hQ.comp (f := fun p : Place × ℝ => (p.1.1,p.2,p.1.2.1))
      p (contDiffAt_fst.fst.prodMk (contDiffAt_snd.prodMk contDiffAt_fst.snd.fst))
    exact (flight_frame_time_profiles B F.base hLift hRadius hp.1.1 (p := P p)
      (hTime p hp)).comp p (contDiffAt_fst.fst.prodMk hP)
  have hd (p) (_ : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ d p := contDiffAt_fst.snd.snd
  have smooth (f : Ξ → Label) (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) (i : Index) :
      ContDiffAt ℝ ∞ (fun p => W f x p i a.succ) (J (q x,t)) := by
    have hs := stationMomentum_ward (B.D (q x).1) F.base hLift hRadius (f x) i a.succ
    rw [B.slab] at hs
    exact hs.contDiffAt ((isOpen_Ioo.preimage continuous_fst).mem_nhds
      (hTime (q x,t) ⟨hq x,ht⟩))
  have hPhys (i : Axis) := FlightFrameTimeJetRate.physical hK hq hT.1 hs k (J := J) (V := U)
    (fun p hp => (track p hp).1) (fun p hp => (track p hp).2.1)
    (fun p hp => (track p hp).2.2.2.1) (fun x t ht => (track (q x,t) ⟨hq x,ht⟩).2.2.1)
    (H i.succ a) (fun x t ht => (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (smooth w x t ht i.succ)).add (contDiffAt_const.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (smooth u x t ht i.succ))))
    (hJet i.succ a)
  exact flight_frame_time_vector_rate hq hT.1 hs k (p := P) hd hCoeff (W w) (W u) a
    (fun x t ht i => (smooth w x t ht i).differentiableAt (by simp))
    (fun x t ht i => (smooth u x t ht i).differentiableAt (by simp))
    (fun i => (hJet i a).2.1) hPhys ((hJet 0 a).2.2 d hd)

end QG.Scalar.Fields
