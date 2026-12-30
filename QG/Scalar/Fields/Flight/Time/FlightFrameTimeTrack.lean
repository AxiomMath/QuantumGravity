import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOptics
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRate

/-! The spatial track and positive physical time speed on the outer optical rectangle. -/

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

def flightFrameTimePlaces (S : Set Param) (b : ℝ) : Set (Place) :=
  S ×ˢ Icc 0 (2*b) ×ˢ sphere 0 1

def flightFrameTimeTrack (Q : Param × QuotientPoint → QuotientPoint)
    (u : Place × ℝ) : ℝ × Space3 :=
  let y := Q (u.1.1,u.2,u.1.2.1)
  (y.1,y.2 • u.1.2.2)

def flightFrameTimeVelocity (Q : Param × QuotientPoint → QuotientPoint)
    (u : Place × ℝ) : ℝ × Space3 :=
  let v := fderiv ℝ (fun z => Q (u.1.1,z)) (u.2,u.1.2.1) (1,0)
  (v.1,v.2 • u.1.2.2)

theorem FlightFrameTimeScreen.track (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) :
    let K := flightFrameTimePlaces (closedBall center B.r) b
    let J := flightFrameTimeTrack Q
    let v := flightFrameTimeVelocity Q
    IsCompact K ∧ ∀ u ∈ K ×ˢ Icc 0 T,
      ContDiffAt ℝ ∞ J u ∧ ContDiffAt ℝ ∞ v u ∧
        HasDerivAt (fun t => J (u.1,t)) (v u) u.2 ∧ 0 < (v u).1 ∧
        |(J u).1| < τ/4 ∧ (u.1.1,(J u).1) ∈ closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2) := by
  intro K J v
  obtain ⟨_,_,_,_,_,_,⟨δ,hδ,margin⟩,_⟩ := h
  refine ⟨(isCompact_closedBall ..).prod (isCompact_Icc.prod (isCompact_sphere ..)),?_⟩
  intro u hu
  have ht : u.2 ∈ Icc 0 b := ⟨hu.2.1,hu.2.2.trans hT.2⟩
  obtain ⟨hQ,hV,dt,dy⟩ := flight_frame_time_sight A hu.1.1 ht hu.1.2.1 u.1.2.2
  obtain ⟨ht₀,_,hs,_⟩ := margin u.1.1 hu.1.1 u.2 ht u.1.2.1 hu.1.2.1
  let r (w : Place × ℝ) := (w.1.1,w.2,w.1.2.1)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  let d (w : Param × QuotientPoint) := fderiv ℝ (fun z => Q (w.1,z)) w.2 (1,0)
  have hq : ContDiffAt ℝ ∞ (fun w => Q (r w)) u := hQ.comp u hr.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun w => d (r w)) u :=
    (show ContDiffAt ℝ ∞ d (r u) from hV).comp u hr.contDiffAt
  have hj : |(J u).1| < τ/4 := ht₀
  exact ⟨hq.fst.prodMk (hq.snd.smul contDiffAt_fst.snd.snd),
    hd.fst.prodMk (hd.snd.smul contDiffAt_fst.snd.snd),dt.prodMk dy,hδ.trans_le hs,
    hj,hu.1.1,abs_le.mp (hj.le.trans (by linarith only [hτ]))⟩

theorem FlightFrameTimeRate.drop_covector {Ξ : Type*} {q : Ξ → Place} {a : Ξ → Space3}
    {S : Set Param} {l : Ξ → ℝ} {T : ℝ} {u : Ξ → ℝ → ℂ}
    (h : FlightFrameTimeRate (flightFrameTimeViews S b)
      (fun x => ((q x).1,(q x).2.1,(q x).2.2,a x)) l T m u) :
    FlightFrameTimeRate (flightFrameTimePlaces S b) q l T m u := by
  refine ⟨h.1,?_⟩
  intro f hf hs
  let r (p : View × ℝ) := ((p.1.1,p.1.2.1,p.1.2.2.1),p.2)
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  exact h.2 (fun p => f (r p))
    (fun p hp => (hf (r p) ⟨⟨hp.1.1,hp.1.2.1,hp.1.2.2.1⟩,hp.2⟩).comp p hr.contDiffAt)
    (fun p hp => hs (p.1,p.2.1,p.2.2.1) ⟨hp.1,hp.2.1,hp.2.2.1⟩)

end QG.Scalar.Fields
