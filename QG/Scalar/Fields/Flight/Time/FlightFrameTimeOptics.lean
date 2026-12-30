import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSight
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScreen

/-! The physical curve and its time velocity on the compact set of
marks, observation radii, directions and normalized momenta. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Width" => Matrix Axis Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}


local notation "View" => Param × ℝ × Space3 × Space3
local notation "Phase" => Space3 × Space3
local notation "Readout" => (Slots) →L[ℂ] ℂ
open Records


def flightFrameTimeViews (S : Set Param) (b : ℝ) : Set (View) :=
  S ×ˢ Icc 0 (2*b) ×ˢ sphere 0 1 ×ˢ (closedBall 0 2 ∩ {p | (1:ℝ)/2 ≤ ‖p‖})

def flightFrameTimeFocus (Q : Param × QuotientPoint → QuotientPoint)
    (u : View × ℝ) : Time × Phase :=
  let y := Q (u.1.1,u.2,u.1.2.1)
  ((u.1.1,y.1),y.2 • u.1.2.2.1,u.1.2.2.2)

def flightFrameTimeSpeed (Q : Param × QuotientPoint → QuotientPoint)
    (u : View × ℝ) : ℝ × Space3 :=
  let v := fderiv ℝ (fun z => Q (u.1.1,z)) (u.2,u.1.2.1) (1,0)
  (v.1,v.2 • u.1.2.2.1)

def flightFrameTimeGap (L : Time → Symbol) (Q : Param × QuotientPoint → QuotientPoint)
    (u : View × ℝ) : ℝ :=
  let z := flightFrameTimeFocus Q u
  let v := flightFrameTimeSpeed Q u
  v.1 * (L z.1 z.2.1 z.2.2).re - ⟪z.2.2,v.2⟫_ℝ

theorem FlightFrameTimeScreen.optics (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q) :
    let S := closedBall center B.r
    let K := flightFrameTimeViews S b
    let J := flightFrameTimeFocus Q
    let v := flightFrameTimeSpeed Q
    let gap := flightFrameTimeGap (flightFrameFrequency F χ) Q
    IsCompact K ∧ ∃ δ > (0:ℝ), ∃ R ≥ (0:ℝ), ∀ u ∈ K ×ˢ Icc 0 b,
      ContDiffAt ℝ ∞ J u ∧ ContDiffAt ℝ ∞ v u ∧ ContDiffAt ℝ ∞ gap u ∧
      (J u).1 ∈ S ×ˢ Icc (-(τ/2)) (τ/2) ∧
      HasDerivAt (fun t => (J (u.1,t)).1.2) (v u).1 u.2 ∧
      HasDerivAt (fun t => (J (u.1,t)).2.1) (v u).2 u.2 ∧
      |(v u).1| ≤ R ∧ δ ≤ gap u := by
  intro S K J v gap
  obtain ⟨hI,hSub,hF,_,_,_,⟨δ,hδ,margin⟩,_⟩ := h
  have hK : IsCompact K := (isCompact_closedBall ..).prod (isCompact_Icc.prod
    ((isCompact_sphere ..).prod ((isCompact_closedBall ..).inter_right
      (isClosed_le continuous_const continuous_norm))))
  let D := K ×ˢ Icc (0:ℝ) b
  let t := fun u : View × ℝ => (u.1.1,u.2,u.1.2.1)
  let V := fun q : Param × QuotientPoint => fderiv ℝ (fun z => Q (q.1,z)) q.2 (1,0)
  have ht : ContDiff ℝ ∞ t := by unfold t; fun_prop
  have smooth (u) (hu : u ∈ D) : ContDiffAt ℝ ∞ J u ∧ ContDiffAt ℝ ∞ v u ∧
      HasDerivAt (fun s => (J (u.1,s)).1.2) (v u).1 u.2 ∧
      HasDerivAt (fun s => (J (u.1,s)).2.1) (v u).2 u.2 := by
    obtain ⟨hQ,hv,dt,dy⟩ := flight_frame_time_sight A hu.1.1 hu.2 hu.1.2.1 u.1.2.2.1
    have hq : ContDiffAt ℝ ∞ (fun w => Q (t w)) u := hQ.comp u ht.contDiffAt
    have hh : ContDiffAt ℝ ∞ V (t u) := hv
    have hd : ContDiffAt ℝ ∞ (fun w => V (t w)) u := hh.comp u ht.contDiffAt
    exact ⟨(contDiffAt_fst.fst.prodMk hq.fst).prodMk
      ((hq.snd.smul contDiffAt_fst.snd.snd.fst).prodMk contDiffAt_fst.snd.snd.snd),
      hd.fst.prodMk (hd.snd.smul contDiffAt_fst.snd.snd.fst),dt,dy⟩
  have speed : ContinuousOn (fun u => (v u).1) D :=
    fun u hu => (smooth u hu).2.1.fst.continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn speed
  refine ⟨hK,δ,hδ,max R 0,le_max_right ..,?_⟩
  intro u hu
  obtain ⟨hJ,hv,dt,dy⟩ := smooth u hu
  have ha : ‖u.1.2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hu.1.2.2.1
  have hp : 1/2 ≤ ‖u.1.2.2.2‖ := hu.1.2.2.2.2
  have hp' : ‖u.1.2.2.2‖ ≤ 2 := mem_closedBall_zero_iff.mp hu.1.2.2.2.1
  obtain ⟨hdate,_,_,hgap⟩ := margin u.1.1 hu.1.1 u.2 hu.2 u.1.2.1 hu.1.2.1
  have hdate' : |(J u).1.2| < τ/4 := hdate
  have hTime : (J u).1 ∈ I := hSub ⟨hu.1.1,abs_lt.mp (by linarith only [hdate',hτ])⟩
  have hpos : (J u).2.2 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hp)
  have hOpen : IsOpen (I ×ˢ (univ : Set Space3) ×ˢ ({0}ᶜ : Set Space3)) :=
    hI.prod (isOpen_univ.prod isClosed_singleton.isOpen_compl)
  have hFreq : ContDiffAt ℝ ∞
      (fun w => flightFrameFrequency F χ (J w).1 (J w).2.1 (J w).2.2) u :=
    (hF.sep.smooth.1.contDiffAt (hOpen.mem_nhds (x := J u) ⟨hTime,mem_univ _,hpos⟩)).comp u hJ
  refine ⟨hJ,hv,(hv.fst.mul (Complex.reCLM.contDiff.contDiffAt.comp u hFreq)).sub
    (hJ.snd.snd.inner ℝ hv.snd),⟨hu.1.1,abs_le.mp (by linarith only [hdate',hτ])⟩,
    dt,dy,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hR u hu).trans (le_max_left ..)
  · dsimp only [gap,flightFrameTimeGap,flightFrameTimeFocus,flightFrameTimeSpeed]
    rw [real_inner_smul_right,real_inner_comm]
    exact hgap _ ha _ hp hp'

end QG.Scalar.Fields
