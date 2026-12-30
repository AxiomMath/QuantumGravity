import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighInverse
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighWeight
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighLabels
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScreen

/-! On both polarizations of the incident unit ball one sequence
recovers the ordered inverse simultaneously in all energy norms. -/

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


open private energy_weight from QG.Scalar.Measurements.Area.Traces.Approx
open private frame_point_smul from QG.Scalar.Fields.Flight.Corrections.FlightFrameCorrection

theorem FlightFrameTimeScreen.strong (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    ∃ C : ℕ → ℝ, (∀ j, 1 ≤ C j) ∧ ∀ θ ∈ closedBall center B.r,
      ∀ {s : ℝ}, 2 ≤ s → ∀ {a : Space3}, ‖a‖ = 1 →
      ∀ {z : Amp} (hz : Amplitude z), normAmp z = 1 → tsupport z ⊆ ball (s^2 • a) 10 →
      let y := amplitudePoint hz
      ∀ u ∈ ({y,Complex.I • y} : Set amplitudeSpace),
      let f := frameRep (W θ 0 u).val
      SmoothEnergy f ∧
      ∃ w : ℕ → Label, (∀ i, Annular (amplitude c.hbar (w i))) ∧
        Tendsto (fun i => amplitudePoint (amplitude_valid c.quantum (w i))) atTop (𝓝 (W θ 0 u)) ∧
        ∀ j : ℕ, Tendsto (fun i => xNorm j (energyData c (w i) - toEnergy c f)) atTop (𝓝 0) ∧
          ∀ᶠ i in atTop, xNorm j (energyData c (w i)) ≤ C j * (1+s^2)^(j+1) := by
  intro W
  obtain ⟨hI,hsub,_,_,hp,⟨P,hg⟩,_⟩ := h
  let K := closedBall center B.r ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := (isCompact_closedBall ..).prod isCompact_singleton
  have hKI : K ⊆ I := fun q hq => hsub ⟨hq.1,by
    rw [mem_singleton_iff.mp hq.2]
    exact ⟨neg_lt_zero.mpr hτ,hτ⟩⟩
  choose A hA bound using flight_frame_time_high_inverse hI hK hKI hp hg
  choose D hD packet lift using flight_frame_time_high_weight
  let L := fun j => D j * (A j * D j)
  let C := fun j => 1 + Real.sqrt c.hbar * L (j+1)
  have hD₀ (j) : 0 ≤ D j := zero_le_one.trans (hD j)
  have hL (j) : 0 ≤ L j := mul_nonneg (hD₀ j) (mul_nonneg (hA j) (hD₀ j))
  refine ⟨C,fun j => le_add_of_nonneg_right
    (mul_nonneg (Real.sqrt_nonneg _) (hL (j+1))),?_⟩
  intro θ hθ s hs a ha z hz hn hsupp y u hu f
  obtain ⟨v,hv,hm,he⟩ : ∃ (v : Amp) (hv : Amplitude v),
      v ∈ ({z,Complex.I • z} : Set Amp) ∧ amplitudePoint hv = u := by
    rcases mem_insert_iff.mp hu with hu|hu
    · exact ⟨z,hz,mem_insert ..,hu.symm⟩
    · exact ⟨Complex.I • z,amplitude_smul _ hz,mem_insert_of_mem _ (mem_singleton _),
        (frame_point_smul _ hz).trans (mem_singleton_iff.mp hu).symm⟩
  obtain ⟨hf,ef⟩ := flight_frame_rep (W θ 0 u)
  have prices (j : ℕ) : X j f ∧ xNorm j f ≤ L j * (1+s^2)^j := by
    obtain ⟨hw,bw⟩ := packet j hs ha hz hn hsupp v hm
    obtain ⟨hw',bw'⟩ := bound j (θ,0) ⟨hθ,mem_singleton _⟩ hv hf (by rw [he]; exact ef) hw
    obtain ⟨hx,bx⟩ := lift j hw'
    refine ⟨hx,bx.trans ((mul_le_mul_of_nonneg_left (bw'.trans
      (mul_le_mul_of_nonneg_left bw (hA j))) (hD₀ j)).trans_eq ?_)⟩
    simp only [L,mul_assoc]
  have smooth : SmoothEnergy f := fun j => (prices j).1
  obtain ⟨w,hw,ha',rest⟩ := flight_frame_time_high_labels c hf smooth
  rw [ef] at ha'
  refine ⟨smooth,w,hw,ha',fun j => ⟨rest j,?_⟩⟩
  filter_upwards [(rest j).eventually (gt_mem_nhds zero_lt_one)] with i hi
  obtain ⟨hx,bx⟩ := energy_weight c (smooth (j+1))
  have hsum := xNorm_add_le (x_sub (CarrierLabels.smoothLabels c (w i) j) hx) hx
  rw [sub_add_cancel] at hsum
  have one : 1 ≤ (1+s^2)^(j+1) := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg s))
  refine hsum.trans ((add_le_add ((le_of_lt hi).trans one)
    (bx.trans (mul_le_mul_of_nonneg_left (prices (j+1)).2 (Real.sqrt_nonneg _)))).trans_eq ?_)
  simp only [C,L,add_mul,one_mul,mul_assoc]

end QG.Scalar.Fields
