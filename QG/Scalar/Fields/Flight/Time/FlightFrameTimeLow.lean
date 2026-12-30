import QG.Scalar.Fields.Flight.Time.FlightFrameTimeAdjointBound
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDualBound
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDecay
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGrowth
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeReverse
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeIncident
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFlow

/-! Arbitrary incident decay on low spatial frequencies, for both
quadratures of the physical tangent on the same signed prior. -/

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
set_option maxHeartbeats 1200000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)

variable {c : Constants} {τ : ℝ} {U : Out} {V : In}

def FlightFrameTimeLow (F : EinsteinFlow c) (x : Amp) (τ : ℝ)
    (W : FrameOp) (m : ℕ) (C : ℝ) : Prop :=
  ∀ {s : ℝ}, 2 ≤ s → ∀ {d : Space3}, ‖d‖ = 1 →
    ∀ {z : Amp} (hz : Amplitude z), normAmp z = 1 → tsupport z ⊆ ball (s^2 • d) 10 →
    let y := amplitudePoint hz
    ∀ v ∈ ({y,Complex.I • y} : Set amplitudeSpace), ∀ {w : Label} {η : ℝ},
      ‖ampLp (amplitude c.hbar w) - (W v).val‖ ≤ η →
      ∀ t, |t| ≤ τ/4 →
      let u := F.tangent x (energyData c w) t
      AmpCore c u ∧ normAmp (weightedAmp (toAmp c u) (fun k => (bracket k)⁻¹ ^ (m+1))) ≤
        C * (η + (s⁻¹)^(2*m))

theorem flight_frame_time_low (F : EinsteinFlow c) (hτ : 0 < τ)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hVU : ∀ u, V (U u) = u) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
      (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
      ∀ {σ : ℝ}, 0 ≤ σ → ∀ W : Param → ℝ → FrameOp,
      (∀ i, FlightFramePacket (closedBall center B.r ×ˢ Icc (-σ) σ)
        (fun t _ u => U (W t.1 t.2 (V u)) i)) →
      ∀ m : ℕ, ∃ C ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r,
        FlightFrameTimeLow F (energyData c (B.z θ)) τ (W θ 0) m C := by
  obtain ⟨a,ha,K,hK,reverse⟩ := flight_frame_time_reverse F hτ
  obtain ⟨b,hb,growth⟩ := flight_frame_time_growth F hτ
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro x e χ hχ b center B small σ hσ W packet m
  obtain ⟨D,hD,hGrowth⟩ := growth B
    (fun θ hθ => (small θ hθ).trans_le (min_le_right ..)) m
  obtain ⟨A,hA,dual⟩ := flight_frame_time_dual_bound c m
  obtain ⟨N,R,hR,decay⟩ := flight_frame_time_decay hU hVU
    (E := Param × ℝ) (v := fun t u => W t.1 t.2 (V u)) packet m
  let L := 6^N * ‖U‖
  let J := A * (K + D * Real.sqrt c.hbar)
  have hK₀ := zero_le_one.trans hK
  have hD₀ := zero_le_one.trans hD
  have hA₀ := zero_le_one.trans hA
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨K + J * (R*L),by positivity,?_⟩
  intro θ hθ s hs d hd z hz hn hsupp y v hv w η near t ht u
  have hsmall := (small θ hθ).le.trans (min_le_left ..)
  obtain ⟨op,back,pair⟩ := reverse (CarrierLabels.smoothLabels c (B.z θ)) hsmall
    (t := t) (by linarith only [ht,hτ])
  have hw : AmpCore c (energyData c w) := ⟨CarrierLabels.smoothLabels c w,energy_toAmp c w⟩
  refine ⟨op.maps _ hw,?_⟩
  have hSlot := (flight_frame_time_incident hU hs hd hz hn hsupp v hv).2.1 N
  have initial := decay (u := U v) (θ,0) ⟨hθ,neg_nonpos.mpr hσ,hσ⟩ hs d
    (by rw [hd]; norm_num) (by rw [hd]; norm_num) hL hSlot
  rw [hVU] at initial
  obtain ⟨hf,he⟩ := flight_frame_rep (W θ 0 v)
  have hnw : ‖ampLp (toAmp c (energyData c w)) - ampLp (frameRep (W θ 0 v).val)‖ ≤ η := by
    rw [ampLp_congr hw.2 (amplitude_valid c.quantum w) (energy_toAmp_ae c w),
      show ampLp (frameRep (W θ 0 v).val) = (W θ 0 v).val from congrArg Subtype.val he]
    exact near
  refine (flight_frame_time_adjoint_bound hK hD hA op back pair
    (fun v hv => (hGrowth θ hθ t ht v hv).2) dual hw hf hnw).trans ?_
  have hη := (norm_nonneg _).trans near
  have hs₀ : 0 ≤ s := by linarith only [hs]
  have hinv : 0 ≤ (s⁻¹)^(2*m) := by positivity
  calc
    _ ≤ K*η + J * (R*L*(s⁻¹)^(2*m)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left initial hJ)
    _ ≤ K*(η+(s⁻¹)^(2*m)) + J * (R*L*(η+(s⁻¹)^(2*m))) := by
      have h₁ : η ≤ η+(s⁻¹)^(2*m) := le_add_of_nonneg_right hinv
      have h₂ : (s⁻¹)^(2*m) ≤ η+(s⁻¹)^(2*m) := le_add_of_nonneg_left hη
      gcongr
    _ = _ := by ring

end QG.Scalar.Fields
