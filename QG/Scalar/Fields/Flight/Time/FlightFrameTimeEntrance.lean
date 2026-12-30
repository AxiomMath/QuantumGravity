import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFlow
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMatch

/-! Match an arbitrary incident screen vector by a literal label
through the selected inverse. One label works for every test packet. -/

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
set_option maxHeartbeats 3600000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace
open private amplitude_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
  {n N : ℕ} {I : Set (Time)} {p : Time → Function3}
  {P : Fin n → Time → Space3 → Space3 → Mat}
  {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (N+1) → Time → Symbol}
  {V : In} {U : Out} {θ : Param}

variable {x : Amp} {W : ℝ → FrameOp} {D σ : ℝ} {m M : ℕ}

theorem FlightFrameTimeFlow.entrance
    (h : FlightFrameTimeFlow F χ x V W G θ σ D m M) (hσ : 0 ≤ σ)
    (hi : ∀ v, SmoothEnergy v → F.tangent x v 0 =ᵐ[volume] v)
    (hw : ∀ u v, (⟪W 0 u,W 0 v⟫_ℂ).im = (⟪u,v⟫_ℂ).im)
    {z : amplitudeSpace} {w : Label} {η : ℝ}
    (hnear : ‖ampLp (amplitude c.hbar w) - (W 0 z).val‖ ≤ η) :
    AmpCore c (energyData c w) ∧ normAmp (toAmp c (energyData c w)) ≤ η + ‖W 0 z‖ ∧
      ∀ {l : ℝ}, 2 ≤ l → ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
      ∀ {L : ℝ}, 0 ≤ L → ∀ u : Slots, (∀ i, FlightFrameMoment l k M (u i) L) →
        let Z := flightFrameTimeTest F x (energyData c w) (flightFrameTimeCut c l) V W
        ‖Z 0 u + Complex.I * ⟪z,V u⟫_ℂ‖ ≤
          2 * (η * (‖W 0‖ * ‖V u‖) + ‖W 0 z‖ * (D*L*(l⁻¹)^m)) := by
  have ha := amplitude_valid c.quantum w
  have hv : AmpCore c (energyData c w) := ⟨CarrierLabels.smoothLabels c w,energy_toAmp c w⟩
  have hEq := ampLp_congr hv.2 ha (energy_toAmp_ae c w)
  refine ⟨hv,?_,?_⟩
  · rw [← ampLp_norm hv.2,hEq]
    exact (norm_le_norm_sub_add _ (W 0 z).val).trans (add_le_add hnear le_rfl)
  intro l hl k hk hk' L hL u hu Z
  let v := ampLp (toAmp c (F.tangent x (energyData c w) 0))
  have heq : toAmp c (F.tangent x (energyData c w) 0) =ᵐ[volume] toAmp c (energyData c w) :=
    (hi _ hv.1).mono fun k hk => by simp only [toAmp,weightedAmp,hk]
  have hv' : v = ampLp (amplitude c.hbar w) := by
    exact (ampLp_congr (amplitude_ae hv.2 heq.symm) hv.2 heq).trans hEq
  have hb := ((h 0 (by rwa [abs_zero]) hl).2 k hk hk' hL).1
  have hu' (i) : FlightFrameMoment l k M ((Complex.I • u) i) L := by
    simpa only [Pi.smul_apply,Complex.norm_I,one_mul] using (hu i).smul Complex.I
  have huI := hb _ hu'
  rw [map_smul] at huI
  have hbound : ‖v - (W 0 z).val‖ ≤ η := by rwa [hv']
  have hMatch := flight_frame_time_match hw (flight_frame_time_cut c l).1
    hbound (hb _ hu) huI
  change ‖(((⟪v,flightFrameTimeCut c l (W 0 (V u))⟫_ℂ).im : ℂ) -
    Complex.I * ((⟪v,flightFrameTimeCut c l (W 0 (V (Complex.I • u)))⟫_ℂ).im : ℂ)) + _‖ ≤ _
  rw [map_smul]
  exact hMatch

end QG.Scalar.Fields
