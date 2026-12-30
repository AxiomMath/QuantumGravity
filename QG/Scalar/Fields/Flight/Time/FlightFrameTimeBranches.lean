import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTravel
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEntrance

/-! One pair of labels simultaneously tests all observations. The
reflected pairing is small. In the direct pairing the exact leading
term is the incident inner product at the foot of the backward ray. -/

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

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {χ : Test} {F : EinsteinFlow c}
  {n N : ℕ} {I : Set (Time)} {p : Time → Function3}
  {P : Fin n → Time → Space3 → Space3 → Mat}
  {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (N+1) → Time → Symbol}
  {V : In} {U : Out} {θ : Param}

variable {x : Amp} {W : ℝ → FrameOp} {D σ : ℝ} {m M : ℕ}
  {s L l : ℝ} {u : ℝ → Slots}

private theorem time_branches {a b z : ℂ} {K : ℝ}
    (ha : ‖a + Complex.I*z‖ ≤ K) (hb : ‖b + z‖ ≤ K) :
    ‖a - Complex.I*b‖ ≤ 2*K ∧ ‖a + Complex.I*b + 2*Complex.I*z‖ ≤ 2*K := by
  have hi : ‖Complex.I * (b + z)‖ ≤ K := by rwa [norm_mul,Complex.norm_I,one_mul]
  rw [two_mul K]
  constructor
  · rw [show a - Complex.I*b = (a + Complex.I*z) - Complex.I * (b + z) by ring]
    exact (norm_sub_le _ _).trans (add_le_add ha hi)
  · rw [show a + Complex.I*b + 2*Complex.I*z = (a + Complex.I*z) + Complex.I * (b + z) by ring]
    exact (norm_add_le _ _).trans (add_le_add ha hi)

private theorem time_phase (h : FlightFrameTimeFlow F χ x V W G θ σ D m M)
    (hσ : 0 ≤ σ) (hD : 1 ≤ D) (hW : ‖W 0‖ ≤ D)
    (hi : ∀ v, SmoothEnergy v → F.tangent x v 0 =ᵐ[volume] v)
    (hw : ∀ u v, (⟪W 0 u,W 0 v⟫_ℂ).im = (⟪u,v⟫_ℂ).im)
    {z : amplitudeSpace} (hz : ‖z‖ = 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ {w : Label}, ‖ampLp (amplitude c.hbar w) - (W 0 z).val‖ ≤ η →
      normAmp (toAmp c (energyData c w)) ≤ 2*D ∧
      ∀ {s l L : ℝ}, |s| ≤ σ → 2 ≤ l → 0 ≤ L →
      ∀ {u}, FlightFrameTimePath F χ G θ s L l m M u →
        let Z := flightFrameTimeTest F x (energyData c w) (flightFrameTimeCut c l) V W
        ‖Z s (u 0) + Complex.I * ⟪z,V (u (-s))⟫_ℂ‖ ≤
          2 * D * L * (η * ‖V‖ + D * (1+2*σ) * (l⁻¹)^m) := by
  intro w near
  obtain ⟨core,size,compare⟩ := h.entrance hσ hi hw near
  have hZ : ‖W 0 z‖ ≤ D := (W 0).le_opNorm z |>.trans (by rwa [hz,mul_one])
  have hb : normAmp (toAmp c (energyData c w)) ≤ 2*D := by
    linarith only [size,hZ,hD,hη']
  refine ⟨hb,?_⟩
  intro s l L hs hl hL u path Z
  obtain ⟨k,hk,hk',hu,_⟩ := path _ right_mem_uIcc
  have hU : ‖u (-s)‖ ≤ L := (pi_norm_le_iff_of_nonneg hL).mpr fun i => (hu i).norm
  have hV : ‖V (u (-s))‖ ≤ ‖V‖ * L :=
    (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
  have hL' : 0 ≤ l := by linarith only [hl]
  have hD' : 0 ≤ D := zero_le_one.trans hD
  have hA : 0 ≤ normAmp (toAmp c (energyData c w)) := by
    rw [← ampLp_norm core.2]
    exact norm_nonneg _
  calc
    _ ≤ ‖Z s (u 0) - Z 0 (u (-s))‖ +
        ‖Z 0 (u (-s)) + Complex.I * ⟪z,V (u (-s))⟫_ℂ‖ := by
      simpa only [← add_assoc,sub_add_cancel] using norm_add_le (Z s (u 0) - Z 0 (u (-s)))
        (Z 0 (u (-s)) + Complex.I * ⟪z,V (u (-s))⟫_ℂ)
    _ ≤ 2 * (D * (2*D) * L * (l⁻¹)^m) * σ +
        2 * (η * (D * (‖V‖ * L)) + D * (D*L*(l⁻¹)^m)) := by
      apply add_le_add
      · exact (h.travel hs hl hL path core).trans (by gcongr)
      · exact (compare hl k hk hk' hL _ hu).trans (by gcongr)
    _ = _ := by ring

theorem FlightFrameTimeFlow.branches
    (h : FlightFrameTimeFlow F χ x V W G θ σ D m M)
    (hσ : 0 ≤ σ) (hD : 1 ≤ D) (hW : ‖W 0‖ ≤ D)
    (hi : ∀ v, SmoothEnergy v → F.tangent x v 0 =ᵐ[volume] v)
    (hw : ∀ u v, (⟪W 0 u,W 0 v⟫_ℂ).im = (⟪u,v⟫_ℂ).im)
    {z : amplitudeSpace} (hz : ‖z‖ = 1) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ {w w' : Label},
      ‖ampLp (amplitude c.hbar w) - (W 0 z).val‖ ≤ η →
      ‖ampLp (amplitude c.hbar w') - (W 0 (Complex.I • z)).val‖ ≤ η →
      normAmp (toAmp c (energyData c w)) ≤ 2*D ∧ normAmp (toAmp c (energyData c w')) ≤ 2*D ∧
      ∀ {s l L : ℝ}, |s| ≤ σ → 2 ≤ l → 0 ≤ L →
      ∀ {u}, FlightFrameTimePath F χ G θ s L l m M u →
        let Z := fun a => flightFrameTimeTest F x (energyData c a) (flightFrameTimeCut c l) V W s (u 0)
        let E := 4 * D * L * (η * ‖V‖ + D * (1+2*σ) * (l⁻¹)^m)
        ‖Z w - Complex.I * Z w'‖ ≤ E ∧
          ‖Z w + Complex.I * Z w' + 2*Complex.I * ⟪z,V (u (-s))⟫_ℂ‖ ≤ E := by
  have hz' : ‖Complex.I • z‖ = 1 := by rw [norm_smul,Complex.norm_I,hz,one_mul]
  intro w w' near near'
  obtain ⟨size,h₀⟩ := time_phase h hσ hD hW hi hw hz hη hη' near
  obtain ⟨size',h₁⟩ := time_phase h hσ hD hW hi hw hz' hη hη' near'
  refine ⟨size,size',?_⟩
  intro s l L hs hl hL u path Z E
  have h₁' := h₁ hs hl hL path
  rw [inner_smul_left (𝕜 := ℂ) z (V (u (-s))) Complex.I,Complex.conj_I,← mul_assoc,
    mul_neg,Complex.I_mul_I,neg_neg,one_mul] at h₁'
  have result := time_branches (h₀ hs hl hL path) h₁'
  rw [show 2 * (2 * D * L * (η * ‖V‖ + D * (1+2*σ) * (l⁻¹)^m)) = E by dsimp only [E]; ring]
    at result
  exact result

end QG.Scalar.Fields
