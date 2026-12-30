import QG.Scalar.Laboratory.Communication.Controllers.OperatingTable
import QG.Scalar.Laboratory.Communication.Offers.TrajectoryRows

/-! The normalized ordinary gate evolution and the physical pulse window
on the same installed circle and spare frame. -/

noncomputable section

open Set

namespace QG.Scalar.Measurements.Laboratory.OperatingTable

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply AlignedReset
open ScalarModel.Lab (Program pilotShift window)
open PresetTable (PilotTrajectoryControl)
open private derivative_carry from QG.Scalar.Laboratory.Communication.Offers.PresetScale
open private carry_norm from QG.Scalar.Laboratory.Communication.Offers.ScaledCircle

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {k m j : ℕ}
  {E₀ : Equipment w₀ 1 (linkCount k)} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ (tolerance k) M ρ κ δ}
  {E : Equipment w (physicalS j) (linkCount k)} {U : StockBand E.modes j (tolerance k)}
  {K : UnitController E₀ install₀ F₀ P R η U.r}
  {encoding : ℕ ≃ Occupations (StageIndex (linkCount k)) m U.r}
  (T : OperatingTable E U K encoding)

local notation "S" => physicalS j
local notation "install" => (fun z : Program => T.state (Sum.inl z))
local notation "stage" => linkCount k

/-- On the existing circle of a placed preset, the normalized gate path
and physical pulse window follow from its selected unit data and the
rate bound on the unit means. -/
theorem trajectory_control (s : Preset)
    (C : Circle U.D S (tolerance k)
      (PresetTable.means E install s) (PresetTable.gates E install s) (PresetTable.slots E install s))
    (hΔ : C.Δ = (P s).circle.Δ) (hCutoff : C.cutoff = QG.Scalar.Laboratory.labMomentumClip M)
    (hB : ∀ u, C.B u = carry (E₀.B.scaling S) ((P s).circle.B u))
    (hUse : uses C (StageParity.drive U.D S))
    (hM : 0 < M) (hκ : 0 ≤ κ) {L₀ : ℝ} (hL : 0 < L₀)
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4, ∑ i ∈ StageLayout.pilotModes stage,
      |deriv (PresetTable.means E₀ install₀ s i) u| ≤ L₀) :
    S * C.Δ < δ * window S stage ∧ ∃ G : ℝ → Unitary x.H x.H, PilotTrajectoryControl C G M L₀ κ := by
  have hWindow : window S stage = S * window 1 stage := by
    unfold window
    rw [ScaledCommands.cell_scale S]
    ring
  have hPulse : S * C.Δ < δ * window S stage := by
    rw [hΔ, hWindow, mul_left_comm δ S]
    exact mul_lt_mul_of_pos_left (by simpa only [one_mul] using (P s).pulse_window) E.hS
  have hAllowance (u : ℝ) : 5 * C.Δ * ‖deriv C.B u‖ ≤ κ := by
    rw [hΔ, show C.B = (fun v => carry (E₀.B.scaling S) ((P s).circle.B v)) from funext hB,
      derivative_carry _ (((P s).circle.regular.1 1).differentiable (by norm_num) u), carry_norm]
    exact ((P s).pulse_budget u).le
  have hRate' : ∀ u ∈ Icc (-1 : ℝ) 4, ∑ i ∈ StageLayout.pilotModes stage,
      |deriv (PresetTable.means E install s i) u| ≤ L₀ := by
    rw [PresetTable.means_scale E install E₀ install₀]
    exact hRate
  obtain ⟨G, hInit, hDeriv, _⟩ :=
    exists_pilotGate_path C hUse (PresetTable.gates_separated E install s) (StageLayout.pilotModes stage)
      (PresetTable.gates_avoid_pilots E install s) (-1)
  exact ⟨hPulse, G, ⟨hM, hL, hκ, hCutoff, hAllowance, hUse, hRate', hDeriv, hInit⟩⟩

/-- Select the circle and trajectory from the same installed preset
witness and retain its original controller data with the new gate path. -/
theorem exists_controlled_preset (s : Preset) (hM : 0 < M) (hκ : 0 ≤ κ) {L₀ : ℝ} (hL : 0 < L₀)
    (hRate : ∀ u ∈ Icc (-1 : ℝ) 4, ∑ i ∈ StageLayout.pilotModes stage,
      |deriv (PresetTable.means E₀ install₀ s i) u| ≤ L₀) :
    ∃ (C : Circle U.D S (tolerance k) (PresetTable.means E install s)
        (PresetTable.gates E install s) (PresetTable.slots E install s))
      (H : Trajectory C) (G : ℝ → Unitary x.H x.H),
      C.ψ = (P s).circle.ψ ∧ C.Δ = (P s).circle.Δ ∧ C.weight U.r = (P s).circle.weight U.r ∧
      C.cutoff = QG.Scalar.Laboratory.labMomentumClip M ∧ (∀ u, C.B u = carry (E₀.B.scaling S) ((P s).circle.B u)) ∧
      uses C (StageParity.drive U.D S) ∧ blockClock U.modes C U.d s ∧
      Canonical.Spares.prepared T.F U.modes C s (K.scaledPulse encoding j s) (ordinaryReset T.F encoding) ∧
      PhysicalCentreEstimates U H s (K.scaledPulse encoding j s)
        (fun i => pilotShift E.modes (PresetTable.means E install s) ((ordinaryReset T.F encoding).vec i))
        E.ordinaryRows η ∧
      (∃ hw : 0 < C.weight U.r, T.state s = physicalState encoding T.Z C hw s) ∧
      S * C.Δ < δ * window S stage ∧ PilotTrajectoryControl C G M L₀ κ := by
  obtain ⟨C, H, hψ, hΔ, hWeight, hCutoff, hB, hUse, hBlock, hPrepared, hCentre, hState⟩ := T.preset s
  obtain ⟨hPulse, G, hControl⟩ := T.trajectory_control s C hΔ hCutoff hB hUse hM hκ hL hRate
  exact ⟨C, H, G, hψ, hΔ, hWeight, hCutoff, hB, hUse, hBlock, hPrepared, hCentre, hState, hPulse, hControl⟩

end QG.Scalar.Measurements.Laboratory.OperatingTable
