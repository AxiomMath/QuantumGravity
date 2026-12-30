import QG.Scalar.Laboratory.Communication.WorkingSpace.InstalledTable

/-! The installed occupation frame supplies a physical state family
whose own main states give the installation used by the preset table. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program pilotShift)
open AlignedReset

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m j order : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- One physical preset with the circle and trajectory for the
installation given by the main members of the state family. -/
abbrev InstalledPreset (E : Equipment w (physicalS j) n) {U : StockBand E.modes j ε}
    {F : Canonical.Spares.Frame U.D m} (K : UnitController E₀ install₀ F₀ P R η U.r)
    (e : ℕ ≃ Occupations (StageIndex n) m U.r) (physical : Frame U F order)
    (state : Preset → State x.H) (s : Preset) : Prop :=
  let install : Program → State x.H := fun u => state (.inl u)
  ∃ C : Circle U.D (physicalS j) ε (PresetTable.means E install s)
      (PresetTable.gates E install s) (PresetTable.slots E install s),
    ∃ H : Trajectory C,
      C.ψ = (P s).circle.ψ ∧ C.Δ = (P s).circle.Δ ∧ C.weight U.r = (P s).circle.weight U.r ∧
      C.cutoff = QG.Scalar.Laboratory.labMomentumClip M ∧
      (∀ u, C.B u = Recognition.carry (E₀.B.scaling (physicalS j)) ((P s).circle.B u)) ∧
      uses C (StageParity.drive U.D (physicalS j)) ∧ blockClock U.modes C U.d s ∧
      Canonical.Spares.prepared F U.modes C s (K.scaledPulse e j s) (ordinaryReset F e) ∧
      PhysicalCentreEstimates U H s (K.scaledPulse e j s)
        (fun i => pilotShift E.modes (PresetTable.means E install s) ((ordinaryReset F e).vec i))
        E.ordinaryRows η ∧
      ∃ hw : 0 < C.weight U.r, state s = physicalState e physical C hw s

/-- The preset tables for the fixed equipment have the same indices
for every installation, including the one given by the selected states. -/
theorem UnitController.exists_physicalTable (E : Equipment w (physicalS j) n)
    {U : StockBand E.modes j ε} {F : Canonical.Spares.Frame U.D m}
    (K : UnitController E₀ install₀ F₀ P R η U.r)
    (e : ℕ ≃ Occupations (StageIndex n) m U.r) (physical : Frame U F order)
    (hPresets : ∀ (install : Program → State x.H) (s : Preset),
      ∃ C : Circle U.D (physicalS j) ε (PresetTable.means E install s)
          (PresetTable.gates E install s) (PresetTable.slots E install s),
        ∃ H : Trajectory C,
          C.ψ = (P s).circle.ψ ∧ C.Δ = (P s).circle.Δ ∧ C.weight U.r = (P s).circle.weight U.r ∧
          C.cutoff = QG.Scalar.Laboratory.labMomentumClip M ∧
          (∀ u, C.B u = Recognition.carry (E₀.B.scaling (physicalS j)) ((P s).circle.B u)) ∧
          uses C (StageParity.drive U.D (physicalS j)) ∧ blockClock U.modes C U.d s ∧
          Canonical.Spares.prepared F U.modes C s (K.scaledPulse e j s) (ordinaryReset F e) ∧
          PhysicalCentreEstimates U H s (K.scaledPulse e j s)
            (fun i => pilotShift E.modes (PresetTable.means E install s) ((ordinaryReset F e).vec i))
            E.ordinaryRows η) :
    ∃ state : Preset → State x.H, ∀ s, InstalledPreset E K e physical state s := by
  let install : Program → State x.H := fun u => K.scaledPulse e j (.inl u)
  choose C H hData using hPresets install
  have hw (s : Preset) : 0 < (C s).weight U.r := by
    obtain ⟨_, _, _, _, _, _, hBlock, _⟩ := hData s
    exact hBlock.2.1
  let state (s : Preset) : State x.H := physicalState e physical (C s) (hw s) s
  refine ⟨state, fun s => ?_⟩
  have hMeans := (PresetTable.means_scale E (fun u => state (.inl u)) E₀ install₀).trans
    (PresetTable.means_scale E install E₀ install₀).symm
  have hGates := (PresetTable.gates_scale E (fun u => state (.inl u)) E₀ install₀).trans
    (PresetTable.gates_scale E install E₀ install₀).symm
  have hSlots := (PresetTable.slots_scale E (fun u => state (.inl u)) E₀ install₀ s).trans
    (PresetTable.slots_scale E install E₀ install₀ s).symm
  unfold InstalledPreset
  dsimp only
  rw [hMeans, hGates, hSlots]
  obtain ⟨hψ, hΔ, hWeight, hClip, hDrive, hUses, hBlock, hPrepared, hCentre⟩ := hData s
  exact ⟨C s, H s, hψ, hΔ, hWeight, hClip, hDrive, hUses, hBlock, hPrepared, hCentre, hw s, rfl⟩

end QG.Scalar.Measurements.Laboratory
