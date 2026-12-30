import QG.Scalar.Laboratory.Communication.Controllers.InstalledController

/-! One carried spare frame works for the literal preset table of every
installation on the stage equipment. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Program pilotShift)
open AlignedReset

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m j : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- The same installed frame supplies the scaled dial and the reset for
every installation and preset, retaining the original Fourier data. -/
theorem UnitController.exists_installedTable (E : Equipment w (physicalS j) n)
    (hD : E.D = ScaledSpares.stageOrdinary E₀ E) (U : StockBand E.modes j ε) (hUD : U.D = E.D)
    (K : UnitController E₀ install₀ F₀ P R η U.r)
    (hModes : U.modes = ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hDrive : U.d = carry (E₀.B.scaling (physicalS j)) K.d)
    (e : ℕ ≃ Occupations (StageIndex n) m U.r)
    (hUses : ∀ s, uses (P s).circle (StageParity.drive E₀.D 1)) :
    ∃ F : Canonical.Spares.Frame U.D m,
      F.q = dilate (physicalS j) ∘ F₀.q ∧ F.p = dilate (physicalS j) ∘ F₀.p ∧
      (∃ M : QG.Scalar.Laboratory.InstalledDialModes F U.r, U.modes.f = M.f) ∧
      Canonical.Spares.disjointClock F U.modes ∧
      ∀ (install : Program → State x.H) (s : Preset),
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
              E.ordinaryRows η := by
  have hOrd := hUD.trans hD
  generalize U.D = D at hOrd ⊢
  rw [hOrd]
  let F := ScaledSpares.stageSpares E₀ E F₀
  obtain ⟨hq, hp⟩ := ScaledSpares.stageSpares_axes E₀ E F₀
  obtain ⟨hDial, hDisjoint⟩ := UnitController.installedDialAgreement E U K hModes F hq hp
  refine ⟨F, hq, hp, hDial, hDisjoint, ?_⟩
  intro install s
  rw [PresetTable.means_scale E install E₀ install₀, PresetTable.gates_scale E install E₀ install₀,
    PresetTable.slots_scale E install E₀ install₀]
  exact ⟨P.scaledCircle E s, P.scaledTrajectory E s,
    UnitController.scaledPreset E hD U K hModes hB hDrive e s (hUses s)⟩

end QG.Scalar.Measurements.Laboratory
