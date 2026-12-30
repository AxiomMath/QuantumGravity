import QG.Scalar.Laboratory.Communication.Controllers.ControllerCentre
import QG.Scalar.Laboratory.Communication.Offers.ScaledDial

/-! The carried controller's dial fits the carried spare axes, and its
original preset supplies the exact circle and preparation at the stage. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Ordinary Program pilotShift)
open AlignedReset

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m j : ℕ}
  {E₀ : Equipment w₀ 1 n} {install₀ : Program → State x.H}
  {F₀ : Canonical.Spares.Frame E₀.D m} {ε M ρ κ δ R η : ℝ}
  {P : UnitTable E₀ install₀ F₀ ε M ρ κ δ}

/-- The actual stock bank has the carried installed dial modes on any
spare frame with the exact carried axes. -/
theorem UnitController.installedDialAgreement (E : Equipment w (physicalS j) n)
    (U : StockBand E.modes j ε) (K : UnitController E₀ install₀ F₀ P R η U.r)
    (hModes : U.modes = ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    {D : Ordinary E.modes} (F : Canonical.Spares.Frame D m)
    (hq : F.q = dilate (physicalS j) ∘ F₀.q) (hp : F.p = dilate (physicalS j) ∘ F₀.p) :
    (∃ M : QG.Scalar.Laboratory.InstalledDialModes F U.r, U.modes.f = M.f) ∧
      Canonical.Spares.disjointClock F U.modes := by
  have hOne : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
  let M := ScaledDial.modes K.modes hOne hq hp
  have hAmp : U.modes.f = M.f := by
    funext s k
    rw [hModes, ScaledBank.bank_f, ScaledDial.modes_f, K.sharp.modes]
  exact ⟨⟨M, hAmp⟩, (M.forInstalledLowGram U.modes hAmp).1⟩

/-- The carried preset supplies the physical preparation and both centre
estimates on the same circle and aligned reset. -/
theorem UnitController.scaledPreset (E : Equipment w (physicalS j) n)
    (hD : E.D = ScaledSpares.stageOrdinary E₀ E) (U : StockBand E.modes j ε)
    (K : UnitController E₀ install₀ F₀ P R η U.r)
    (hModes : U.modes = ScaledBank.bank E₀.B (PresetScale.unit_fock E₀) E.hS K.bank)
    (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle) (hDrive : U.d = carry (E₀.B.scaling (physicalS j)) K.d)
    (e : ℕ ≃ Occupations (StageIndex n) m U.r) (s : Preset)
    (hUses : uses (P s).circle (StageParity.drive E₀.D 1)) :
    let F := ScaledSpares.stageSpares E₀ E F₀
    let C := P.scaledCircle E s
    C.ψ = (P s).circle.ψ ∧ C.Δ = (P s).circle.Δ ∧ C.weight U.r = (P s).circle.weight U.r ∧
    C.cutoff = QG.Scalar.Laboratory.labMomentumClip M ∧
    (∀ u, C.B u = Recognition.carry (E₀.B.scaling (physicalS j)) ((P s).circle.B u)) ∧
      uses C (StageParity.drive (ScaledSpares.stageOrdinary E₀ E) (physicalS j)) ∧
      blockClock U.modes C U.d s ∧
      Canonical.Spares.prepared F U.modes C s (K.scaledPulse e j s) (ordinaryReset F e) ∧
      PhysicalCentreEstimates U (P.scaledTrajectory E s) s (K.scaledPulse e j s)
        (fun i => pilotShift E.modes (PresetTable.means E₀ install₀ s) ((ordinaryReset F e).vec i))
        E.ordinaryRows η := by
  let hAxes := StageScaling.axes_dilate E.hS E₀.axes E.axes
  have hψ : (P.scaledCircle E s).ψ = (P s).circle.ψ := rfl
  dsimp only
  refine ⟨hψ, rfl, ScaledPulse.weight_eq hψ U.r, (P s).clip_eq, fun _ => rfl, ?_, ?_, ?_,
    UnitController.scaledPulse_centre E hD U K hModes hB hDrive e s⟩
  · exact ScaledCircle.circle_uses E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2
      (P s).circle (PresetTable.gates_separated E₀ install₀ s) hUses
  · rw [hModes, hDrive]
    exact ScaledEntry.blockClock_scaling E₀.a E₀.B E₀.b E₀.hx E.hS hAxes.1 hAxes.2
      (P s).circle (PresetScale.unit_fock E₀) K.bank (K.block s)
  · rw [hModes]
    exact K.scaledPulse_prepared E e s

end QG.Scalar.Measurements.Laboratory
