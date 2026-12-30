import QG.Scalar.Laboratory.Communication.Offers.ScaledMeans
import QG.Scalar.Laboratory.Communication.Offers.GateParity
import QG.Scalar.Laboratory.Communication.Offers.TrialOffers

/-! The gate, timing and mean tables on the installed main and trial grids. -/

noncomputable section
open Filter Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.PresetTable

open ScalarModel ScalarModel.Lab Boson Recognition Canonical.Timing QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n m : ℕ} {S : ℝ}
  (E : Equipment w S n) (install : Program → State x.H)

theorem wiring_eq : Lab.wiring (E.apparatus install) S n = StageLayout.wiring n :=
  StageLayout.installation_wiring (fun _ => rfl)

def trialSteps (z : Check) : List (Step (StageIndex n) × (ℝ × ℝ)) :=
  z.steps (Lab.wiring (E.apparatus install) S n) (StageLayout.side (z.site.trial == .sender)) S n

def means : Preset → Means (StageIndex n) := Sum.elim
  (fun s => (E.grid install s).y) (fun z => StageLighting.trialMeans E.hn z S)

def gates : Preset → List (Step (StageIndex n)) := Sum.elim
  (fun s => actions (Lab.wiring (E.apparatus install) S n) s n)
  (fun z => (trialSteps E install z).map Prod.fst)

def slots : Preset → List (ℝ × ℝ) := Sum.elim
  (fun s => commands s S n) (fun z => (trialSteps E install z).map Prod.snd)

theorem trialMeans_realized {j : ℕ} (E' : Equipment w (physicalS j) n) (z : Check) :
    trialLighting (E'.apparatus install) z (physicalS j) n StageLighting.control
      (E'.trialGrid z) (means E' install (.inr z)) :=
  (E'.trial_geometry install z).1

theorem means_scale (E₀ : Equipment w₀ 1 n) (install₀ : Program → State x.H) :
    means E install = means E₀ install₀ := by
  funext s
  cases s with
  | inl s => exact ScaledMeans.measuredMain_means_scale E₀ E install₀ install s
  | inr z => exact ScaledMeans.trialMeans_scale E.hn z E.hS.ne'

theorem trialSteps_scale (E₀ : Equipment w₀ 1 n) (install₀ : Program → State x.H) (z : Check) :
    trialSteps E install z =
      (trialSteps E₀ install₀ z).map (Prod.map id (ScaledCircle.scaleSlot S)) := by
  simpa only [trialSteps, wiring_eq] using
    ScaledCommands.steps_scale z (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n

theorem gates_scale (E₀ : Equipment w₀ 1 n) (install₀ : Program → State x.H) :
    gates E install = gates E₀ install₀ := by
  funext s
  cases s with
  | inl s =>
    simp only [gates, Sum.elim_inl, wiring_eq]
  | inr z =>
    simpa only [gates, Sum.elim_inr, trialSteps, wiring_eq] using
      ScaledCommands.steps_operations_scale z (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n

theorem slots_scale (E₀ : Equipment w₀ 1 n) (install₀ : Program → State x.H) (s : Preset) :
    slots E install s = (slots E₀ install₀ s).map (ScaledCircle.scaleSlot S) := by
  cases s with
  | inl s => exact ScaledCommands.commands_scale s S n
  | inr z =>
    simpa only [slots, Sum.elim_inr, trialSteps, wiring_eq] using
      ScaledCommands.steps_slots_scale z (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n

theorem gates_separated (s : Preset) (i : Fin (gates E install s).length) :
    labStepSeparated ((gates E install s).get i) := by
  have hi := List.get_mem _ i
  cases s with
  | inl s =>
    exact StageActions.main_separated s (by simpa only [gates, Sum.elim_inl, wiring_eq] using hi)
  | inr z =>
    exact StageActions.trial_separated z S (by simpa only [gates, Sum.elim_inr, trialSteps, wiring_eq] using hi)

/-- Specialize the shared signed circle selection to this apparatus, with
its installed means and exact drive on every commanded slot. -/
theorem signed_circles (F : Canonical.Spares.Frame E.D m) {ε M ρ η δ : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hρ : 0 < ρ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ T : ∀ s, StageCircles.Selected (S := S) (ε := ε) (y := means E install s)
        (g := gates E install s) (slots := slots E install s) F M ρ η n δ,
      (∀ s, uses (T s).circle (StageParity.drive E.D S)) ∧
      (∀ s u, Function.Commute ((T s).circle.B u) E.B.sign) ∧
      ∀ᶠ r in atTop, ∀ B : Canonical.Timing.DialBank x r,
        Function.Commute B.Q x.θ.boundary.symmetry.sign →
        ∃ d : Op x.H, conjugateRows B d ∧ ∀ s, blockClock B (T s).circle d s := by
  unfold gates slots trialSteps
  exact GateParity.signed_preset_circles F E.axes install (E.opening install) E.triggers
    E.a E.B E.b E.hx E.hn E.hS hε hM hρ hη hδ

end QG.Scalar.Measurements.Laboratory.PresetTable
