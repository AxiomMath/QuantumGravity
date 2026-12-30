import QG.Scalar.Laboratory.Communication.Offers.StageActions
import QG.Scalar.Laboratory.Communication.Offers.StageLighting
import QG.Scalar.Laboratory.Dials.LabDialFamilies
import QG.Scalar.Laboratory.Dials.LabCircleTrajectory
import QG.Scalar.Laboratory.Controls.LabPresetDrive

/-! The measured main programme and its trials use the actual scheduled gates,
with the pulse selected before the Fourier cutoff and the dial bank. -/

noncomputable section

open Filter
open scoped Classical
open QG.ScalarModel QG.Boson QG.Recognition
open QG.ScalarModel.Lab (Means Step Ordinary Program Opening Frequency window cell link)
open QG.Canonical.Timing QG.Canonical.InstalledSupply QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Laboratory.StageCircles

section Pulse

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {slots : List (ℝ × ℝ)}

/-- Replace the normalized pulse with one satisfying the new radius and
derivative budgets, on the identical drive, gates, rates and momentum clip. -/
theorem exists_narrower_pulse (C : Circle D S ε y g slots) {ρ η : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ C' : Circle D S ε y g slots,
      C'.B = C.B ∧ C'.K = C.K ∧ C'.rate = C.rate ∧ C'.cutoff = C.cutoff ∧
      (∀ (r : ℕ) (i j : Frequency r), C'.entry i j = C.entry i j) ∧
      C'.Δ ≤ C.Δ ∧ C'.Δ < ρ ∧ ∀ u, 5 * C'.Δ * ‖deriv C'.B u‖ < η := by
  have hΔ := C.narrow.1
  let Δ := min C.Δ (min (ρ / 2) (η * C.Δ / (2 * ε)))
  have hPos : 0 < Δ := lt_min hΔ (lt_min (by positivity) (by positivity))
  have hLe : Δ ≤ C.Δ := min_le_left _ _
  have hRadius : Δ < ρ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hSmall : Δ ≤ η * C.Δ / (2 * ε) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hOriginal (u : ℝ) : 5 * Δ * ‖deriv C.B u‖ ≤ ε := calc
    _ ≤ 5 * C.Δ * ‖deriv C.B u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe (by norm_num)) (norm_nonneg _)
    _ ≤ ε := C.narrow.2.2 u
  have hBudget (u : ℝ) : 5 * Δ * ‖deriv C.B u‖ < η := by
    have hScale : Δ * (2 * ε) ≤ η * C.Δ :=
      (le_div_iff₀ (by positivity)).mp hSmall
    have hProd := mul_le_mul_of_nonneg_left (C.narrow.2.2 u) hPos.le
    apply (mul_lt_mul_iff_of_pos_right hΔ).mp
    calc
      _ = Δ * (5 * C.Δ * ‖deriv C.B u‖) := by ring
      _ ≤ Δ * ε := hProd
      _ ≤ η * C.Δ / 2 := by linarith only [hScale]
      _ < η * C.Δ := by linarith only [mul_pos hη hΔ]
  obtain ⟨ψ, hψ⟩ := exists_labClockPulse hPos
  let C' : Circle D S ε y g slots :=
    { C with Δ := Δ
             narrow := ⟨hPos, hLe.trans_lt C.narrow.2.1, hOriginal⟩
             ψ := ψ
             pulse := hψ }
  exact ⟨C', rfl, rfl, rfl, rfl, fun _ _ _ => rfl, hLe, hRadius, hBudget⟩

/-- The circle, its physical trajectory, and the requirements on later dial
banks for one fixed measured schedule. -/
structure Selected {m : ℕ} (F : QG.Canonical.Spares.Frame D m) (M ρ η : ℝ)
    (n : ℕ) (δ : ℝ) where
  circle : Circle D S ε y g slots
  trajectory : Trajectory circle
  clip_eq : circle.cutoff = labMomentumClip M
  pulse_radius : circle.Δ < ρ
  pulse_window : S * circle.Δ < δ * window S n
  pulse_budget : ∀ u, 5 * circle.Δ * ‖deriv circle.B u‖ < η
  commute_bank : ∀ (r : ℕ) (B : DialBank x r) (_ : QG.Canonical.Spares.disjointClock F B)
    (T : Columns x.H (Clock r → ℕ))
    (_ : ∀ j, ladderAt T (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.freeΦ (modeQ (clockAmp B j))) (w.freeΦ (modeP (clockAmp B j))) j) z,
    Commute (projector (T.V 0)) (circle.B z)

private theorem exists_selected {m n : ℕ} (F : QG.Canonical.Spares.Frame D m)
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M ρ η δ : ℝ} (hS : 0 < S) (hε : 0 < ε) (hM : 0 < M)
    (hρ : 0 < ρ) (hη : 0 < η) (hδ : 0 < δ) (hn : 4 ≤ n)
    (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (hg : ∀ i : Fin g.length, labStepSeparated (g.get i)) (hm : slots.length = g.length)
    (hSlots : ∀ i : Fin slots.length, InteriorSlot S (slots.get i)) :
    Nonempty (Selected (S := S) (ε := ε) (y := y) (g := g) (slots := slots) F M ρ η n δ) := by
  have hWindow : 0 < window S n := by
    have hn' : 0 < n := by omega
    unfold window cell link
    positivity
  obtain ⟨C, hCut, hBank⟩ := exists_labDialCircle_for_banks F a sectors b hx hS hε hM
    y hy g hg slots hm hSlots
  obtain ⟨C', hDrive, _, _, hClip, _, _, hRadius, hBudget⟩ :=
    exists_narrower_pulse C hε (lt_min hρ (div_pos (mul_pos hδ hWindow) hS)) hη
  have hTime : S * C'.Δ < δ * window S n := by
    rw [mul_comm]
    exact (lt_div_iff₀ hS).mp (hRadius.trans_le (min_le_right _ _))
  obtain ⟨P⟩ := exists_labCircleTrajectory C' hS
  exact ⟨⟨C', P, hClip.trans hCut, hRadius.trans_le (min_le_left _ _), hTime, hBudget,
    fun r B hB T hL z => by rw [hDrive]; exact hBank r B hB T hL z⟩⟩

end Pulse

section Stage

variable {n : ℕ} {c : Constants} {x : Realized c} {w : Field x} {S ε : ℝ}
  {modes : OscFrame w (StageIndex n)} {D : Ordinary modes} {m : ℕ}

open QG.Canonical.CellPatterns

/-- Use the measured main grid's smooth means and all scheduled commands. -/
theorem main_circles (F : QG.Canonical.Spares.Frame D m)
    (hd : 0 < c.length * cell S n) (install : Program → State x.H)
    (openAt : Program → ℝ → Opening modes)
    (triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ)))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M ρ η δ : ℝ} (hS : 0 < S) (hε : 0 < ε) (hM : 0 < M)
    (hρ : 0 < ρ) (hη : 0 < η) (hδ : 0 < δ) (hn : 4 ≤ n) (s : Program) :
    Nonempty (Selected (S := S) (ε := ε)
      (y := (StageLighting.measuredMainLayout hd install openAt triggers a sectors b hx s).grid.y)
      (g := actions (StageLayout.wiring n) s n) (slots := commands s S n) F M ρ η n δ) := by
  let L := StageLighting.measuredMainLayout hd install openAt triggers a sectors b hx s
  have hSmooth := (mainLighting.choose_spec.2 L hS (by omega : 0 < n)).2.2.2.2.1
  exact exists_selected F a sectors b hx hS hε hM hρ hη hδ hn hSmooth
    (fun i => StageActions.main_separated s (List.get_mem _ i))
    (StageActions.main_matched s S) (StageActions.main_slots hn hS s)

open private StageLighting.trialMeans_smooth from QG.Scalar.Laboratory.Communication.Offers.StageLighting

/-- Use the measured trial means and the gates and commands from its exact
paired list, for every check setting. -/
theorem trial_circles (F : QG.Canonical.Spares.Frame D m)
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M ρ η δ : ℝ} (hS : 0 < S) (hε : 0 < ε) (hM : 0 < M)
    (hρ : 0 < ρ) (hη : 0 < η) (hδ : 0 < δ) (hn : 4 ≤ n) (z : Check) :
    let rows := z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n
    Nonempty (Selected (S := S) (ε := ε) (y := StageLighting.trialMeans hn z S)
      (g := rows.map Prod.fst) (slots := rows.map Prod.snd) F M ρ η n δ) :=
  exists_selected F a sectors b hx hS hε hM hρ hη hδ hn (StageLighting.trialMeans_smooth hn hS z)
    (fun i => StageActions.trial_separated z S (List.get_mem _ i))
    (StageActions.trial_matched z S) (StageActions.trial_slots hn hS z)

end Stage

end QG.Scalar.Measurements.Laboratory.StageCircles
