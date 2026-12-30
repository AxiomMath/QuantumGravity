import QG.Scalar.Laboratory.Communication.Offers.Equipment
import QG.Scalar.Laboratory.Controls.LabDatedFlagComparison
import QG.Scalar.Laboratory.Controls.LabTerminalCoherent
import QG.Scalar.Laboratory.Controls.LabTerminalMarginal

/-! The actual dated joint columns give the coherent readout at each
station of the installed long chain. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Witness Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {S : ℝ} {n : ℕ}
variable (E : Equipment w S n) (install : Program → State x.H)

local notation "App" => E.apparatus install

theorem station_live (r : ℕ) : live ((App).station r) :=
  StageLayout.station_live r

/-- The comparison stock is physically blank at the selected station.
The distance uses the actual supplied joint columns at the signed date. -/
def StationColumnComparison (s : Program) (t a δ : ℝ) (r : ℕ) (σ : State x.H) : Prop :=
  let o := (App).openAt s t
  ∃ (P : Op x.H) (V : Iso o.joint o.joint),
    (App).modes.check {u | ∀ b k, u ((App).station r b k) = 0} P ∧
    (∀ i, P (σ.vec i) = σ.vec i) ∧
    (∀ u f, V (o.split.pair u f) = o.split.pair (x.wait ((a - t) * c.length) u) f) ∧
    2 * Real.sqrt (∑ l : Lab.Letter, ∑' i,
      ‖V (o.supply.enter l (o.supply.stock.vec i)) -
        o.split.pair (QG.Scalar.Laboratory.labPressedWriter (App).modes.toColumns ((App).station r) (E.station_live install r)
          l (σ.vec i)) (ket none)‖ ^ 2) ≤ δ

/-- The coherent entry decoder reads the pressed comparison columns into
the exact entry word, even for a long programme whose terminal is not reached. -/
theorem stationReadout_of_dated_columns (s : Program) (t a δ : ℝ) (r : ℕ) (σ : State x.H)
    (D : Channel x.H (Register Report))
    (hD : Terminal (App).modes ((App).station r) ((App).write s) true D)
    (h : E.StationColumnComparison install s t a δ r σ) :
    ErrorLE (((App).openAt s t).actual D (a - t)) (idealWord s .entry) δ allowed := by
  obtain ⟨P, V, hP, hBlank, hWait, hError⟩ := h
  let o := (App).openAt s t
  let s' : Program := { s with accept := true, through := true }
  have hAccept : s'.accept = true := rfl
  have hReached : reached s' = true := by simp [reached, s']
  have hWord : ideal s' .entry = idealWord s .entry := by
    funext B
    rw [ideal, ite_eq_left ⟨hAccept, hReached⟩]
    simp [idealWord]
  let U := QG.Scalar.Laboratory.labTerminalCoherentSupply (T := (App).modes) o.split (E.station_live install r) σ
  have hU (B F) : U.output.pull (o.split.left.pull (D.pull B) * o.split.right.pull F) =
      if s'.accept then ev (ket none) F • ideal s' .entry B
      else ev (ket (0, 0)) (idealWord s' .entry B) •
        ∑ i, ∑ j, ⟪ket (some i), F (ket (some j))⟫_ℂ • mu i j := by
    rw [ite_eq_left hAccept]
    exact QG.Scalar.Laboratory.labTerminalCoherentSupply_read o.split (E.station_live install r) σ hD hP hBlank
      s' .entry hAccept hReached (Or.inr rfl) B F
  have hStock : (QG.Scalar.Laboratory.labTerminalCoherentSupply (T := (App).modes) o.split
    (E.station_live install r) σ).stock = σ := rfl
  have hFlags := QG.Scalar.Laboratory.labOpening_flags_of_dated_columns o s' .entry D (a - t) δ U hU V hWait (by
    simpa only [U, QG.Scalar.Laboratory.labTerminalCoherentSupply_enter, hStock] using hError)
  rw [← hWord]
  exact QG.Scalar.Laboratory.labOpening_error_of_flags o s' .entry D (a - t) δ hFlags

theorem linkChecks_of_dated_columns (s : Program) (t δ : ℝ)
    (h : s.trial = .long → s.accept → ∀ r ∈ Finset.range (n + 1),
      let low := if r = 0 then t else (slot s S n r).1 + (slot s S n r).2 / 2
      let high := if r = n then (delivery s S n).1 - (delivery s S n).2 / 2
        else (slot s S n (r + 1)).1 - (slot s S n (r + 1)).2 / 2
      ∀ a ∈ Set.Icc low (min high (terminal s S n .second)),
        ∃ σ, E.StationColumnComparison install s t a δ r σ) :
    LinkChecks App s S n t δ := by
  intro hLong hAccept r hr
  dsimp only
  intro a ha
  obtain ⟨σ, hσ⟩ := h hLong hAccept r hr a ha
  obtain ⟨D, hD⟩ := QG.Scalar.Laboratory.labTerminal_exists (App).modes ((App).station r) ((App).write s) true
  exact ⟨D, hD, E.stationReadout_of_dated_columns install s t a δ r σ D hD hσ⟩

end QG.Scalar.Measurements.Laboratory.Equipment
