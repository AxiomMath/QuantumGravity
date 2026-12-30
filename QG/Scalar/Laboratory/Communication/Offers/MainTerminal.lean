import QG.Scalar.Laboratory.Communication.Offers.MainPrivacy

/-! The entire installed main terminal test on the actual apparatus. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Canonical.Timing Canonical.LaboratoryAccess

variable {c : Constants} {x : Realized c} {w : Field x} {S ε : ℝ} {n : ℕ}
  {s : Program} {y : Means (StageIndex n)} {J : Unitary x.H x.H}
variable (E : Equipment w S n) (install : Program → State x.H)

local notation "App" => E.apparatus install

/-- At any main read date the same residual gives the installed terminal
channel, the original flags and marginal error, and the required contact
or precontact test. -/
theorem mainTerminalChecks_of_residual
    (C : Canonical.Timing.Circle E.D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hDiv : 4 ∣ n) {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (σ : State x.H) (P : Op x.H)
    (hP : ∀ b u, P (E.D.V b u) = if MainReadVacant s b then E.D.V b u else 0)
    (hStock : ∀ m, P (σ.vec m) = σ.vec m) (δ : ℝ)
    (hδ : 2 * Real.sqrt (mainDatedResidual ((App).openAt s t) s
      (mainReadPressed E.D s G S a J) σ (a-t)) ≤ δ) :
    ∃ read : Channel x.H (Register Report), TerminalChecks App s S n k t a δ read := by
  obtain ⟨read, hQ, _⟩ := QG.Scalar.Laboratory.labInstalledTerminal_exists App s k (E.addressed install)
  have hFlags := mainOpening_flags C E.hS E.hn hDiv ht ha hG hInit hJ hQ
    ((App).openAt s t) σ P hP hStock δ hδ
  refine ⟨read, QG.Scalar.Laboratory.labTerminalChecks_of_dated_flags App s S n k t a δ
    read (E.addressed install) hQ hFlags ?_⟩
  intro hLong hw hAccept _ hr
  exact E.mainPrivacy_of_residual install C hDiv ht ha hG hInit hJ
    hLong hw hr hAccept σ P hP hStock δ hδ

/-- The terminal tests across the three canonical half-windows use one
opening, comparison stock, vacancy check, signed evolution and gauge. -/
theorem mainTerminalChecks_in_windows
    (C : Canonical.Timing.Circle E.D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hDiv : 4 ∣ n) {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J) (σ : State x.H) (P : Op x.H)
    (hP : ∀ b u, P (E.D.V b u) = if MainReadVacant s b then E.D.V b u else 0)
    (hStock : ∀ m, P (σ.vec m) = σ.vec m) (δ : ℝ)
    (hδ : ∀ k a, |a - terminal s S n k| ≤ window S n / 2 →
      2 * Real.sqrt (mainDatedResidual ((App).openAt s t) s
        (mainReadPressed E.D s G S a J) σ (a-t)) ≤ δ) :
    ∀ k a, |a - terminal s S n k| ≤ window S n / 2 →
      ∃ read : Channel x.H (Register Report), TerminalChecks App s S n k t a δ read := by
  intro k a ha
  have hS := E.hS
  have hWindow : 0 ≤ window S n := by unfold window cell link; positivity
  exact E.mainTerminalChecks_of_residual install C hDiv ht (ha.trans (half_le_self hWindow))
    hG hInit hJ σ P hP hStock δ (hδ k a ha)

end QG.Scalar.Measurements.Laboratory.Equipment
