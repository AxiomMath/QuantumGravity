import QG.Scalar.Laboratory.Communication.Offers.DatedColumns
import QG.Scalar.Laboratory.Communication.Offers.DatedReadWriter
import QG.Scalar.Laboratory.Communication.Offers.DatedResidual
import QG.Scalar.Laboratory.Communication.Offers.PilotReadVacancy

/-! The dated branch estimates give the original main terminal checks. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.Equipment

open ScalarModel ScalarModel.Lab Canonical.Timing Canonical.LaboratoryAccess

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}
  {ε t a δ : ℝ} {s : Program} {k : Use} {J : Unitary x.H x.H}
  {G : ℝ → Unitary x.H x.H}

/-- The two dated flag estimates imply the installed terminal checks at
the specified offer and read dates. -/
theorem mainTerminalChecks_of_datedBranches
    (E : Equipment w (physicalS j) n) (install : Program → State x.H)
    (C : Canonical.Timing.Circle E.D (physicalS j) ε (PresetTable.means E install (.inl s))
      (PresetTable.gates E install (.inl s)) (PresetTable.slots E install (.inl s)))
    (hUse : uses C (StageParity.drive E.D (physicalS j)))
    (hG : GateDerivative C G) (hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J)
    (hδ : 0 ≤ δ) (hDiv : 4 ∣ n)
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (ha : |a - terminal s (physicalS j) n k| ≤ window (physicalS j) n)
    (hBranches : DatedBranches E.D j (PresetTable.means E install (.inl s)) J G (install s)
      t a δ s.accept (E.compared install s t).write (branch (E.opening install s t))) :
    ∃ read, TerminalChecks (E.apparatus install) s (physicalS j) n k t a δ read := by
  obtain ⟨blank, hBlank, hError⟩ := hBranches
  let y := PresetTable.means E install (.inl s)
  let V := x.F.D (datedPilotLabel E.modes y (a / physicalS j))
  let σ := Witness.inFrame V blank
  have hσ (m : ℕ) : σ.vec m = V (blank.vec m) := rfl
  have hOff (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) :
      y i (a / physicalS j) = 0 :=
    congrFun (PresetTable.means_eq_zero_off_pilots E install (.inl s) hi) _
  have hGate := datedPilot_trialColumnAt_commutes C hUse
    (PresetTable.gates_separated E install (.inl s)) J hJ (StageLayout.pilotModes n)
    (PresetTable.gates_avoid_pilots E install (.inl s)) y t a hOff hG
  obtain ⟨P, _, hP, hFix⟩ := mainReadVacancy_projection E.D s
  have hStock (m : ℕ) : P (σ.vec m) = σ.vec m :=
    hFix y _ hOff (blank.vec m) (hBlank m)
  let T := mainReadPressed E.D s (gateFromDate G (t / physicalS j)) (physicalS j) a J
  have hResidual := mainDatedResidual_sqrt_le_of_centreColumnError (n := n)
    (E.opening install s t) s T σ (a - t) hδ (by
      intro l accept
      dsimp only
      have hIdeal := funext fun m => datedMainReadPressed_idealPilotRow E.D s hJ hOff hGate
        (E.compared install s t).write (E.compared install s t).doubles (hBlank m) accept l
      have h := hError l accept
      dsimp only at h hIdeal
      rw [hIdeal] at h
      simpa only [T, hσ, V, mul_comm (a - t) c.length, E.stock_columns install rfl s t] using h)
  exact E.mainTerminalChecks_of_residual install C hDiv ht ha
    (gateDerivative_fromDate hG (t / physicalS j)) (gateFromDate_at G (t / physicalS j))
    hJ σ P hP hStock δ hResidual

end QG.Scalar.Measurements.Laboratory.Equipment
