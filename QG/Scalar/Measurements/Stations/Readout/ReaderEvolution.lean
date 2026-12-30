import QG.Scalar.Measurements.Stations.Writing.StationEvolution

/-! Evolution of the literal masked and retuned reader program. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record envelope)

set_option autoImplicit false

/-- The actual retuning conjugates a self-adjoint cut by a unitary. -/
theorem readerRetune_selfAdjoint {c : Constants} {x : Realized c} {lab : Apparatus x}
    {ι Key : Type} {ports : Columns lab.equipment ((ι → ℕ) × (Key → Bool))}
    {key : Key} {L : ℝ} {battery : StationFlags.Flag lab ports key L}
    {sharp : Unitary lab.H lab.H} {cut program : Op lab.H}
    (retune : StationFlags.ProgramFlip lab ports battery sharp cut program)
    (hcut : IsSelfAdjoint cut) : IsSelfAdjoint program := by
  let U := retune.tune.symm
  have hAdj : (unitaryOp U).adjoint = unitaryOp U.symm := U.adjoint_eq_symm
  rw [retune.cutLaw]
  change IsSelfAdjoint (pullOp U cut)
  rw [pullOp, ← hAdj]
  exact hcut.adjoint_conj (unitaryOp U)

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {m : ℕ}

/-- A single family of actual runs supplies the reader's evolution field
on all masks and stored records. Other records receive the identity. -/
theorem readerEvolution (T : PilotPlan w P N L C) (lab : Apparatus x)
    (date : Record → StationRows.Group k m → ℝ)
    (allow : Record → StationRows.Group k m → Bool)
    (programV : Mask → Record → StationRows.Group k m → Op lab.H)
    {σ : ℝ} {h : ℝ → ℝ} (hL : 0 < L) (hp : pulse h σ)
    (hself : ∀ M r, r ∈ T.records → ∀ i, IsSelfAdjoint (programV M r i)) :
    ∃ U : Mask → Record → ℝ → Unitary lab.H lab.H,
      (∀ M r, r ∈ T.records →
        Evolved lab (authorizedSwitch c T date allow σ h (programV M) M r)
          (L * T.finish) (L * P.time) (U M r)) ∧
      ∀ M r v, Continuous (fun t => U M r t v) := by
  have hrun (M : Mask) (r : Record) (hr : r ∈ T.records) :
      ∃ U : ℝ → Unitary lab.H lab.H,
        Evolved lab (authorizedSwitch c T date allow σ h (programV M) M r)
          (L * T.finish) (L * P.time) U ∧ ∀ v, Continuous (fun t => U t v) := by
    apply stationEvolution lab (mul_le_mul_of_nonneg_left T.limits.2.1.le hL.le)
    · apply Continuous.continuousOn
      unfold authorizedSwitch
      apply continuous_finsetSum
      intro i _
      split
      · exact (stationEnvelope_smooth hp L (date r i) _).continuous
      · exact continuous_const
    · intro t _
      unfold authorizedSwitch
      apply isSelfAdjoint_sum
      intro i _
      split
      · exact stationEnvelope_selfAdjoint hp L (date r i)
          ((show IsSelfAdjoint (1 : Op lab.H) by simp).add (hself M r hr i)) t
      · exact IsSelfAdjoint.zero (Op lab.H)
  let U (M : Mask) (r : Record) : ℝ → Unitary lab.H lab.H :=
    if hr : r ∈ T.records then Classical.choose (hrun M r hr)
    else fun _ => LinearIsometryEquiv.refl ℂ _
  refine ⟨U, ?_, ?_⟩
  · intro M r hr
    simpa only [U, dite_eq_left hr] using (Classical.choose_spec (hrun M r hr)).1
  · intro M r v
    by_cases hr : r ∈ T.records
    · simpa only [U, dite_eq_left hr] using (Classical.choose_spec (hrun M r hr)).2 v
    · rw [show U M r = (fun _ => LinearIsometryEquiv.refl ℂ lab.H.E) from dite_eq_right hr]
      exact continuous_const

end QG.Scalar.Measurements.Stations
