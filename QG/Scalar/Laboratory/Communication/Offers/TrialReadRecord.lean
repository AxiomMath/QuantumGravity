import QG.Scalar.Laboratory.Communication.Offers.TrialReadGate
import QG.Scalar.Laboratory.Communication.Offers.TrialRecord

/-! Physical record matrix entries for both layers, including ready. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}
  {read : Channel x.H (Register Report)}

theorem trial_fromRecord_entry (last copy : Bool) (i j : Lab.Flag) (B : Op (Register Report)) :
    ⟪ket i, fromRecord last copy B (ket j)⟫_ℂ =
      ev (ket (some (if last then (none,j) else (j, if copy then j else none)))) B *
        ⟪ket i, ket j⟫_ℂ := by
  unfold fromRecord
  rw [sum_apply]
  have hTerm (l : Lab.Flag) :
      (ev (ket (some (if last then (none,l) else (l, if copy then l else none)))) B • diag l)
        (ket j) = if l = j then
          ev (ket (some (if last then (none,j) else (j, if copy then j else none)))) B • ket j else 0 := by
    rw [smul_apply]
    change _ • mu l l (ket j) = _
    rw [QG.Scalar.Records.mu_ket l l j]
    by_cases hj : l = j
    · subst l
      simp only [ite_true]
    · simp only [ite_eq_right hj, smul_zero]
  simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inner_smul_right]

/-- Each ordinary occupation carried by the common gauge is an
eigenvector of every physical record test, with its exact report. -/
theorem trialRecords_gauged_apply (W : Writers (StageIndex n)) (hQ : records A W read)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (b : StageIndex n → ℕ) (v : D.rem.E)
    (B : Op (Register Report)) :
    read.pull B (J (D.V b v)) = ev (ket (readPair W b)) B • J (D.V b v) := by
  obtain ⟨R, hR⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  rw [hR]
  apply eqByTotal (QG.Scalar.Laboratory.labColumnTotal A.toColumns)
  rintro ⟨d,u⟩
  change ⟪A.V d u, read.pull B (A.V b (R v))⟫_ℂ =
    ⟪A.V d u, ev (ket (readPair W b)) B • A.V b (R v)⟫_ℂ
  rw [hQ, inner_smul_right]
  split_ifs with h
  · subst d
    rw [LinearIsometry.inner_map_map]
  · rw [A.orthogonal _ _ h, mul_zero]

theorem trialRead_record (last : Bool) (hz : z.port = .record last) (hLocal : z.local)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n)
    {t a : ℝ} (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n)
    {k : Use} (hk : k = trialLayer last ∨ k = .second)
    (ha : |a - z.whenRead S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hQ : records A ((StageLayout.wiring n).memories z.site) read)
    (hW : Function.Injective (Function.uncurry ((StageLayout.wiring n).memories z.site last)))
    (i j : Lab.Flag) (b d : StageIndex n → ℕ)
    (_hb : TrialRecordsVacant z b) (hd : TrialRecordsVacant z d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := trialReadRecordWriter D ((StageLayout.wiring n).memories z.site) last hW G S t a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, fromRecord last (z.second && k == .second) B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  let W := (StageLayout.wiring n).memories z.site
  let T := trialReadRecordWriter D W last hW G S t a J
  change ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ = _
  obtain ⟨_, _, hColumn, hReport⟩ :=
    gatePart_trial_record_basis last hz hLocal C hS hn ht hk ha hG hInit hd v j
  have h : read.pull B (T j (D.V d v)) =
      ev (ket (some (if last then (none,j) else (j, if z.second && k == .second then j else none)))) B •
        T j (D.V d v) := by
    rw [show T j (D.V d v) = J (D.V (trialRecordOccupation z last k j d) v) by
      rw [trialReadRecordWriter_apply, hColumn], trialRecords_gauged_apply W hQ hJ, hReport]
  rw [h, inner_smul_right,
    trialOrthogonalWriter_inner T (trialReadRecordWriter_orthogonal D W last hW G S t a J),
    trial_fromRecord_entry, mul_assoc]

end QG.Scalar.Measurements.Laboratory
