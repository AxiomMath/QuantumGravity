import QG.Scalar.Laboratory.Communication.Offers.TrialEntry
import QG.Scalar.Laboratory.Communication.Offers.TrialChecked

/-! The physical comparison isometries at the actual read date. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab QG.Scalar.Records Recognition

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)}
variable {β : Type}

/-- Apply the ordinary writer, the relative evolution from the actual
offer to the read, and the common working gauge. -/
def trialReadWriter (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H)
    (W : β → Iso x.H x.H) (i : β) : Iso x.H x.H :=
  J.toLinearIsometry.comp ((G (a/S)).toLinearIsometry.comp
    ((G (t/S)).symm.toLinearIsometry.comp (W i)))

theorem trialReadWriter_apply (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H)
    (W : β → Iso x.H x.H) (i : β) (u : x.H.E) :
    trialReadWriter G S t a J W i u = J (trialColumnAt G S t a (W i u)) :=
  rfl

theorem trialReadWriter_orthogonal (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H)
    (W : β → Iso x.H x.H) (hW : OrthogonalFamily ℂ (fun _ : β => x.H.E) W) :
    OrthogonalFamily ℂ (fun _ : β => x.H.E) (trialReadWriter G S t a J W) := by
  intro i j hij u v
  change ⟪trialReadWriter G S t a J W i u, trialReadWriter G S t a J W j v⟫_ℂ = 0
  rw [trialReadWriter_apply, trialReadWriter_apply, J.inner_map_map]
  unfold trialColumnAt
  rw [(G _).inner_map_map, (G _).symm.inner_map_map]
  exact hW hij u v

abbrev trialReadPressed (D : Ordinary A) (I : Rails (StageIndex n)) (hI : live I)
    (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H) : Lab.Letter → Iso x.H x.H :=
  trialReadWriter G S t a J (QG.Scalar.Laboratory.labPressedWriter D.toColumns I hI)

theorem trialReadPressed_orthogonal (D : Ordinary A) (I : Rails (StageIndex n)) (hI : live I)
    (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H)
    ⦃i j : Lab.Letter⦄ (hij : i ≠ j) (u v : x.H.E) :
    ⟪trialReadPressed D I hI G S t a J i u, trialReadPressed D I hI G S t a J j v⟫_ℂ = 0 :=
  trialReadWriter_orthogonal G S t a J _ (QG.Scalar.Laboratory.labPressedWriter_orthogonal D.toColumns I hI) hij u v

abbrev trialReadRecordWriter (D : Ordinary A) (W : Writers (StageIndex n)) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last)))
    (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H) : Lab.Flag → Iso x.H x.H :=
  trialReadWriter G S t a J (QG.Scalar.Laboratory.labRecordWriter D.toColumns W last hW)

theorem trialReadRecordWriter_orthogonal (D : Ordinary A) (W : Writers (StageIndex n)) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last)))
    (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H)
    ⦃i j : Lab.Flag⦄ (hij : i ≠ j) (u v : x.H.E) :
    ⟪trialReadRecordWriter D W last hW G S t a J i u,
      trialReadRecordWriter D W last hW G S t a J j v⟫_ℂ = 0 :=
  trialReadWriter_orthogonal G S t a J _ (QG.Scalar.Laboratory.labRecordWriter_orthogonal D.toColumns W last hW) hij u v

theorem trialOrthogonalWriter_inner {H : Hilbert} [Fintype β]
    (T : β → Iso H H) (hT : OrthogonalFamily ℂ (fun _ : β => H.E) T)
    (i j : β) (u v : H.E) :
    ⟪T i u, T j v⟫_ℂ = ⟪ket i, ket j⟫_ℂ * ⟪u,v⟫_ℂ := by
  rw [QG.Scalar.Records.ket_inner i j]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, one_mul, LinearIsometry.inner_map_map]
  · rw [ite_eq_right hij, zero_mul]
    exact hT hij u v

theorem trialReadPressed_apply (D : Ordinary A) (I : Rails (StageIndex n)) (hI : live I)
    (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H)
    (i : Lab.Letter) (b : StageIndex n → ℕ) (u : D.rem.E) :
    trialReadPressed D I hI G S t a J i (D.V b u) =
      J (trialColumnAt G S t a (D.V (pressed I i b) u)) := by
  rw [trialReadWriter_apply, QG.Scalar.Laboratory.labPressedWriter_apply]

theorem trialReadRecordWriter_apply (D : Ordinary A) (W : Writers (StageIndex n)) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last)))
    (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (J : Unitary x.H x.H)
    (i : Lab.Flag) (b : StageIndex n → ℕ) (u : D.rem.E) :
    trialReadRecordWriter D W last hW G S t a J i (D.V b u) =
      J (trialColumnAt G S t a (D.V (Canonical.Timing.loadRecord W last i b) u)) := by
  rw [trialReadWriter_apply, QG.Scalar.Laboratory.labRecordWriter_apply]

end QG.Scalar.Measurements.Laboratory
