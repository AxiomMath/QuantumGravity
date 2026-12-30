import QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators
import QG.Scalar.Laboratory.Controls.LabOpeningColumnNorm
import QG.Canonical.LabTrials

/-! The compact operator-norm list for one actual meter and writer.
This includes no-reply and all first failure flags. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab

set_option autoImplicit false

structure MeterWriter (H : Hilbert) where
  meter : Spectral H Values
  tag : ℤ
  write : Iso H H

namespace MeterWriter

variable {H : Hilbert} (T : MeterWriter H) (n : ℕ) (S : ℝ)

def accept (t : ℝ) : Op H :=
  T.write.toContinuousLinearMap * T.meter.bounded (QG.Scalar.Laboratory.labOpeningAngleSin n S T.tag t)

def reject (t : ℝ) : Op H :=
  T.meter.bounded (QG.Scalar.Laboratory.labOpeningAngleCos n S T.tag t)

def rows : Set (Op H) := insert 0 (T.accept n S '' Icc (-S) (4*S) ∪ T.reject n S '' Icc (-S) (4*S))

theorem continuous_accept (hn : 0 < n) : Continuous (T.accept n S) :=
  QG.Scalar.Laboratory.labOpeningAngleRow_continuous T.meter (fun _ => T.write) hn S T.tag (0,0) none

theorem continuous_reject (hn : 0 < n) : Continuous (T.reject n S) := by
  have h := QG.Scalar.Laboratory.labOpeningAngleRow_continuous T.meter (fun _ => T.write) hn S T.tag (0,0) (some (0,0))
  simp only [QG.Scalar.Laboratory.labOpeningAngleRow, ite_true] at h
  exact h

theorem compact (hn : 0 < n) : IsCompact (T.rows n S) :=
  ((isCompact_Icc.image (T.continuous_accept n S hn)).union
    (isCompact_Icc.image (T.continuous_reject n S hn))).insert _

theorem sum_sq (t : ℝ) (v : H.E) :
    ‖T.accept n S t v‖ ^ 2 + ‖T.reject n S t v‖ ^ 2 = ‖v‖ ^ 2 := by
  change ‖T.write _‖ ^ 2 + _ = _
  rw [T.write.norm_map]
  exact QG.Scalar.Laboratory.labOpening_sin_cos_norm_sq _ _ (QG.Scalar.Laboratory.labOpeningAngle_smooth n S T.tag t 0).continuous.measurable _

theorem norm_rows : ∀ R ∈ T.rows n S, ‖R‖ ≤ 1 := by
  rintro R (rfl | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
  · simp
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (T.sum_sq n S t v))
        (norm_nonneg _)
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (T.sum_sq n S t v))
        (norm_nonneg _)

variable {c : Constants} {x : Realized c} {w : Field x} {ι β : Type}
  {A : OscFrame w ι} {D : Ordinary A} {L : Pilot ι} {W : Dials A L} {tag : ℤ}
  {n : ℕ} {S t : ℝ}

theorem main {o : Opening A} (E : Compared D o W n S tag t)
    (h : E.α = Scalar.Laboratory.labOpeningAngle n S tag t)
    (ht : t ∈ Icc (-S) (4*S)) (l : Lab.Letter) (f : Flag) :
    E.row l f ∈ (MeterWriter.mk E.meter tag (E.write l)).rows n S := by
  cases f with
  | none =>
    simp only [Compared.row, h]
    exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
  | some k =>
    by_cases he : k = l
    · simp only [Compared.row, h, he, ite_true]
      exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
    · simp only [Compared.row, ite_eq_right he]
      exact mem_insert _ _

theorem trial [Fintype β] {press : β → (ι → ℕ) → ι → ℕ} {o : Canonical.Timing.Fresh A press}
    (E : Canonical.Timing.ComparedTrial D o W n S tag t)
    (h : E.angle = Scalar.Laboratory.labOpeningAngle n S tag t)
    (ht : t ∈ Icc (-S) (4*S)) (l : β) (f : Option β) :
    E.row l f ∈ (MeterWriter.mk E.meter tag (E.write l)).rows n S := by
  cases f with
  | none =>
    simp only [Canonical.Timing.ComparedTrial.row, h]
    exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
  | some k =>
    by_cases he : k = l
    · simp only [Canonical.Timing.ComparedTrial.row, h, he, ite_true]
      exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
    · simp only [Canonical.Timing.ComparedTrial.row, ite_eq_right he]
      exact mem_insert _ _

end MeterWriter

end QG.Scalar.Measurements.Laboratory
