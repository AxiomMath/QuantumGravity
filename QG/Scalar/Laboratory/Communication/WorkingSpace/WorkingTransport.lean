import QG.Scalar.Laboratory.Communication.Offers.ScaledRows
import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! The working gauge transports the actual measured opening, determined
by its ordinary and physical coordinate events. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.WorkingTransport

open ScalarModel ScalarModel.Lab Recognition QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {D : Ordinary A} {J : Unitary x.H x.H} {P : Pilot ι}

theorem meter_transport (hJ : LabWorkingGauge A J) (M : Spectral x.H Values) (W : Dials A P)
    (hM : ∀ i U, MeasurableSet U → M.P {y | y i ∈ U} = (w.freeΦ (A.q (P i))).P U) :
    Transported M W.joint J := by
  apply ScaledRows.joint_transport_of_axes
  intro i U hU
  rw [W.read i U hU, hM i U hU, ← boundedInd _ hU, ← boundedInd _ hU]
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := J.surjective v
  rw [carryAt]
  have hf := (A.skew.1 (P i)).1
  exact transferBounded (Fields.stone_law (w.ordinary _ hf) (w.physical _ hf) J
    (fun t u => (hJ (P i) t u).1)) (indBB hU) v

/-- The same occupation map on the two complete column families
intertwines the ordinary and physical writers. -/
theorem writer_transport [Fintype ι] (hJ : LabWorkingGauge A J)
    (p : (ι → ℕ) → (ι → ℕ)) (Q R : Iso x.H x.H)
    (hQ : ∀ a v, Q (D.V a v) = D.V (p a) v)
    (hR : ∀ a v, R (A.V a v) = A.V (p a) v) :
    carry J Q.toContinuousLinearMap = R.toContinuousLinearMap := by
  obtain ⟨V, hV⟩ := labWorkingGauge_columns (D := D) hJ
  have he : unitaryOp J * Q.toContinuousLinearMap =
      R.toContinuousLinearMap * unitaryOp J := by
    apply onTotal (labColumnTotal D.toColumns)
    rintro ⟨a, v⟩
    change J (Q (D.V a v)) = R (J (D.V a v))
    rw [hQ, hV, hV, hR]
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := J.surjective v
  rw [carryAt]
  exact DFunLike.congr_fun he v

variable {o : Opening A} {W : Dials A P} {n : ℕ} {S t : ℝ} {tag : ℤ}

theorem compared_rows [Fintype ι] (hJ : LabWorkingGauge A J)
    (E : Compared D o W n S tag t) (l : Lab.Letter) (f : Flag) :
    carry J (E.row l f) = branch o l f :=
  labWorkingGauge_compared_rows hJ E (meter_transport hJ E.meter W E.axes) l f

theorem compared_adjoint_rows [Fintype ι] (hJ : LabWorkingGauge A J)
    (E : Compared D o W n S tag t) (l : Lab.Letter) (f : Flag) :
    carry J (E.row l f).adjoint = (branch o l f).adjoint := by
  rw [carryAdj, compared_rows hJ E]

end QG.Scalar.Measurements.Laboratory.WorkingTransport
