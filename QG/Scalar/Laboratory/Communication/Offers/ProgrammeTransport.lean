import QG.Scalar.Laboratory.Communication.Offers.MatchedRows
import QG.Scalar.Laboratory.Communication.WorkingSpace.WorkingTransport

/-! Spectral transport on the programme table at unchanged physical dates. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

set_option autoImplicit false

variable {H : Hilbert} {U : Unitary H H} {A B : MeterWriter H}

private theorem programme_bounded_carry {M N : Spectral H ScalarModel.Lab.Values}
    (h : Transported M N U) {p : ScalarModel.Lab.Values → ℂ} (hp : IsBoundedBorel p) :
    carry U (M.bounded p) = N.bounded p := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := U.surjective v
  rw [carryAt]
  exact QG.Spectral.transportBounded h hp v

theorem MeterWriter.accept_transport (hM : Transported A.meter B.meter U)
    (hTag : B.tag = A.tag)
    (hW : carry U A.write.toContinuousLinearMap = B.write.toContinuousLinearMap)
    (n : ℕ) (S t : ℝ) : carry U (A.accept n S t) = B.accept n S t := by
  have hp : IsBoundedBorel (QG.Scalar.Laboratory.labOpeningAngleSin n S A.tag t) :=
    labOpeningAngle_trig_boundedBorel n S A.tag t Real.sin Real.continuous_sin Real.abs_sin_le_one
  rw [MeterWriter.accept, MeterWriter.accept, hTag]
  calc
    carry U (A.write.toContinuousLinearMap * A.meter.bounded (QG.Scalar.Laboratory.labOpeningAngleSin n S A.tag t)) =
        carry U A.write.toContinuousLinearMap *
          carry U (A.meter.bounded (QG.Scalar.Laboratory.labOpeningAngleSin n S A.tag t)) :=
      ContinuousLinearMap.ext (carryMul U _ _)
    _ = _ := by rw [hW, programme_bounded_carry hM hp]

theorem MeterWriter.reject_transport (hM : Transported A.meter B.meter U)
    (hTag : B.tag = A.tag) (n : ℕ) (S t : ℝ) :
    carry U (A.reject n S t) = B.reject n S t := by
  have hp : IsBoundedBorel (QG.Scalar.Laboratory.labOpeningAngleCos n S A.tag t) :=
    labOpeningAngle_trig_boundedBorel n S A.tag t Real.cos Real.continuous_cos Real.abs_cos_le_one
  rw [MeterWriter.reject, MeterWriter.reject, hTag]
  exact programme_bounded_carry hM hp

private theorem programme_pull_carry (U : Unitary H H) (R : Op H) :
    pullOp U (carry U R) = R := by
  apply ContinuousLinearMap.ext
  intro v
  change U.symm (carry U R (U v)) = R v
  rw [carryAt, U.symm_apply_apply]

/-- Replace the source row with the same decision at the same physical date
on the intermediate meter. The upper and lower rows use exact transports. -/
theorem MeterWriter.exists_matchedRows {T T' T₀ : MeterWriter H} {G U : Unitary H H}
    (hG : Transported A.meter T.meter G) (hU : Transported T₀.meter A.meter U)
    (hTG : T.tag = A.tag) (hT₀ : A.tag = T₀.tag)
    (hWG : carry G A.write.toContinuousLinearMap = T.write.toContinuousLinearMap)
    (hWU : carry U T₀.write.toContinuousLinearMap = A.write.toContinuousLinearMap)
    {n : ℕ} {S : ℝ} {Q : Op H} (hQ : Q ∈ A.rows n S) :
    ∃ R, MatchedRows T T' n S (carry G Q) R ∧
      MatchedRows T' T₀ n S R (pullOp U Q) := by
  rcases hQ with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have hZero (V : Unitary H H) : carry V (0 : Op H) = 0 := by
      rw [← ScaledGate.carryLinear_apply, map_zero]
    have hPull : pullOp U (0 : Op H) = 0 :=
      (congrArg (pullOp U) (hZero U).symm).trans (programme_pull_carry U 0)
    exact ⟨0, Or.inl ⟨hZero G, rfl⟩, Or.inl ⟨rfl, hPull⟩⟩
  · refine ⟨T'.accept n S t, Or.inr ⟨t, ht, Or.inl ⟨?_, rfl⟩⟩,
      Or.inr ⟨t, ht, Or.inl ⟨rfl, ?_⟩⟩⟩
    · exact MeterWriter.accept_transport hG hTG hWG n S t
    · rw [← MeterWriter.accept_transport hU hT₀ hWU n S t, programme_pull_carry]
  · refine ⟨T'.reject n S t, Or.inr ⟨t, ht, Or.inr ⟨?_, rfl⟩⟩,
      Or.inr ⟨t, ht, Or.inr ⟨rfl, ?_⟩⟩⟩
    · exact MeterWriter.reject_transport hG hTG n S t
    · rw [← MeterWriter.reject_transport hU hT₀ n S t, programme_pull_carry]

end QG.Scalar.Measurements.Laboratory
