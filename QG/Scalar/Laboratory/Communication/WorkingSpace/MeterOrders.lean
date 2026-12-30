import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterTrigPrice
import QG.Scalar.Laboratory.Communication.Offers.DatedRows

/-! Prices for the accepted, rejected and zero rows of one meter. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Boson QG.Scalar.Laboratory

set_option autoImplicit false

/-- One bound for a meter's complete dated list and its adjoints. The
acceptance row uses the axis estimate at the input order before the
writer. Its adjoint uses the estimate at the output order after the
adjoint writer. -/
theorem MeterWriter.rows_uniform_rowPrice (size dIn dOut : ℕ) (hSize : 0 < size) :
    ∃ GIn : ℝ, 1 ≤ GIn ∧ ∃ GOut : ℝ, 1 ≤ GOut ∧
      ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative → ∀ {m k : ℕ}, m ≤ k →
      ∀ {B CIn COut : ℝ}, 1 ≤ B → 1 ≤ CIn → 1 ≤ COut →
      ∀ (T : MeterWriter H) (Q : Fin 10 → Spectrum H),
      (∀ i s, MeasurableSet s → T.meter.P {y | y i ∈ s} = (Q i).P s) →
      ∀ (U : Fin 10 → ℝ → Unitary H H), (∀ i, Stone (Q i) (U i)) →
      (∀ i a, RowPrice E k k (CIn * (1 + |a|) ^ dIn) (unitaryOp (U i a))) →
      (∀ i a, RowPrice E m m (COut * (1 + |a|) ^ dOut) (unitaryOp (U i a))) →
      RowPrice E k m B T.write.toContinuousLinearMap →
      RowPrice E k m B T.write.toContinuousLinearMap.adjoint →
      ∀ (S : ℝ) (R : Op H), R ∈ T.rows size S →
        RowPrice E k m (B * max (GIn * CIn ^ 10) (GOut * COut ^ 10)) R ∧
        RowPrice E k m (B * max (GIn * CIn ^ 10) (GOut * COut ^ 10)) R.adjoint := by
  obtain ⟨GIn, hGIn, hIn⟩ := labOpeningAngle_uniform_rowPrice size dIn hSize
  obtain ⟨GOut, hGOut, hOut⟩ := labOpeningAngle_uniform_rowPrice size dOut hSize
  refine ⟨GIn, hGIn, GOut, hGOut, ?_⟩
  intro H E hE m k hmk B CIn COut hB hCIn hCOut T Q hAxes U hStone hAxisIn hAxisOut hWrite hWriteAdj S R hR
  let K := B * max (GIn * CIn ^ 10) (GOut * COut ^ 10)
  have hFor : B * (GIn * CIn ^ 10) ≤ K :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hB)
  have hAdj : (GOut * COut ^ 10) * B ≤ K := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hB)
  rcases hR with rfl | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
  · have hZero : RowPrice E k m K (0 : Op H) := by
      intro v b hv
      obtain ⟨z, _, hz⟩ := hv
      have hK : 0 ≤ K := by
        exact zero_le_one.trans <| (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hGOut (one_le_pow₀ hCOut)) hB).trans hAdj
      exact ⟨0, by rw [zero_apply]; exact graphMem.mpr (E.power m).graph.zero_mem,
        by rw [norm_zero]; exact mul_nonneg hK ((norm_nonneg z).trans hz)⟩
    exact ⟨hZero, by simpa only [← ContinuousLinearMap.star_eq_adjoint, star_zero] using hZero⟩
  · have hSin := (hIn E hE k CIn hCIn T.meter Q hAxes U hStone hAxisIn S T.tag t).1
    have hSinAdj := (hOut E hE m COut hCOut T.meter Q hAxes U hStone hAxisOut S T.tag t).2.2.1
    refine ⟨(hWrite.mul hSin).mono_const hFor, ?_⟩
    rw [MeterWriter.accept, ← ContinuousLinearMap.star_eq_adjoint, star_mul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
    exact (hSinAdj.mul hWriteAdj).mono_const hAdj
  · obtain ⟨_, hCos, _, hCosAdj⟩ := hOut E hE m COut hCOut T.meter Q hAxes U hStone hAxisOut S T.tag t
    have hLower := RowPrice.one (A := 1) hE hmk le_rfl
    have hCosK : GOut * COut ^ 10 ≤ K :=
      (le_mul_of_one_le_right (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hGOut (one_le_pow₀ hCOut)))
        hB).trans hAdj
    simp only [MeterWriter.reject]
    exact ⟨(by simpa only [mul_one] using hCos.mul hLower : RowPrice E k m (GOut * COut ^ 10) _).mono_const hCosK,
      (by simpa only [mul_one] using hCosAdj.mul hLower : RowPrice E k m (GOut * COut ^ 10) _).mono_const hCosK⟩

end QG.Scalar.Measurements.Laboratory
