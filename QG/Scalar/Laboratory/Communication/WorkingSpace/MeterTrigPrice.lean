import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterIntegralPrice

/-! Uniform fixed-order graph prices for the two opening symbols. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Boson QG.Scalar.Laboratory
open private labOpeningAngle_trig_boundedBorel from QG.Scalar.Laboratory.Controls.LabOpeningAngleOperators

set_option autoImplicit false

private theorem rowPrice_add_one {H : Hilbert} {E : Spectrum H} {m : ℕ} {A : ℝ}
    {T : Op H} (hT : RowPrice E m m A (T - 1)) : RowPrice E m m (A + 1) T := by
  intro v b hv
  obtain ⟨y, hy, hY⟩ := hT hv
  obtain ⟨z, hz, hZ⟩ := hv
  have hGraph := graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp hy) (graphMem.mp hz))
  refine ⟨y + z, ?_, ?_⟩
  · simpa only [sub_apply, one_apply_eq_self, sub_add_cancel] using hGraph
  · rw [add_mul, one_mul]
    exact (norm_add_le y z).trans (add_le_add hY hZ)

/-- A single constant for the bounded opening symbols and their adjoints.
It depends only on the programme size and the polynomial degree of the
axis estimates. The spectral energy, graph order, meter, and all opening
translations can be chosen after the constant. -/
theorem labOpeningAngle_uniform_rowPrice (n d : ℕ) (hn : 0 < n) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {H : Hilbert} (E : Spectrum H), E.nonnegative → ∀ (m : ℕ)
      (C : ℝ), 1 ≤ C → ∀ (M : Spectral H Values) (Q : Fin 10 → Spectrum H),
      (∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (Q i).P s) →
      ∀ (U : Fin 10 → ℝ → Unitary H H), (∀ i, Stone (Q i) (U i)) →
      (∀ i a, RowPrice E m m (C * (1 + |a|) ^ d) (unitaryOp (U i a))) →
      ∀ (S : ℝ) (tag : ℤ) (t : ℝ),
        RowPrice E m m (G * C ^ 10) (M.bounded (labOpeningAngleSin n S tag t)) ∧
        RowPrice E m m (G * C ^ 10) (M.bounded (labOpeningAngleCos n S tag t)) ∧
        RowPrice E m m (G * C ^ 10) (M.bounded (labOpeningAngleSin n S tag t)).adjoint ∧
        RowPrice E m m (G * C ^ 10) (M.bounded (labOpeningAngleCos n S tag t)).adjoint := by
  let A := meterFourierPrice (meterSinBump n hn) d
  let B := meterFourierPrice (meterCosBump n hn) d
  have hMax : 0 ≤ max A B := (meterFourierPrice_nonneg _ _).trans (le_max_left A B)
  refine ⟨1 + max A B, le_add_of_nonneg_right hMax, ?_⟩
  intro H E hE m C hC M Q hAxes U hStone hLine S tag t
  have hC10 : 1 ≤ C ^ 10 := one_le_pow₀ hC
  have hSin0 : RowPrice E m m (A * C ^ 10) (M.bounded (labOpeningAngleSin n S tag t)) :=
    meterFourier_rowPrice E hE m d hC M Q hAxes U hStone hLine
      (meterSinBump n hn) (meterCenter n S tag t) _ (labOpeningAngleSin_bounded_fourier M hn S tag t)
  have hSin := hSin0.mono_const <| mul_le_mul_of_nonneg_right
    ((le_max_left A B).trans (le_add_of_nonneg_left zero_le_one)) (zero_le_one.trans hC10)
  have hCos0 : RowPrice E m m (B * C ^ 10) (M.bounded (labOpeningAngleCos n S tag t) - 1) :=
    meterFourier_rowPrice E hE m d hC M Q hAxes U hStone hLine
      (meterCosBump n hn) (meterCenter n S tag t) _ (fun v => by
        simpa only [sub_apply, one_apply_eq_self] using
          labOpeningAngleCos_sub_one_bounded_fourier M hn S tag t v)
  have hCos : RowPrice E m m ((1 + max A B) * C ^ 10) (M.bounded (labOpeningAngleCos n S tag t)) := by
    apply (rowPrice_add_one hCos0).mono_const
    rw [add_mul, one_mul, add_comm (B * C ^ 10)]
    exact add_le_add hC10 (mul_le_mul_of_nonneg_right (le_max_right A B) (zero_le_one.trans hC10))
  refine ⟨hSin, hCos, ?_, ?_⟩
  · have hf : IsBoundedBorel (labOpeningAngleSin n S tag t) :=
      labOpeningAngle_trig_boundedBorel n S tag t Real.sin Real.continuous_sin Real.abs_sin_le_one
    rw [boundedAdj M hf]
    rwa [show star (labOpeningAngleSin n S tag t) = labOpeningAngleSin n S tag t by
      funext y
      simp only [Pi.star_apply, labOpeningAngleSin, Complex.star_def, Complex.conj_ofReal]]
  · have hf : IsBoundedBorel (labOpeningAngleCos n S tag t) :=
      labOpeningAngle_trig_boundedBorel n S tag t Real.cos Real.continuous_cos Real.abs_cos_le_one
    rw [boundedAdj M hf]
    rwa [show star (labOpeningAngleCos n S tag t) = labOpeningAngleCos n S tag t by
      funext y
      simp only [Pi.star_apply, labOpeningAngleCos, Complex.star_def, Complex.conj_ofReal]]

end QG.Scalar.Measurements.Laboratory
