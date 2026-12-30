import QG.Scalar.Integration.Placement.RegisteredHeadGrowth
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds

/-! The two directions of a whole unilateral shift preserve every
energy order when the original levels and their neighbours do.
The complement is retained throughout the calculation. -/

noncomputable section
open MeasureTheory Set ContinuousLinearMap

namespace QG.Scalar.Integration.CutGrowth

open ScalarModel QG.Scalar.Binding.BindingShiftGraphBounds
open private localized_correction_sum shift_preserves adjoint_preserves
  bandProjection_label level_le_label from QG.Scalar.BlackHoles.Binding.Vacancies.BindingShiftGraphBounds

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {H : Hilbert} {ι : Type} {A : Spectrum H} {C : ℝ}

theorem fixed_sum {κ : Type} {P : Op H} {f : κ → H.E} {y : H.E} (h : HasSum f y)
    (hf : ∀ i, P (f i) = f i) : P y = y :=
  (h.mapL P).unique (h.congr_fun hf)

variable (D : QG.Scalar.Binding.ShiftLevels H ι)

/-- The sublevel test can be checked before summing even the copy
depths. This allows a further resolution inside any one label. -/
theorem of_levels (T : Op H)
    (outside : ∀ v, (∀ d i, D.level d i v = 0) → T v = v)
    (hC : 1 ≤ C)
    (h : ∀ i d, ∀ b ≥ (1 : ℝ), ∀ v, A.P (Iic (b - 1)) v = v →
      A.P (Iic (C * b ^ (1 : ℝ) - 1)) ((T - 1 : Op H) (D.level d i v)) =
        (T - 1 : Op H) (D.level d i v)) : CutGrowth A T 1 := by
  have hR : CutGrowth A (T - 1) 1 := by
    refine of_sum (fun i => (T - 1) * labelProjection D i)
      (localized_correction_sum D T outside) hC ?_
    intro i b hb v hv
    exact fixed_sum ((sum_depths D i v).mapL (T - 1 : Op H)) fun d => h i d b hb v hv
  simpa only [sub_add_cancel] using hR.add (one A)

/-- A band for all copies of one label controls its contribution in
either direction. No bound on the number of labels at an energy is used. -/
theorem level_band (T : Op H) (i : ι) (d : ℕ)
    (preserves : ∀ v, T (D.level d i v) ∈ labelSpace D i)
    {l u : ℝ} (hl : 0 ≤ l) (hC : 1 ≤ C) (h : 1 + u ≤ C * (1 + l) ^ (1 : ℝ))
    (band : ∀ k v, A.P (Icc l u) (D.level k i v) = D.level k i v)
    {b : ℝ} (v : H.E) (hv : A.P (Iic (b - 1)) v = v) :
    A.P (Iic (C * b ^ (1 : ℝ) - 1)) ((T - 1 : Op H) (D.level d i v)) =
      (T - 1 : Op H) (D.level d i v) := by
  let R := (T - 1) * D.level d i
  have hp : A.P (Icc l u) * D.level d i = D.level d i :=
    ContinuousLinearMap.ext (band d)
  have hin : R * A.P (Icc l u) = R := by
    have hi := congrArg star hp
    rw [star_mul, (D.projection d i).1.star_eq, (A.symm _ measurableSet_Icc).star_eq] at hi
    exact (mul_assoc _ _ _).trans (congrArg ((T - 1) * ·) hi)
  have hout : A.P (Icc l u) * R = R := by
    apply ContinuousLinearMap.ext
    intro w
    refine bandProjection_label D A i band _ ?_
    change T (D.level d i w) - D.level d i w ∈ labelSpace D i
    exact (labelSpace D i).sub_mem (preserves w) (level_le_label D d i ⟨w, rfl⟩)
  exact sublevel_block (zero_le_one.trans hC) zero_le_one hl h hin hout v hv

/-- Linear ratios are sufficient even for infinitely many labels and
when bands on different labels overlap without a multiplicity bound. -/
theorem shifts (A : Spectrum H) (hC : 1 ≤ C)
    (bands : ∀ i, ∃ l u : ℝ, 0 ≤ l ∧ 1 + u ≤ C * (1 + l) ^ (1 : ℝ) ∧
      ∀ d v, A.P (Icc l u) (D.level d i v) = D.level d i v) :
    CutGrowth A D.shift.toContinuousLinearMap 1 ∧ CutGrowth A D.shift.toContinuousLinearMap.adjoint 1 := by
  constructor
  · refine of_levels D _ D.shift_identityOutside hC ?_
    intro i d b _ v hv
    obtain ⟨l, u, hl, hu, h⟩ := bands i
    exact level_band D D.shift.toContinuousLinearMap i d (shift_preserves D d i) hl hC hu h v hv
  · refine of_levels D _ D.adjoint_identityOutside hC ?_
    intro i d b _ v hv
    obtain ⟨l, u, hl, hu, h⟩ := bands i
    exact level_band D D.shift.toContinuousLinearMap.adjoint i d (adjoint_preserves D d i)
      hl hC hu h v hv

theorem linear_shifts (A : Spectrum H) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (bands : ∀ i d v, A.P (Icc (a * w i) (b * w i)) (D.level d i v) = D.level d i v) :
    CutGrowth A D.shift.toContinuousLinearMap 1 ∧ CutGrowth A D.shift.toContinuousLinearMap.adjoint 1 :=
  shifts D A (show 1 ≤ 1 + b / a from le_add_of_nonneg_right (by positivity))
    fun i => ⟨_, _, mul_nonneg ha.le (hw i), linear_ratio ha hb (hw i), bands i⟩

end QG.Scalar.Integration.CutGrowth
