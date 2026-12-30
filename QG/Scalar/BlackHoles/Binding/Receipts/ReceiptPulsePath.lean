import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
import QG.Spectral.Calculus
import QG.Boson.Cylinder

/-! Positive spectral control and its energy defect on the two receipt endpoints. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Interval

namespace QG.Scalar.Binding.ReceiptPulsePath

open QG.ScalarModel QG.Recognition QG.Spectral
open QG.Boson (bounded_smul bounded_sub_sq)

variable {K : Hilbert} (U : Unitary K K)

/-- The projection onto the negative eigenspace of an involution. -/
def negativePart : Op K := (1 / 2 : ℂ) • (1 - unitaryOp U)

private theorem adjoint_eq_of_involutive (hU : Function.Involutive U) :
    (unitaryOp U).adjoint = unitaryOp U := by
  calc
    _ = unitaryOp U.symm := U.adjoint_eq_symm
    _ = _ := ?_
  ext v
  change U.symm v = U v
  exact (U.symm_apply_eq.mpr (hU v).symm)

theorem negativePart_projection (hU : Function.Involutive U) :
    IsStarProjection (negativePart U) := by
  have h₂ : (unitaryOp U) * unitaryOp U = 1 := by
    ext v
    exact hU v
  constructor
  · show negativePart U * negativePart U = negativePart U
    unfold negativePart
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub,
      one_mul, one_mul, mul_one, h₂]
    module
  · show star (negativePart U) = negativePart U
    rw [negativePart, star_smul, star_sub, star_one, ContinuousLinearMap.star_eq_adjoint,
      adjoint_eq_of_involutive U hU]
    norm_num

/-- The exact ideal drive interpolates between the input and its swapped
column, with the negative component carrying the pulse phase. -/
def column (q : ℂ) (v : K.E) : K.E :=
  ((1 + q) / 2) • v + ((1 - q) / 2) • U v

theorem column_one (v : K.E) : column U 1 v = v := by
  simp [column]

theorem column_neg_one (v : K.E) : column U (-1) v = U v := by
  simp [column]

private theorem coefficient_bound (q : ℂ) (hq : ‖q‖ = 1) :
    ‖(1 + q) / 2‖ ≤ 1 ∧ ‖(1 - q) / 2‖ ≤ 1 := by
  have h₂ : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [norm_div, norm_div, h₂]
  refine ⟨(div_le_iff₀ (by norm_num)).mpr ?_, (div_le_iff₀ (by norm_num)).mpr ?_⟩
  · calc
      _ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_add_le _ _
      _ = 1 * 2 := by rw [norm_one, hq]; norm_num
  · calc
      _ ≤ ‖(1 : ℂ)‖ + ‖q‖ := norm_sub_le _ _
      _ = 1 * 2 := by rw [norm_one, hq]; norm_num

/-- On every partial pulse, the residual on the full energy graph is
bounded by the sum of the residuals at the two exact endpoints. -/
theorem column_graph_defect (E : Spectrum K) (q : ℂ) (hq : ‖q‖ = 1)
    (e : ℝ) {v y z : K.E} (hy : Graph E.operator v y)
    (hz : Graph E.operator (U v) z) :
    ∃ w, Graph E.operator (column U q v) w ∧
      ‖w - e • column U q v‖ ≤ ‖y - e • v‖ + ‖z - e • U v‖ := by
  let a := (1 + q) / 2
  let b := (1 - q) / 2
  refine ⟨a • y + b • z, ?_, ?_⟩
  · exact graphMem.mpr (E.operator.graph.add_mem
      (E.operator.graph.smul_mem a (graphMem.mp hy))
      (E.operator.graph.smul_mem b (graphMem.mp hz)))
  · obtain ⟨ha, hb⟩ := coefficient_bound q hq
    have he : a • y + b • z - e • column U q v =
        a • (y - e • v) + b • (z - e • U v) := by
      simp only [column, ← Complex.coe_smul]
      change a • y + b • z - (e : ℂ) • (a • v + b • U v) = _
      module
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
      (mul_le_of_le_one_left (norm_nonneg _) hb)

/-- The unbounded centered graph defect controls the free wait on the
entire tested column, without a spectral cutoff. -/
theorem wait_defect_le (E : Spectrum K) {v y : K.E} (hy : Graph E.operator v y)
    (t e : ℝ) :
    ‖E.bounded (wave t) v - wave t e • v‖ ≤ |t| * ‖y - e • v‖ := by
  let f : ℝ → ℂ := fun k => ((k - e : ℝ) : ℂ)
  have hf : Measurable f := by fun_prop
  have hg : Graph (E.mult f) v (y - e • v) := by
    have h := (shiftGraph E (-e) v y).mpr hy
    simpa only [f, sub_eq_add_neg, neg_smul] using h
  have hOne : E.bounded ((wave t e) • (1 : ℝ → ℂ)) v = wave t e • v := by
    rw [bounded_smul E bbOne, boundedOne]
  let := E.finite v
  have hL := bounded_sub_sq E (waveBB t) (bbSmul (wave t e) bbOne) v
  rw [hOne] at hL
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [hL, mul_pow, graphNorm E hf hg, ← integral_const_mul]
  apply integral_mono
  · exact sqInt ((bbLp (E.law v) (waveBB t)).sub (bbLp (E.law v) (bbSmul (wave t e) bbOne)))
  · exact ((E.domain f hf v).mp hg.choose).const_mul _
  · intro k
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      f, Complex.norm_real, Real.norm_eq_abs]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (QG.Boson.wave_sub_bound t k e) 2

/-- A pulse with negative-eigenspace action `π ħ` switches exactly from
the original column to its image under the involution. -/
def drive (hbar : ℝ) (b : ℝ → ℝ) (t : ℝ) : Op K :=
  (Real.pi * hbar * b t) • negativePart U

theorem drive_nonnegative (hU : Function.Involutive U) {hbar : ℝ} (hh : 0 ≤ hbar)
    {b : ℝ → ℝ} {t : ℝ} (hb : 0 ≤ b t) : 0 ≤ drive U hbar b t := by
  exact smul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hh) hb)
    (negativePart_projection U hU).nonneg

theorem drive_norm_le (hU : Function.Involutive U) {hbar : ℝ} (hh : 0 ≤ hbar)
    (b : ℝ → ℝ) (t : ℝ) : ‖drive U hbar b t‖ ≤ Real.pi * hbar * |b t| := by
  rw [drive, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg Real.pi_pos.le hh)]
  exact mul_le_of_le_one_right (by positivity) (negativePart_projection U hU).norm_le

theorem drive_hasDerivAt (hbar : ℝ) {b : ℝ → ℝ} {t db : ℝ} (hb : HasDerivAt b db t) :
    HasDerivAt (drive U hbar b) ((Real.pi * hbar * db) • negativePart U) t :=
  (hb.const_mul (Real.pi * hbar)).smul_const _

theorem negativePart_column (hU : Function.Involutive U) (q : ℂ) (v : K.E) :
    negativePart U (column U q v) = q • negativePart U v := by
  simp only [negativePart, smul_apply, sub_apply, one_apply_eq_self, column]
  change (1 / 2 : ℂ) •
    (((1 + q) / 2) • v + ((1 - q) / 2) • U v -
      U (((1 + q) / 2) • v + ((1 - q) / 2) • U v)) =
    q • ((1 / 2 : ℂ) • (v - U v))
  rw [map_add, map_smul, map_smul, hU v]
  module

/-- A full angle `π` produces the exact swap, and the partial angle
uses the actual negative eigenspace of that swap. -/
def angleColumn (A : ℝ → ℝ) (v : K.E) (t : ℝ) : K.E :=
  column U (wave (-Real.pi) (A t)) v

theorem angleColumn_zero (A : ℝ → ℝ) (v : K.E) {t : ℝ} (ht : A t = 0) :
    angleColumn U A v t = v := by
  rw [angleColumn, ht]
  simpa only [wave, mul_zero, Complex.ofReal_zero, Complex.exp_zero] using column_one U v

theorem angleColumn_one (A : ℝ → ℝ) (v : K.E) {t : ℝ} (ht : A t = 1) :
    angleColumn U A v t = U v := by
  have he : wave (-Real.pi) 1 = -1 := by
    rw [wave, mul_one, Complex.ofReal_neg, mul_neg, Complex.exp_neg,
      mul_comm Complex.I, Complex.exp_pi_mul_I]
    norm_num
  rw [angleColumn, ht, he]
  exact column_neg_one U v

theorem angleColumn_hasDerivAt (hU : Function.Involutive U) {A : ℝ → ℝ} {t b : ℝ}
    (hA : HasDerivAt A b t) (v : K.E) :
    HasDerivAt (angleColumn U A v)
      (((-Complex.I) * (Real.pi * b : ℝ)) • negativePart U (angleColumn U A v t)) t := by
  let q (s : ℝ) := wave (-Real.pi) (A s)
  let d : ℂ := (-Complex.I) * (Real.pi * b : ℝ)
  have hq : HasDerivAt q (q t * d) t := by
    have h := (((hA.const_mul (-Real.pi)).ofReal_comp).const_mul Complex.I).cexp
    have hd : d = Complex.I * ((-Real.pi * b : ℝ) : ℂ) := by
      dsimp [d]
      push_cast
      ring
    rw [hd]
    exact h
  have h₁ := (((hasDerivAt_const t (1 : ℂ)).add hq).div_const 2).smul_const v
  have h₂ := (((hasDerivAt_const t (1 : ℂ)).sub hq).div_const 2).smul_const (U v)
  have h := h₁.add h₂
  change HasDerivAt (fun s => column U (q s) v)
    (d • negativePart U (column U (q t) v)) t
  rw [negativePart_column U hU]
  have hd : d • (q t • negativePart U v) =
      ((0 + q t * d) / 2) • v + ((0 - q t * d) / 2) • U v := by
    change d • (q t • ((1 / 2 : ℂ) • (v - U v))) =
      ((0 + q t * d) / 2) • v + ((0 - q t * d) / 2) • U v
    module
  rw [hd]
  exact h

/-- Absolute work on an actual continuous unit column is controlled
by the total variation of the scalar drive envelope. -/
theorem absoluteWork_le (hU : Function.Involutive U) {hbar a b : ℝ}
    (hh : 0 ≤ hbar) (hab : a ≤ b) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (v : ℝ → K.E) (hv : ContinuousOn v (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖v t‖ = 1) :
    let g := fun t => |(ev (v t) (deriv (drive U hbar φ) t)).re|
    IntervalIntegrable g volume a b ∧
      (∫ t in a..b, g t) ≤ Real.pi * hbar * ∫ t in a..b, |deriv φ t| := by
  have hd (t : ℝ) : deriv (drive U hbar φ) t =
      (Real.pi * hbar * deriv φ t) • negativePart U :=
    (drive_hasDerivAt U hbar ((hφ.differentiable (by norm_num) t).hasDerivAt)).deriv
  have hc : Continuous (deriv φ) := ((hφ.deriv' (n := 0))).continuous
  let g := fun t => |(ev (v t) (deriv (drive U hbar φ) t)).re|
  have hg : ContinuousOn g (Icc a b) := by
    have hd' : Continuous (deriv (drive U hbar φ)) := by
      rw [show deriv (drive U hbar φ) = fun t => (Real.pi * hbar * deriv φ t) • negativePart U
        from funext hd]
      exact (continuous_const.mul hc).smul continuous_const
    exact Complex.continuous_re.continuousOn.comp
      (hv.inner (hd'.continuousOn.clm_apply hv)) (mapsTo_univ _ _) |>.abs
  have hgi := hg.intervalIntegrable_of_Icc (μ := volume) hab
  refine ⟨hgi, ?_⟩
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab hgi
    ((continuous_const.mul hc.abs).intervalIntegrable a b)
  intro t ht
  have hbound : ‖deriv (drive U hbar φ) t‖ ≤ Real.pi * hbar * |deriv φ t| := by
    rw [hd]
    exact drive_norm_le U hU hh (deriv φ) t
  calc
    g t ≤ ‖ev (v t) (deriv (drive U hbar φ) t)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v t‖ * ‖deriv (drive U hbar φ) t (v t)‖ := norm_inner_le_norm _ _
    _ ≤ Real.pi * hbar * |deriv φ t| := by
      rw [hn t ht, one_mul]
      have hn' := (deriv (drive U hbar φ) t).le_opNorm (v t)
      rw [hn t ht, mul_one] at hn'
      exact hn'.trans hbound

end QG.Scalar.Binding.ReceiptPulsePath
