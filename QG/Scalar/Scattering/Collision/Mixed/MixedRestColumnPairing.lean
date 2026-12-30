import QG.Scalar.Scattering.Collision.Mixed.MixedRestColumnDressing

/-! The vector-valued angular action is the right composition of the incident operator. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
namespace BoundedFibreKernel

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (μ : Measure X) [IsFiniteMeasure μ]

omit [CompleteSpace H] [IsFiniteMeasure μ] in
private theorem integrable_columnPair (f : Lp H 2 μ) (g : Lp ℂ 2 μ) :
    Integrable (fun x => g x • f x) μ :=
  ((Lp.memLp g).norm.integrable_mul (Lp.memLp f).norm).mono'
    ((Lp.aestronglyMeasurable g).smul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => (norm_smul (g x) (f x)).le)

/-- Integrate a vector column against an incident angular test packet. -/
def columnPair (f : Lp H 2 μ) (g : Lp ℂ 2 μ) : H :=
  ∫ x, g x • f x ∂μ

open private norm_sq_L2_eq_integral from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionVariable

omit [CompleteSpace H] [IsFiniteMeasure μ] in
theorem norm_columnPair_le (f : Lp H 2 μ) (g : Lp ℂ 2 μ) :
    ‖columnPair μ f g‖ ≤ ‖g‖ * ‖f‖ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr (by norm_num)) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ fun _ => norm_nonneg _)
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp g).norm)
    (by simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp f).norm)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at h
  rw [← norm_sq_L2_eq_integral g, ← norm_sq_L2_eq_integral f,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  exact (norm_integral_le_of_norm_le ((Lp.memLp g).norm.integrable_mul (Lp.memLp f).norm)
    (ae_of_all _ fun x => (norm_smul (g x) (f x)).le)).trans h

/-- Continuous synthesis of an outgoing vector from the incident packet. -/
def columnSynthesis (f : Lp H 2 μ) : Lp ℂ 2 μ →L[ℂ] H := by
  let L : Lp ℂ 2 μ →ₗ[ℂ] H :=
    { toFun := columnPair μ f
      map_add' := fun g h => by
        unfold columnPair
        calc
          _ = ∫ x, (g x + h x) • f x ∂μ :=
            integral_congr_ae ((Lp.coeFn_add g h).mono fun _ hx => by rw [hx, Pi.add_apply])
          _ = _ := by
            simp_rw [add_smul]
            exact integral_add (integrable_columnPair μ f g) (integrable_columnPair μ f h)
      map_smul' := fun a g => by
        unfold columnPair
        calc
          _ = ∫ x, a • (g x • f x) ∂μ := integral_congr_ae ((Lp.coeFn_smul a g).mono
            fun _ hx => by rw [hx, Pi.smul_apply, smul_assoc])
          _ = _ := integral_smul a _ }
  exact L.mkContinuous ‖f‖ fun g => (norm_columnPair_le μ f g).trans_eq (mul_comm ..)

private def columnPairApply (g : Lp ℂ 2 μ) : Lp H 2 μ →L[ℂ] H := by
  let L : Lp H 2 μ →ₗ[ℂ] H :=
    { toFun := fun f => columnPair μ f g
      map_add' := fun f h => by
        unfold columnPair
        calc
          _ = ∫ x, g x • (f x + h x) ∂μ :=
            integral_congr_ae ((Lp.coeFn_add f h).mono fun _ hx => by rw [hx, Pi.add_apply])
          _ = _ := by
            simp_rw [smul_add]
            exact integral_add (integrable_columnPair μ f g) (integrable_columnPair μ h g)
      map_smul' := fun a f => by
        unfold columnPair
        calc
          _ = ∫ x, a • (g x • f x) ∂μ := integral_congr_ae ((Lp.coeFn_smul a f).mono
            fun _ hx => by rw [hx, Pi.smul_apply, smul_comm (g _) a])
          _ = _ := integral_smul a _ }
  exact L.mkContinuous ‖g‖ fun f => norm_columnPair_le μ f g

set_option maxHeartbeats 600000 in
/-- Kernel action on the column composes its synthesis on the right with
the scalar angular operator, with the same phase and spin measure. -/
theorem columnPair_columnOperator (K : BoundedFibreKernel X) (f : Lp H 2 μ) (g : Lp ℂ 2 μ) :
    columnPair μ (K.columnOperator μ f) g = columnPair μ f (K.operator μ g) := by
  let F (x y : X) := (K.value y x * g x) • f y
  have hf := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg := (Lp.memLp g).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hF : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine ((hg.norm.mul_prod hf.norm).const_mul K.bound).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((K.measurable.comp measurable_swap).aestronglyMeasurable.mul
        hg.aestronglyMeasurable.comp_fst).smul hf.aestronglyMeasurable.comp_snd)
    · change ‖(K.value z.2 z.1 * g z.1) • f z.2‖ ≤ K.bound * (‖g z.1‖ * ‖f z.2‖)
      rw [norm_smul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (K.entry_le z.2 z.1) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [K.columnOperator_ae_eq μ f] with x hx
      change g x • (K.columnOperator μ f) x = _
      rw [hx, actColumn, ← integral_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change g x • (K.value y x • f y) = (K.value y x * g x) • f y
        rw [smul_smul, mul_comm]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [K.operator_ae_eq μ g] with y hy
      change (∫ x, (K.value y x * g x) • f y ∂μ) = (K.operator μ g) y • f y
      rw [hy, act, integral_smul_const]

local notation "LeftOp" => (Lp H 2 μ →L[ℂ] Lp H 2 μ)
local notation "RightOp" => (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)

set_option maxHeartbeats 1800000 in
/-- The equality for one incidence kernel extends to its signed
exponential without changing the angular integration order. -/
theorem columnPair_exp_columnOperator (K : BoundedFibreKernel X) (s : ℝ)
    (f : Lp H 2 μ) (g : Lp ℂ 2 μ) :
    columnPair μ (exp (s • (Complex.I • K.columnOperator μ)) f) g =
      columnPair μ f (exp (s • (Complex.I • K.operator μ)) g) := by
  let : NormedAlgebra ℚ LeftOp := NormedAlgebra.restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ RightOp := NormedAlgebra.restrictScalars ℚ ℂ _
  let L : LeftOp := s • (Complex.I • K.columnOperator μ)
  let R : RightOp := s • (Complex.I • K.operator μ)
  have h₁ (u : Lp H 2 μ) (v : Lp ℂ 2 μ) : columnPair μ (L u) v = columnPair μ u (R v) := by
    have h := columnPair_columnOperator μ K u v
    change columnPair μ ((s : ℂ) • (Complex.I • (K.columnOperator μ u))) v =
      columnPair μ u ((s : ℂ) • (Complex.I • (K.operator μ v)))
    change columnPairApply μ v ((s : ℂ) • (Complex.I • (K.columnOperator μ u))) =
      columnSynthesis μ u ((s : ℂ) • (Complex.I • (K.operator μ v)))
    simp only [map_smul]
    exact congrArg (fun z : H => (s : ℂ) • Complex.I • z) h
  have hpow (n : ℕ) (u : Lp H 2 μ) (v : Lp ℂ 2 μ) :
      columnPair μ ((L^n) u) v = columnPair μ u ((R^n) v) := by
    induction n generalizing u v with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' L, pow_succ R]
      exact (h₁ ((L^n) u) v).trans (ih u (R v))
  let evalL := (columnPairApply μ g).comp (ContinuousLinearMap.apply ℂ (Lp H 2 μ) f)
  let evalR := (columnSynthesis μ f).comp (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) g)
  have hL : HasSum (fun n => (↑n.factorial : ℂ)⁻¹ • columnPairApply μ g ((L^n) f))
      (columnPairApply μ g (exp L f)) := by
    convert ((exp_series_hasSum_exp' (𝕂 := ℂ) L).map evalL evalL.continuous) using 1
    · funext n
      change (↑n.factorial : ℂ)⁻¹ • evalL (L^n) = evalL ((↑n.factorial : ℂ)⁻¹ • L^n)
      exact (evalL.map_smul _ _).symm
    · rfl
  have hR : HasSum (fun n => (↑n.factorial : ℂ)⁻¹ • columnSynthesis μ f ((R^n) g))
      (columnSynthesis μ f (exp R g)) := by
    convert ((exp_series_hasSum_exp' (𝕂 := ℂ) R).map evalR evalR.continuous) using 1
    · funext n
      change (↑n.factorial : ℂ)⁻¹ • evalR (R^n) = evalR ((↑n.factorial : ℂ)⁻¹ • R^n)
      exact (evalR.map_smul _ _).symm
    · rfl
  have hEq : (fun n => (↑n.factorial : ℂ)⁻¹ • columnPairApply μ g ((L^n) f)) =
      (fun n => (↑n.factorial : ℂ)⁻¹ • columnSynthesis μ f ((R^n) g)) :=
    funext fun n => congrArg ((↑n.factorial : ℂ)⁻¹ • ·) (hpow n f g)
  rw [hEq] at hL
  change columnPairApply μ g (exp L f) = columnSynthesis μ f (exp R g)
  exact hL.unique hR

end BoundedFibreKernel
end QG.Scalar.Scattering
