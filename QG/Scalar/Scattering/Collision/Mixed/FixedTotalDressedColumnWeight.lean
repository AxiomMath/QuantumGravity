import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalDuhamelWeights

/-! Output occupation weights commute with the signed angular dressing. -/

noncomputable section
open Filter MeasureTheory NormedSpace
open scoped ENNReal

namespace QG.Scalar.Scattering
namespace BoundedFibreKernel

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (μ : Measure X) [IsFiniteMeasure μ]

/-- A bounded operator on outgoing states passes through the exact angular action. -/
theorem compLp_columnOperator (K : BoundedFibreKernel X)
    (D : H →L[ℂ] H) (f : Lp H 2 μ) :
    D.compLp (K.columnOperator μ f) = K.columnOperator μ (D.compLp f) := by
  apply Lp.ext
  filter_upwards [D.coeFn_compLp (K.columnOperator μ f), K.columnOperator_ae_eq μ f,
    K.columnOperator_ae_eq μ (D.compLp f)] with x hD hK hKD
  change (D.compLp (K.columnOperator μ f)) x = _ at hD
  rw [hD, hK, hKD, actColumn, actColumn]
  have hInt : Integrable (fun y => K.value y x • f y) μ := by
    have hf := (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine (hf.norm.const_mul K.bound).mono' ?_ ?_
    · exact (K.measurable.comp (measurable_id.prodMk measurable_const :
        Measurable fun y => (y,x))).aestronglyMeasurable.smul hf.aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (K.entry_le y x) (norm_nonneg _)
  rw [← D.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [D.coeFn_compLp f] with y hy
  rw [hy, map_smul]

/-- The angular exponential at either signed endpoint preserves the same
output intertwining as its generator. -/
theorem compLp_exp_columnOperator (K : BoundedFibreKernel X)
    (D : H →L[ℂ] H) (f : Lp H 2 μ) (s : ℝ) :
    D.compLp (exp (s • (Complex.I • K.columnOperator μ)) f) =
      exp (s • (Complex.I • K.columnOperator μ)) (D.compLp f) := by
  let : NormedAlgebra ℚ (Lp H 2 μ →L[ℂ] Lp H 2 μ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let L : Lp H 2 μ →L[ℂ] Lp H 2 μ := s • (Complex.I • K.columnOperator μ)
  let D' := D.compLpL 2 μ
  have hL (g : Lp H 2 μ) : D' (L g) = L (D' g) := by
    change D' ((s : ℂ) • (Complex.I • K.columnOperator μ g)) =
      (s : ℂ) • (Complex.I • K.columnOperator μ (D' g))
    simp only [map_smul]
    rw [show D' (K.columnOperator μ g) = K.columnOperator μ (D' g) from
      K.compLp_columnOperator μ D g]
  have hpow (n : ℕ) : D' ((L^n) f) = (L^n) (D' f) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' L]
      exact (hL ((L^n) f)).trans (congrArg L ih)
  let evalL := D'.comp (ContinuousLinearMap.apply ℂ (Lp H 2 μ) f)
  let evalR := ContinuousLinearMap.apply ℂ (Lp H 2 μ) (D' f)
  have hleft := (exp_series_hasSum_exp' (𝕂 := ℂ) L).map evalL evalL.continuous
  have hright := (exp_series_hasSum_exp' (𝕂 := ℂ) L).map evalR evalR.continuous
  have hterm (n : ℕ) :
      evalL ((↑n.factorial : ℂ)⁻¹ • L^n) = evalR ((↑n.factorial : ℂ)⁻¹ • L^n) := by
    rw [map_smul, map_smul]
    exact congrArg ((↑n.factorial : ℂ)⁻¹ • ·) (hpow n)
  have hEq : (evalL ∘ (fun n : ℕ => (↑n.factorial : ℂ)⁻¹ • L^n)) =
      (evalR ∘ (fun n : ℕ => (↑n.factorial : ℂ)⁻¹ • L^n)) := funext hterm
  rw [hEq] at hleft
  exact hleft.unique hright

end BoundedFibreKernel

open ScalarModel Set
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel

set_option maxHeartbeats 800000 in
/-- A bare exit encoded in the positive occupation weight dresses on the
original incident phase and spin measure and decodes to the exact endpoint. -/
theorem fixedTotalDressedPhysicalMixedColumn_decode
    (A : CollisionData) (c : Constants) (profile : ℝ → ℝ)
    (hprofile : ContinuousOn profile (Ioi 0)) (P : futureCone) (s : ℝ)
    {α : ℝ} (hα : 0 ≤ α) (g : ExitColumn)
    (hg : (fixedTotalWeightDecode α hα).compLp g =
      fixedTotalPhysicalMixedColumnLp A c P) :
    (fixedTotalWeightDecode α hα).compLp
      (exp (s • (Complex.I •
        (trialMixedRestFibreKernel A c profile hprofile P).columnOperator angularPhase)) g) =
      fixedTotalDressedPhysicalMixedColumn A c profile hprofile P s := by
  let K := trialMixedRestFibreKernel A c profile hprofile P
  have he := K.compLp_exp_columnOperator angularPhase (fixedTotalWeightDecode α hα) g s
  refine he.trans ?_
  exact congrArg (fun v : ExitColumn =>
    exp (s • (Complex.I • K.columnOperator angularPhase)) v) hg

end QG.Scalar.Scattering
