import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxTranslationGraph

/-! Convolution and the coefficient Taylor series commute with physical translations. -/

noncomputable section
open MeasureTheory
open scoped Convolution InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem translationPhase_mul (Q : ℝ) (x k a : Space3) (l m : ℤ) :
    cis ((m : ℝ) * (Q * x 2) + ⟪a,x⟫_ℝ) *
      cis (((l - m : ℤ) : ℝ) * (Q * x 2) + ⟪k-a,x⟫_ℝ) =
      cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ) := by
  have hcis (u v : ℝ) : cis (u + v) = cis u * cis v := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [← hcis, inner_sub_left, Int.cast_sub]
  congr 1
  ring

theorem physicalTranslateModes_modeProduct (Q : ℝ) (x : Space3) (f g : ModeDensity) :
    physicalTranslateModes Q x (modeProduct f g) =
      modeProduct (physicalTranslateModes Q x f) (physicalTranslateModes Q x g) := by
  funext l k
  unfold physicalTranslateModes modeProduct
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  change cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ) * (∫ a, f m a * g (l-m) (k-a)) =
    ∫ a, physicalTranslateModes Q x f m a * physicalTranslateModes Q x g (l-m) (k-a)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  simp only [physicalTranslateModes]
  rw [← translationPhase_mul Q x k a l m]
  ring

theorem physicalTranslateModes_modeMonomial (Q : ℝ) (x : Space3) (n : ℕ)
    (f : Fin (n + 1) → ModeDensity) :
    physicalTranslateModes Q x (modeMonomial n f) =
      modeMonomial n (fun i => physicalTranslateModes Q x (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext l k
    change cis ((l : ℝ) * (Q * x 2) + ⟪k,x⟫_ℝ) *
      ((auxFourierNormalization : ℂ) * modeProduct (f 0) (modeMonomial n (fun i => f i.succ)) l k) = _
    rw [mul_left_comm]
    change (auxFourierNormalization : ℂ) *
      physicalTranslateModes Q x (modeProduct (f 0) (modeMonomial n (fun i => f i.succ))) l k = _
    rw [physicalTranslateModes_modeProduct Q x, ih]
    rfl

theorem physicalTranslateModes_modeTaylorSeries {ι : Type*} (Q : ℝ) (x : Space3)
    (a : TaylorWord ι → ℝ) (f : ι → ModeDensity) :
    physicalTranslateModes Q x (modeTaylorSeries a f) =
      modeTaylorSeries a (fun i => physicalTranslateModes Q x (f i)) := by
  funext l k
  unfold physicalTranslateModes modeTaylorSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  unfold modeTaylorTerm
  rw [mul_left_comm]
  change (a w : ℂ) * physicalTranslateModes Q x (modeMonomial w.1 (fun i => f (w.2 i))) l k = _
  rw [physicalTranslateModes_modeMonomial]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
