import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeTranslationGraph

/-! Convolution and the coefficient Taylor series commute with independent phase and spatial translations. -/

noncomputable section
open MeasureTheory
open scoped Convolution InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

private theorem translationPhase_mul (x : ℝ × Space3) (k a : Space3) (l m : ℤ) :
    cis ((m : ℝ) * x.1 + ⟪a,x.2⟫_ℝ) *
      cis (((l - m : ℤ) : ℝ) * x.1 + ⟪k-a,x.2⟫_ℝ) =
      cis ((l : ℝ) * x.1 + ⟪k,x.2⟫_ℝ) := by
  have hcis (u v : ℝ) : cis (u + v) = cis u * cis v := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [← hcis, inner_sub_left, Int.cast_sub]
  congr 1
  ring

theorem envelopeTranslateModes_modeProduct  (x : ℝ × Space3) (f g : ModeDensity) :
    envelopeTranslateModes x (modeProduct f g) =
      modeProduct (envelopeTranslateModes x f) (envelopeTranslateModes x g) := by
  funext l k
  unfold envelopeTranslateModes modeProduct
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  change cis ((l : ℝ) * x.1 + ⟪k,x.2⟫_ℝ) * (∫ a, f m a * g (l-m) (k-a)) =
    ∫ a, envelopeTranslateModes x f m a * envelopeTranslateModes x g (l-m) (k-a)
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun a => ?_
  simp only [envelopeTranslateModes]
  rw [← translationPhase_mul x k a l m]
  ring

theorem envelopeTranslateModes_modeMonomial  (x : ℝ × Space3) (n : ℕ)
    (f : Fin (n + 1) → ModeDensity) :
    envelopeTranslateModes x (modeMonomial n f) =
      modeMonomial n (fun i => envelopeTranslateModes x (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext l k
    change cis ((l : ℝ) * x.1 + ⟪k,x.2⟫_ℝ) *
      ((auxFourierNormalization : ℂ) * modeProduct (f 0) (modeMonomial n (fun i => f i.succ)) l k) = _
    rw [mul_left_comm]
    change (auxFourierNormalization : ℂ) *
      envelopeTranslateModes x (modeProduct (f 0) (modeMonomial n (fun i => f i.succ))) l k = _
    rw [envelopeTranslateModes_modeProduct x, ih]
    rfl

theorem envelopeTranslateModes_modeTaylorSeries {ι : Type*}  (x : ℝ × Space3)
    (a : TaylorWord ι → ℝ) (f : ι → ModeDensity) :
    envelopeTranslateModes x (modeTaylorSeries a f) =
      modeTaylorSeries a (fun i => envelopeTranslateModes x (f i)) := by
  funext l k
  unfold envelopeTranslateModes modeTaylorSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro w
  unfold modeTaylorTerm
  rw [mul_left_comm]
  change (a w : ℂ) * envelopeTranslateModes x (modeMonomial w.1 (fun i => f (w.2 i))) l k = _
  rw [envelopeTranslateModes_modeMonomial]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
