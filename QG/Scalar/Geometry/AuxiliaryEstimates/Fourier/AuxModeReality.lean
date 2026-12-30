import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

/-! The normalized products and analytic coefficient lifts preserve real Fourier densities. -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

def ModeConjugateSymmetric (f : ModeDensity) : Prop :=
  ∀ l, ∀ᵐ k ∂volume, f (-l) (-k) = star (f l k)

private theorem modePair_reality {f g : ModeDensity} (hf : ModeConjugateSymmetric f)
    (hg : ModeConjugateSymmetric g) (l m : ℤ) (k : Space3) :
    modePair f g (-l) (-m) (-k) = star (modePair f g l m k) := by
  simp only [modePair, convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_neg_eq_self (μ := (volume : Measure Space3))
    (fun y => f (-m) y * g (-l - -m) (-k - y))]
  simp only [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  have h := ((volume : Measure Space3).measurePreserving_sub_left k).quasiMeasurePreserving.ae (hg (l - m))
  filter_upwards [hf m, h] with y hy hy'
  change g (-(l - m)) (-(k - y)) = star (g (l - m) (k - y)) at hy'
  rw [show -l - -m = -(l - m) by ring, show -k - -y = -(k - y) by abel, hy, hy']
  simp only [Complex.star_def, map_mul]

theorem modeProduct_reality {f g : ModeDensity} (hf : ModeConjugateSymmetric f)
    (hg : ModeConjugateSymmetric g) : ModeConjugateSymmetric (modeProduct f g) := by
  intro l
  refine Eventually.of_forall fun k => ?_
  unfold modeProduct
  rw [tsum_star, ← (Equiv.neg ℤ).tsum_eq (fun m => modePair f g (-l) m (-k))]
  exact tsum_congr fun m => modePair_reality hf hg l m k

theorem modeRealScale_reality {f : ModeDensity} (hf : ModeConjugateSymmetric f) (c : ℝ) :
    ModeConjugateSymmetric (fun l k => (c : ℂ) * f l k) := by
  intro l
  filter_upwards [hf l] with k hk
  simp only [hk, Complex.star_def, map_mul, Complex.conj_ofReal]

theorem modeMonomial_reality {n : ℕ} {f : Fin (n + 1) → ModeDensity}
    (hf : ∀ i, ModeConjugateSymmetric (f i)) : ModeConjugateSymmetric (modeMonomial n f) := by
  induction n with
  | zero => exact hf 0
  | succ n ih =>
    exact modeRealScale_reality (modeProduct_reality (hf 0) (ih (fun i => hf i.succ))) auxFourierNormalization

theorem modeTaylorSeries_reality {ι : Type*} [Fintype ι] (a : TaylorWord ι → ℝ) {f : ι → ModeDensity}
    (hf : ∀ i, ModeConjugateSymmetric (f i)) : ModeConjugateSymmetric (modeTaylorSeries a f) := by
  intro l
  have h (w : TaylorWord ι) : ModeConjugateSymmetric (modeTaylorTerm a f w) :=
    modeRealScale_reality (modeMonomial_reality (fun i => hf (w.2 i))) (a w)
  filter_upwards [ae_all_iff.mpr (fun w => h w l)] with k hk
  unfold modeTaylorSeries
  rw [tsum_star]
  exact tsum_congr hk

end QG.Scalar.Geometry.AuxiliaryPrice
