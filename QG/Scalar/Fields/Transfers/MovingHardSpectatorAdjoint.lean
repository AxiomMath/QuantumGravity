import QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Adjunction of the actual all-spectator translation average. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace FourierTransform

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private hardSpectatorAverage_integrable from QG.Scalar.Fields.Transfers.MovingHardSpectatorAverage
open private hardSpectatorTransferMeasure hardSpectatorSignedDensity
  hardSpectatorAllTransfer hardSpectatorAllTransfer_measurable hardSpectatorListDensity_integrable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorProduct
open private hardSpectatorPositionBump hardSpectatorCycles hardSpectatorFourierBump
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorCutoff

variable {a l : ℕ}

private theorem hardSpectatorDisplacement_neg (q : Shell l) :
    hardSpectatorDisplacement a (-q) = -hardSpectatorDisplacement a q := by
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin (a+1) ⊕ Fin l ≃ Fin ((a+1)+l)).surjective i
  cases i with
  | inl i =>
    simp only [hardSpectatorDisplacement, finSumFinEquiv_apply_left, Fin.append_left,
      Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]
  | inr i => simp [hardSpectatorDisplacement]

private theorem hardSpectatorTranslate_neg (q : Shell l) (u : HardSpectatorL2 a l) :
    hardSpectatorTranslate a q (hardSpectatorTranslate a (-q) u) = u := by
  apply Lp.ext
  filter_upwards [hardSpectatorTranslate_ae a q (hardSpectatorTranslate a (-q) u),
    (hardSpectatorShift_preserving a q).quasiMeasurePreserving.ae
      (hardSpectatorTranslate_ae a (-q) u)] with k h₁ h₂
  rw [h₁]
  change hardSpectatorTranslate a (-q) u (hardSpectatorShift a q k) =
    u (hardSpectatorShift a (-q) (hardSpectatorShift a q k)) at h₂
  rw [Function.comp_apply, h₂]
  simp [hardSpectatorShift, hardSpectatorDisplacement_neg]

private theorem hardSpectatorTranslate_inner (q : Shell l) (u v : HardSpectatorL2 a l) :
    ⟪hardSpectatorTranslate a q u, v⟫_ℂ =
      ⟪u, hardSpectatorTranslate a (-q) v⟫_ℂ := by
  simpa only [hardSpectatorTranslate_neg] using
    (hardSpectatorTranslate a q).inner_map_map u (hardSpectatorTranslate a (-q) v)

/-- With a measure-preserving reversal on the original transfer
parameters, the averaged adjoint uses the reversed conjugate density. -/
theorem hardSpectatorAverage_adjoint {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} {w v : X → ℂ} {Q : X → Shell l} (hQ : Measurable Q)
    (hw : Integrable w ρ) (hv : Integrable v ρ) (e : X ≃ᵐ X)
    (he : MeasurePreserving e ρ ρ) (hQe : ∀ q, Q (e q) = -Q q)
    (hwe : ∀ q, v (e q) = conj (w q)) :
    (hardSpectatorAverage (a := a) hQ hw).adjoint = hardSpectatorAverage hQ hv := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪∫ q, w q • hardSpectatorTranslate a (Q q) z ∂ρ,u⟫_ℂ =
    ⟪z,∫ q, v q • hardSpectatorTranslate a (Q q) u ∂ρ⟫_ℂ
  rw [← inner_conj_symm, ← integral_inner (hardSpectatorAverage_integrable hQ hw z),
    ← integral_conj, ← integral_inner (hardSpectatorAverage_integrable hQ hv u)]
  conv_rhs =>
    rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    dsimp only
    rw [inner_smul_right, map_mul, hwe, hQe, inner_smul_right, ← inner_conj_symm,
      hardSpectatorTranslate_inner, Complex.conj_conj]

private theorem hardSpectatorAngularEta_reversal (q : Space3) :
    hardSpectatorAngularEta (-q) = conj (hardSpectatorAngularEta q) := by
  simp only [hardSpectatorAngularEta, SchwartzMap.fourier_coe, Real.fourier_eq',
    ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj]
    congr 1
    · simp only [inner_neg_right, mul_neg, map_mul, Complex.conj_ofReal,
        Complex.conj_I, Complex.ofReal_neg]
      congr 1
      ring
    · change hardSpectatorEta (hardSpectatorCycles x) =
        conj (hardSpectatorEta (hardSpectatorCycles x))
      exact (Complex.conj_ofReal _).symm

private theorem hardSpectatorDensity_reversal (r : ℝ) (q : Space3) :
    hardSpectatorDensity r (-q) = conj (hardSpectatorDensity r q) := by
  rw [hardSpectatorDensity, hardSpectatorDensity, norm_neg, map_mul,
    Complex.conj_ofReal, hardSpectatorAngularEta_reversal]

private theorem hardSpectatorSignedDensity_reversal (r : ℝ) (q : Space3) :
    hardSpectatorSignedDensity r (-q) = conj (hardSpectatorSignedDensity r q) := by
  by_cases hq : q = 0
  · simp [hardSpectatorSignedDensity, hq]
  · simp only [hardSpectatorSignedDensity, neg_eq_zero, hq, ite_false, map_neg,
      hardSpectatorDensity_reversal]

private theorem hardSpectatorTransferMeasure_neg :
    MeasurePreserving (fun q : Space3 => -q) hardSpectatorTransferMeasure
      hardSpectatorTransferMeasure := by
  refine ⟨measurable_neg, ?_⟩
  change Measure.map Neg.neg (Measure.dirac (0 : Space3) + volume) =
    Measure.dirac 0 + volume
  rw [Measure.map_add _ _ measurable_neg,
    Measure.map_dirac' measurable_neg, neg_zero, (Measure.measurePreserving_neg (volume : Measure Space3)).map_eq]

private def hardSpectatorReverse (l : ℕ) : Shell l ≃ᵐ Shell l where
  toFun q := -q
  invFun q := -q
  left_inv q := neg_neg q
  right_inv q := neg_neg q
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

private theorem hardSpectatorReverse_preserving (l : ℕ) :
    MeasurePreserving (hardSpectatorReverse l)
      (Measure.pi fun _ : Fin l => hardSpectatorTransferMeasure)
      (Measure.pi fun _ : Fin l => hardSpectatorTransferMeasure) := by
  have hσ : SigmaFinite hardSpectatorTransferMeasure := by
    unfold hardSpectatorTransferMeasure
    infer_instance
  exact measurePreserving_pi _ _ (fun _ => hardSpectatorTransferMeasure_neg)

/-- The actual cutoff on the full hard list is self-adjoint, including all
identity parts of the spectator factors and the original spin counting. -/
theorem hardSpectatorSeparatedProduct_selfAdjoint (a l : ℕ) (r : ℝ) :
    IsSelfAdjoint (hardSpectatorSeparatedProduct a l r) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  unfold hardSpectatorSeparatedProduct
  refine hardSpectatorAverage_adjoint (hardSpectatorAllTransfer_measurable r)
    (hardSpectatorListDensity_integrable l r) (hardSpectatorListDensity_integrable l r)
    (hardSpectatorReverse l) (hardSpectatorReverse_preserving l) ?_ ?_
  · intro q
    funext i
    exact smul_neg _ _
  · intro q
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => hardSpectatorSignedDensity_reversal r (q i)

end QG.Scalar.Fields
