import QG.Scalar.Measurements.NullFaces.Operators.FaceReplacingComparison

/-! The two signed quadrature orientations supply the clipping comparison
once the ordinary product sum is identified with the passive derivative. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Spectral QG.Witness

set_option maxHeartbeats 850000 in
/-- Two finite-family operator bounds on the common cut give the exact
weighted error required by the existing clipping and Duhamel argument. -/
def faceFixedCutSwapGenerator_of_weighted_families {H K Y : Hilbert}
    {ι : Type} [Fintype ι] (J : Split H K Y)
    (left : Bool → ι → Spectrum H) (right : Bool → ι → Spectrum K)
    (U : ℝ → Unitary Y Y) (P : Op Y) (hP : P * P = P) (O : Op Y) (hO : IsSelfAdjoint O)
    (hDerivative : ∀ v, P v = v → ∀ t, HasDerivAt (fun q => U q v) (Complex.I • O (U t v)) t)
    (T X : Bool → ι → Op Y)
    (hOrd : ∀ v, P v = v → O v = (∑ i, T false i v) - ∑ i, T true i v)
    (hX : ∀ j i v, P v = v →
      Graph ((faceJointQuadratureSpectrum J (left j i) (right j i)).mult faceQuadratureProduct) v (X j i v))
    (η : Bool → ℝ) (hη : ∀ j, ‖(∑ i, (T j i - X j i)) * P‖ ≤ η j) :
    FaceFixedCutSwapGenerator U P
      (fun n => faceClippedGenerator J (Finset.univ : Finset (Bool × ι))
        (fun p => left p.1 p.2) (fun p => right p.1 p.2) (fun p => if p.1 then -1 else 1) n)
      (η false + η true) := by
  let coeff (p : Bool × ι) : ℝ := if p.1 then -1 else 1
  let A (j : Bool) : Op Y := ∑ i, (T j i - X j i)
  have hSum (v : Y.E) :
      (∑ p : Bool × ι, (coeff p : ℂ) • X p.1 p.2 v) = (∑ i, X false i v) - ∑ i, X true i v := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ i, ((-1 : ℝ) : ℂ) • X true i v) + (∑ i, ((1 : ℝ) : ℂ) • X false i v) = _
    simp only [Complex.ofReal_neg, Complex.ofReal_one, one_smul, neg_one_smul, Finset.sum_neg_distrib]
    abel
  have hProducts (p : ↥(Finset.univ : Finset (Bool × ι))) : ∃ M ≥ 0, ∀ v, P v = v →
      ∃ z, Graph ((faceJointQuadratureSpectrum J (left p.val.1 p.val.2) (right p.val.1 p.val.2)).mult
        faceQuadratureProduct) v z ∧ ‖z‖ ≤ M * ‖v‖ :=
    ⟨‖X p.val.1 p.val.2‖, norm_nonneg _, fun v hv =>
      ⟨X p.val.1 p.val.2 v, hX p.val.1 p.val.2 v hv, (X p.val.1 p.val.2).le_opNorm v⟩⟩
  refine faceFixedCutSwapGenerator_of_productGraphs J (Finset.univ : Finset (Bool × ι))
    (fun p => left p.1 p.2) (fun p => right p.1 p.2) coeff U P hP O hO hDerivative hProducts ?_
  intro v hv z hz
  have he (p : ↥(Finset.univ : Finset (Bool × ι))) : z p = X p.val.1 p.val.2 v :=
    graphUnique (hz p) (hX p.val.1 p.val.2 v hv)
  have hrewrite : O v - ∑ p : ↥(Finset.univ : Finset (Bool × ι)), (coeff p : ℂ) • z p =
      ((A false - A true) * P) v := by
    simp only [he]
    have hs := Finset.sum_attach (Finset.univ : Finset (Bool × ι))
      (fun p => (coeff p : ℂ) • X p.1 p.2 v)
    rw [Finset.attach_eq_univ] at hs
    rw [hOrd v hv, hs, hSum, mul_apply_eq_comp, hv]
    simp only [A, sub_apply, sum_apply, Finset.sum_sub_distrib]
    abel
  have hbound : ‖(A false - A true) * P‖ ≤ η false + η true := by
    rw [sub_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hη false) (hη true))
  rw [hrewrite]
  exact ((A false - A true) * P).le_of_opNorm_le hbound v

end QG.Scalar.Laboratory
