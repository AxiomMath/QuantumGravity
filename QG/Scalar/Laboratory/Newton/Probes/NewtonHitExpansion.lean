import QG.Scalar.Integration.LocalTests.RegisteredHitExpansion

/-! Subset expansion of the position-space product along a complex affine line. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.RadialDelay QG.Scalar.Integration.RegisteredNearby
open private hitPositionLeg_quasiMeasurePreserving from QG.Scalar.Integration.LocalTests.RegisteredHitExpansion

set_option autoImplicit false

private theorem prod_affine {n : ℕ} (a b : Fin n → ℂ) (z : ℂ) :
    (∏ i, (z * a i + b i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        z ^ S.card * ∏ i, if i ∈ S then a i else b i := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hMixed : (∏ i, if i ∈ S then a i else b i) =
      (∏ i ∈ S, a i) * ∏ i ∈ Finset.univ \ S, b i := by
    simpa only [Finset.piecewise, Finset.univ_inter] using
      Finset.prod_piecewise Finset.univ S a b
  rw [hMixed, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]

/-- Each subset contributes the product with `p` in its selected slots and
`q` elsewhere, weighted by the corresponding power of `z`. -/
theorem newton_hit_product_expansion {n : ℕ} (p q : HitLeg) (z : ℂ) :
    hitProduct (fun _ : Fin n => z • p + q) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        z ^ S.card • hitProduct (fun i => if i ∈ S then p else q) := by
  let U := (Finset.univ : Finset (Fin n)).powerset
  let mixed (S : Finset (Fin n)) (i : Fin n) := if i ∈ S then p else q
  apply PiLp.ext
  intro s
  change (hitProduct (fun _ : Fin n => z • p + q)) s =
    (WithLp.ofLp (∑ S ∈ U, z ^ S.card • hitProduct (mixed S))) s
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply]
  apply Lp.ext
  have hInput (i : Fin n) : ∀ᵐ x : Position n ∂volume,
      (z • p + q) (s i) (positionLeg x i) =
        z * p (s i) (positionLeg x i) + q (s i) (positionLeg x i) := by
    have hAdd := (hitPositionLeg_quasiMeasurePreserving i).ae
      (Lp.coeFn_add (z • p (s i)) (q (s i)))
    have hSmul := (hitPositionLeg_quasiMeasurePreserving i).ae (Lp.coeFn_smul z (p (s i)))
    filter_upwards [hAdd, hSmul] with x hxAdd hxSmul
    rw [PiLp.add_apply, PiLp.smul_apply, hxAdd, Pi.add_apply, hxSmul, Pi.smul_apply, smul_eq_mul]
  have hTerm (S : Finset (Fin n)) : ∀ᵐ x : Position n ∂volume,
      (z ^ S.card • hitProduct (mixed S) s) x =
        z ^ S.card * ∏ i, if i ∈ S then p (s i) (positionLeg x i) else q (s i) (positionLeg x i) := by
    filter_upwards [Lp.coeFn_smul (z ^ S.card) (hitProduct (mixed S) s),
      hitProduct_ae (mixed S) s] with x hSmul hMixed
    rw [hSmul, Pi.smul_apply, smul_eq_mul, hMixed]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [mixed, ite_eq_left hi]
    · simp only [mixed, ite_eq_right hi]
  filter_upwards [hitProduct_ae (fun _ : Fin n => z • p + q) s, ae_all_iff.mpr hInput,
    Lp.coeFn_fun_finsetSum U (fun S => z ^ S.card • hitProduct (mixed S) s),
    (Finset.eventually_all U).mpr (fun S _ => hTerm S)] with x hProduct hSlots hSum hTerms
  rw [hProduct, hSum]
  simp only [hSlots]
  exact (prod_affine (fun i => p (s i) (positionLeg x i)) (fun i => q (s i) (positionLeg x i)) z).trans
    (Finset.sum_congr rfl fun S hS => (hTerms S hS).symm)

end QG.Scalar.Laboratory
