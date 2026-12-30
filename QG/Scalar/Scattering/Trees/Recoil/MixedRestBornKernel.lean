import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight

/-! The isolated generator is affine in the profile, with its perturbation
given by the fixed unit-rest tree multiplied by the angular bump. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- The ordered tree divided by the positive mass parameter, evaluated in
the unit rest frame. Both external labels are the projected Cartesian slots. -/
def mixedRestBornKernel (c : Constants) : AngularKernel :=
  fun v u i j => c.mass ^ 2 •
    treeEntry c (opposite 1 u.val) (opposite 1 v.val) ![sc, .inl j] ![sc, .inl i]

/-- The mass-independent coefficient of the isolated generator adjustment. -/
def mixedRestBumpKernel (A : CollisionData) (c : Constants) : AngularKernel :=
  fun v u i j => A.bump ⟪u.val, v.val⟫_ℝ • mixedRestBornKernel c v u i j

private theorem opposite_eq_smul_unit (m : ℝ) (u : Angle) :
    opposite m u.val = m • opposite 1 u.val := by
  funext a
  fin_cases a <;> simp [opposite, smul_smul, div_eq_mul_inv]

theorem mixedRestTree_eq_massParameter_smul (c : Constants) {t : ℝ} (ht : 0 < t)
    (v u : Angle) (i j : Hel) :
    let m := c.mass * Real.sqrt t
    treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i] =
      t • mixedRestBornKernel c v u i j := by
  intro m
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  rw [opposite_eq_smul_unit m u, opposite_eq_smul_unit m v, treeEntry_dilate c m hm]
  dsimp only [mixedRestBornKernel, m]
  rw [smul_smul, mul_pow, Real.sq_sqrt ht.le, mul_comm (c.mass ^ 2) t]

/-- The exact profile dependence at the canonical rest centre. The
reference kernel already includes the ordered Bose normalization. -/
theorem trialMixedRestAngularKernel_restCentre_apply (A : CollisionData)
    (c : Constants) (β : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (v u : Angle) (i j : Hel) :
    trialMixedRestAngularKernel A c β (fixedTotalMixedRestCentre c t ht) v u i j =
      orderedSG c A t v u i j + (t * β t) • mixedRestBumpKernel A c v u i j := by
  let m := c.mass * Real.sqrt t
  let P := fixedTotalMixedRestCentre c t ht
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  change 2 * trialPrescribedBlock A c β 2 2 (boostedRestPair (m,0) u)
    (boostedRestPair (m,0) v) ![sc, .inl j] ![sc, .inl i] = _
  rw [boostedRestPair_at_rest hm u, boostedRestPair_at_rest hm v]
  change 2 * (pairKernel A c false (opposite m u.val) (opposite m v.val)
    ![sc, .inl j] ![sc, .inl i] + trialPairCorrection A c β (opposite m u.val)
    (opposite m v.val) ![sc, .inl j] ![sc, .inl i]) = _
  rw [mul_add]
  change orderedSG c A t v u i j + _ = _
  congr 1
  have hi (a : Hel) : mixedPair ![sc, Sum.inl a] := by
    left
    exact ⟨rfl, Sum.inl_ne_inr⟩
  rw [trialPairCorrection, ite_eq_left ⟨hi j, hi i⟩, opposite_total m hm,
    show (m, (0 : Space3)) = P.val from rfl,
    fixedTotalMixedRestCentre_massParameter c t ht, pairCos_ordered m hm,
    mixedRestTree_eq_massParameter_smul c ht]
  simp only [mixedRestBumpKernel, Complex.real_smul, Complex.ofReal_mul]
  ring

end QG.Scalar.Scattering
