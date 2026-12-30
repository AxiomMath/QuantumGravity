import QG.Scalar.Scattering.Radial.RadialKernelReflectionTree
import QG.Canonical.ActiveBands

/-! Reversal of the real kinematic coefficients of the collision laws. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open QG.Canonical.ActiveBands
open private reverseFour reserve_total_neg reserve_mass_reverse reserve_boost_reverse
  from QG.Scalar.Scattering.Reserves.ReserveMate

theorem radialMass_neg {n : ℕ} (p : Shell n) :
    invariantMass (total (-p)) = invariantMass (total p) := by
  rw [reserve_total_neg, reserve_mass_reverse]

private theorem rest_reverse (P q : Four) :
    rest (reverseFour P) (reverseFour q) = reverseFour (rest P q) := by
  simpa only [rest, reverseFour, neg_neg] using reserve_boost_reverse (reverseFour P) q

private theorem restTime_reverse (P q : Four) :
    (rest (reverseFour P) (reverseFour q)).1 = (rest P q).1 := by
  rw [rest_reverse]
  rfl

private theorem reverse_sub (P q : Four) :
    reverseFour P - reverseFour q = reverseFour (P - q) := by
  apply Prod.ext <;> simp [reverseFour, sub_eq_add_neg, add_comm]

private theorem unitDirection_neg (k : Space3) :
    unitDirection (-k) = -unitDirection k := by
  simp [unitDirection]

private theorem restDirection_reverse (P q : Four) :
    unitDirection (rest (reverseFour P) (reverseFour q)).2 =
      -unitDirection (rest P q).2 := by
  rw [rest_reverse]
  exact unitDirection_neg _

private theorem commonDirection_reverse (P : Four) (k : Space3) :
    commonDirection (reverseFour P) (-k) = -commonDirection P k := by
  unfold commonDirection
  rw [radialNull_neg, restDirection_reverse]

theorem radialPairCos_neg (p q : Shell 2) (i j : Spins 2) :
    pairCos (-p) (-q) i j = pairCos p q i j := by
  change ⟪commonDirection (total (-p)) (-(p (lead i))),
      commonDirection (total (-p)) (-(q (lead j)))⟫_ℝ = _
  simp only [reserve_total_neg, commonDirection_reverse, inner_neg_neg]
  rfl

theorem radialOrdinaryWindow_neg (A : CollisionData) (c : Constants) {r s : ℕ}
    (p : Shell r) (q : Shell s) :
    ordinaryWindow A c (-p) (-q) = ordinaryWindow A c p q := by
  simp only [ordinaryWindow, radialMass_neg, radialSquareMass_neg]

private theorem hardDirection_reverse (P : Four) (k v : Space3) :
    unitDirection (rest (rest (reverseFour P) (reverseFour P - reverseFour (nullVec k)))
      (rest (reverseFour P) (reverseFour (nullVec v)))).2 =
      -unitDirection (rest (rest P (P - nullVec k)) (rest P (nullVec v))).2 := by
  rw [reverse_sub, rest_reverse, rest_reverse,
    restDirection_reverse]

theorem radialOriginalCos_neg (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    originalCos (-p) (-q) a = originalCos p q a := by
  change ⟪commonDirection (total (-p)) (-(p 0)),
    unitDirection (rest (rest (total (-p)) (total (-p) - nullVec (-(q a))))
      (rest (total (-p)) (nullVec (-(q (a+1)))))).2⟫_ℝ = _
  simp only [reserve_total_neg, commonDirection_reverse, radialNull_neg, hardDirection_reverse, inner_neg_neg]
  rfl

private theorem hardGap_neg (p : Shell 2) (q : Shell 3) (i : Fin 2) (j : Fin 3) :
    hardGap (-p) (-q) i j = hardGap p q i j := by
  change 1 - ⟪commonDirection (total (-p)) (-(p i)),
    commonDirection (total (-p)) (-(q j))⟫_ℝ = _
  simp only [reserve_total_neg, commonDirection_reverse, inner_neg_neg]
  rfl

theorem radialMarkDistance_neg (original : Bool) (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    markDistance original (-p) (-q) a = markDistance original p q a := by
  cases original <;>
    simp only [markDistance, Bool.false_eq_true, ↓reduceIte, originalDistance,
      radialOriginalCos_neg, hardDistance, hardGap_neg]

private theorem Tsoft_reverse (p : Four) (l : Space3) :
    Tsoft (reverseFour p) (-l) = Tsoft p l := by
  unfold Tsoft
  simp only [reverseFour, inner_neg_neg, radialTTproject_neg, PiLp.neg_apply, neg_mul_neg]

private theorem opposite_neg (m : ℝ) (n : Space3) (a : Fin 2) :
    opposite m (-n) a = -(opposite m n a) := by
  fin_cases a <;> simp [opposite, smul_neg]

private theorem softSum_reverse (c : Constants) (P : Four) (n l : Space3) :
    softSum c (reverseFour P) (-n) (-l) = softSum c P n l := by
  simp only [softSum, reserve_mass_reverse, opposite_neg, radialNull_neg, reserve_boost_reverse,
    Tsoft_reverse]

theorem radialOriginalMark_neg (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i j : Axis) :
    originalMark A c (-p) (-q) a i j = originalMark A c p q a i j := by
  simp only [originalMark, Pi.neg_apply, reserve_total_neg, reserve_mass_reverse,
    hardDirection_reverse, restDirection_reverse, radialNull_neg, radialMinkowski_reverse,
    unitDirection_neg, inner_neg_neg, softSum_reverse, norm_neg]

theorem radialMarkedWindow_neg (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    markedWindow A c (-p) (-q) a = markedWindow A c p q a := by
  simp only [markedWindow, Pi.neg_apply, reserve_total_neg, reserve_mass_reverse,
    restDirection_reverse, radialNull_neg, radialMinkowski_reverse, inner_neg_neg,
    restTime_reverse]

end QG.Scalar.Scattering
