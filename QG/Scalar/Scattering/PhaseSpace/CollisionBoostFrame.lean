import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation

/-! The residual rest rotation transports both mark families, including
the second rest transformation in the reference mark. -/

noncomputable section
open scoped InnerProductSpace Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private restSpatialIsometry residualPairBoost residualPairBoost_fixes_unit restFix_apply
  from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private reserveRotateFour reserve_boost_rotate from QG.Scalar.Scattering.Reserves.ReserveHalfRotation

private def markFrame (L : Lorentz) (P : Four) (hP : P ∈ futureCone) : Space3 ≃ₗᵢ[ℝ] Space3 :=
  restSpatialIsometry (residualPairBoost L P hP) (residualPairBoost_fixes_unit L P hP)

private theorem markFrame_rest (L : Lorentz) {P : Four} (hP : P ∈ futureCone) (p : Four) :
    rest (L.L P) (L.L p) = reserveRotateFour (markFrame L P hP) (rest P p) := by
  have h := restFix_apply (residualPairBoost L P hP) (residualPairBoost_fixes_unit L P hP)
    (rest P p)
  change rest (L.L P) (L.L (boostTo P (rest P p))) = _ at h
  rw [boostTo_rest _ hP] at h
  exact h

private theorem markFrame_nominal (L : Lorentz) {P : Four} (hP : P ∈ futureCone)
    (n : Space3) (i : Fin 2) :
    boostTo (L.L P) (nullVec (opposite (invariantMass (L.L P)) (markFrame L P hP n) i)) =
      L.L (boostTo P (nullVec (opposite (invariantMass P) n i))) := by
  let R := markFrame L P hP
  let q := opposite (invariantMass P) n i
  have hq : opposite (invariantMass (L.L P)) (R n) i = R q := by
    rw [lorentz_invariantMass]
    fin_cases i
    · exact (map_smul R _ _).symm
    · exact (map_smul R _ _).symm
  have h := markFrame_rest L hP (boostTo P (nullVec q))
  rw [rest_boostTo _ hP] at h
  have hr : nullVec (R q) = reserveRotateFour R (nullVec q) := Prod.ext (R.norm_map q) rfl
  rw [hq, hr, ← h, boostTo_rest _ (lorentz_mem_futureCone L hP)]

private theorem markFrame_hard_rest (L : Lorentz) {P : Four} (hP : P ∈ futureCone)
    (k q : Space3) :
    let P' := L.L P
    let k' := momentumMap L k
    let q' := momentumMap L q
    rest (rest P' (P' - nullVec k')) (rest P' (nullVec q')) =
      reserveRotateFour (markFrame L P hP)
        (rest (rest P (P - nullVec k)) (rest P (nullVec q))) := by
  dsimp only
  rw [← momentum_null, ← momentum_null, ← map_sub, markFrame_rest L hP, markFrame_rest L hP]
  let R := markFrame L P hP
  let B := rest P (P - nullVec k)
  have he : ((reserveRotateFour R B).1, -(reserveRotateFour R B).2) =
      reserveRotateFour R (B.1, -B.2) := Prod.ext rfl (map_neg R B.2).symm
  rw [rest, he, reserve_boost_rotate]
  rfl

private theorem unitDirection_frame (R : Space3 ≃ₗᵢ[ℝ] Space3) (v : Space3) :
    unitDirection (R v) = R (unitDirection v) := by
  simp only [unitDirection, R.norm_map, map_smul]

theorem markedWindow_momentumMap (A : CollisionData) (c : Constants) (L : Lorentz)
    (p : Shell 2) (q : Shell 3) (hP : total p ∈ futureCone) (a : Fin 3) :
    markedWindow A c (momentumMap L ∘ p) (momentumMap L ∘ q) a = markedWindow A c p q a := by
  simp only [markedWindow, ordinary_total_momentumMap, lorentz_invariantMass, Function.comp_apply,
    ← momentum_null L, L.metric, markFrame_rest L hP, reserveRotateFour, unitDirection_frame,
    LinearIsometryEquiv.inner_map_map]

private theorem markedWindow_tree_regular (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (hcon : total p = total q)
    (hP : total p ∈ futureCone) (hn : markedWindow A c p q a ≠ 0)
    (X : Finset (PairIndex 2 3)) (hX : 2 ≤ X.card) (hY : X.card + 2 ≤ 2 + 3) :
    squareMass (signedLegs p q) X ≠ 0 := by
  let L := inverseBoost (pairBoost (total p) hP)
  have hr (Y : Finset (PairIndex 2 3)) (h : Y.card = 2) :
      squareMass (signedLegs p q) Y ≠ 0 := by
    have ht := (markedWindow_rest_regular A c p q a hcon
      (invariantMass_pos_of_future _ hP) hn).2.2 Y h
    change squareMass (signedLegs (momentumMap L ∘ p) (momentumMap L ∘ q)) Y ≠ 0 at ht
    rwa [ordinary_signedLegs_momentumMap, squareMass_lorentz] at ht
  by_cases h : X.card = 2
  · exact hr X h
  let Y := Finset.univ \ X
  have hcard : Y.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ,
      show Fintype.card (PairIndex 2 3) = 5 by decide]
    omega
  have he := Finset.sum_sdiff (Finset.subset_univ X) (f := signedLegs p q)
  rw [signedLegs_sum_eq, hcon, sub_self] at he
  have hsum : (∑ l ∈ Y, signedLegs p q l) = -(∑ l ∈ X, signedLegs p q l) :=
    eq_neg_of_add_eq_zero_left he
  have hm (z : Four) : minkowski (-z) (-z) = minkowski z z := by simp [minkowski]
  have hz := hr Y hcard
  rwa [squareMass, hsum, hm, ← squareMass] at hz

end QG.Scalar.Scattering
