import QG.Scalar.Scattering.Collision.Occupation.MarkedPairDenominators
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.Trees.Vertices.SoftCurrentResidue

/-! Pair-denominator control in the laboratory frame on the marked window. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

/-- On the nonzero marked window every signed pair square is nonzero.
The laboratory gap for each unmarked leg inherits the soft pair bound
with the true logarithmic weight. -/
theorem softLabDenominator (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (hcon : total p = total q) (hm : 0 < invariantMass (total p))
    (hsmall : A.Rs ≤ 1/2) (hw : markedWindow A c p q 2 ≠ 0) :
    let k := signedLegs p q
    let m := invariantMass (total p)
    let ρ := markedRho p q 2
    let ℓ := 1 + Real.log (1 / markedZ c p)
    (∀ a, p a ≠ 0) ∧ (∀ a, q a ≠ 0) ∧
      (∀ B : Finset (PairIndex 2 3), B.card = 2 → squareMass k B ≠ 0) ∧
      (∀ a, a ≠ Sum.inr 2 →
        |((k a).1 - ⟪(k a).2, unitDirection (q 2)⟫_ℝ)⁻¹| ≤ 16 * ‖q 2‖ * ℓ / (m ^ 2 * ρ)) := by
  intro k m ρ ℓ
  let L := inverseBoost (pairBoost (total p) (ordinary_total_future_of_mass_pos p hm))
  let pR := momentumMap L ∘ p
  let qR := momentumMap L ∘ q
  have hRest : L.L (total p) = (m, 0) :=
    rest_totalMomentum _ (ordinary_total_future_of_mass_pos p hm)
  have hpL : total pR = L.L (total p) := ordinary_total_momentumMap L p
  have hqL : total qR = L.L (total q) := ordinary_total_momentumMap L q
  have htp : total pR = (m, 0) := hpL.trans hRest
  have htq : total qR = (m, 0) := hqL.trans ((congrArg L.L hcon.symm).trans hRest)
  have hwEq : markedWindow A c p q 2 = markedWindow A c pR qR 2 :=
    markedWindow_eq_rest A c p q 2 hm
  have hρEq : markedRho pR qR 2 = ρ := by
    have hNull : nullVec (qR 2) = L.L (nullVec (q 2)) := (momentum_null L (q 2)).symm
    unfold ρ markedRho invariantMass
    rw [hpL, hNull, L.metric (total p) (nullVec (q 2)), L.metric (total p) (total p)]
  have hSq (B : Finset (PairIndex 2 3)) :
      squareMass (signedLegs pR qR) B = squareMass k B := by
    rw [ordinary_signedLegs_momentumMap, squareMass_lorentz]
  obtain ⟨hpR, hqR, hpairR⟩ :
      (∀ a, pR a ≠ 0) ∧ (∀ a, qR a ≠ 0) ∧
        ∀ B : Finset (PairIndex 2 3), B.card = 2 → squareMass (signedLegs pR qR) B ≠ 0 :=
    markedWindow_rest_regular A c p q 2 hcon hm hw
  have hp (a : Fin 2) : p a ≠ 0 := by
    intro ha
    apply hpR a
    change momentumMap L (p a) = 0
    rw [ha, momentumMap_zero]
  have hq (a : Fin 3) : q a ≠ 0 := by
    intro ha
    apply hqR a
    change momentumMap L (q a) = 0
    rw [ha, momentumMap_zero]
  refine ⟨hp, hq, fun B hB => (hSq B) ▸ hpairR B hB, ?_⟩
  obtain ⟨hℓ, hρ, _, hden⟩ :=
    marked_pair_mass_lower A c pR qR 2 hm htp htq hsmall (hwEq ▸ hw)
  rw [hρEq] at hρ
  have hWeight : 0 < 8 * ℓ := mul_pos (by norm_num) (zero_lt_one.trans_le hℓ)
  have hMassFraction : 0 < m ^ 2 * ρ := mul_pos (sq_pos_of_pos hm) hρ
  intro a ha
  let b : PairIndex 2 3 := Sum.inr 2
  let d := (k a).1 - ⟪(k a).2, unitDirection (q 2)⟫_ℝ
  have hB : ({a, b} : Finset (PairIndex 2 3)).card = 2 := Finset.card_pair ha
  have hb : b ∈ ({a, b} : Finset (PairIndex 2 3)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hLo := hden {a, b} hB
  rw [hρEq, hSq, ite_eq_left hb] at hLo
  have hSquare : squareMass k {a, b} = 2 * ‖q 2‖ * d :=
    softSignedSquare k ha (signedLegs_null_on_pairTriple p q a) (q 2) rfl
  rw [hSquare, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖q 2‖)] at hLo
  have hd : 0 < |d| :=
    pos_of_mul_pos_right ((div_pos hMassFraction hWeight).trans_le hLo) (by positivity)
  have hscaled : m ^ 2 * ρ ≤ (16 * ‖q 2‖ * ℓ) * |d| := by
    have h := (div_le_iff₀ hWeight).mp hLo
    nlinarith only [h]
  change |d⁻¹| ≤ _
  rw [abs_inv]
  apply (le_div_iff₀ hMassFraction).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hd).mpr hscaled

end QG.Scalar.Scattering
