import QG.Scalar.Scattering.PhaseSpace.CollisionBoostTree
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
import QG.Scalar.Scattering.PairComparison.PairBandSupport

/-! Exact Lorentz covariance of the two quartic prescriptions. Only spin
indices of the same scalar pattern occur with nonzero coefficient, so the
scalar loop, mixed adjustment and lead choice use their original angles. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass Canonical.ActiveBands
open private treeRegular_of_offPairPoles from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic

variable {r s : ℕ} {L : Lorentz} {p : Shell r} {q : Shell s}

private theorem boostSpin_scalar_iff {i a : Spins r} (h : boostSpin L p i a ≠ 0) (l : Fin r) :
    a l = sc ↔ i l = sc := by
  have ht := (Finset.prod_ne_zero_iff.mp h) l (Finset.mem_univ l)
  rcases hi : i l with ⟨u,v⟩ | ⟨⟩ <;> rcases ha : a l with ⟨x,y⟩ | ⟨⟩ <;>
    simp [hi, ha, sc, componentTransport] at ht ⊢

private theorem boostSpin_allScalar_iff {i a : Spins r} (h : boostSpin L p i a ≠ 0) :
    allScalar a ↔ allScalar i := forall_congr' (boostSpin_scalar_iff h)

private theorem boostSpin_of_allScalar {i : Spins r} (hi : allScalar i) (L : Lorentz) (p : Shell r)
    (a : Spins r) : boostSpin L p i a = if a = i then 1 else 0 := by
  split
  · subst a
    simp [boostSpin, hi _, sc, componentTransport]
  · rename_i h
    by_contra hne
    have ha := (boostSpin_allScalar_iff hne).mpr hi
    exact h (funext fun l => (ha l).trans (hi l).symm)

private theorem spinPull_congr {i : Spins r} {j : Spins s}
    (M N : Spins r → Spins s → ℂ)
    (h : ∀ a b, boostSpin L p i a ≠ 0 → boostSpin L q j b ≠ 0 → M a b = N a b) :
    (∑ a, ∑ b, conj (boostSpin L q j b) * M a b * boostSpin L p i a) =
      ∑ a, ∑ b, conj (boostSpin L q j b) * N a b * boostSpin L p i a := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : boostSpin L p i a = 0
  · simp [ha]
  by_cases hb : boostSpin L q j b = 0
  · simp [hb]
  rw [h a b ha hb]

private theorem boostSpin_lead {p : Shell 2} {i a : Spins 2} (h : boostSpin L p i a ≠ 0) :
    lead a = lead i := by
  simp only [lead, ne_eq, boostSpin_scalar_iff h]

private theorem boostSpin_mixedPair {p : Shell 2} {i a : Spins 2} (h : boostSpin L p i a ≠ 0) :
    mixedPair a ↔ mixedPair i := by
  simp only [mixedPair, ne_eq, boostSpin_scalar_iff h]

private theorem pairKernel_boost_factor (A : CollisionData) (c : Constants) (full : Bool)
    (L : Lorentz) (p q : Shell 2) (hP : total p ∈ futureCone) (hc : total p = total q)
    (i j : Spins 2) (hne : ¬(allScalar i ∧ allScalar j)) :
    ∃ z : ℂ, pairKernel A c full p q i j = treeEntry c p q i j / 2 * z ∧
      ∀ a b, boostSpin L p i a ≠ 0 → boostSpin L q j b ≠ 0 →
        pairKernel A c full (momentumMap L ∘ p) (momentumMap L ∘ q) a b =
          treeEntry c (momentumMap L ∘ p) (momentumMap L ∘ q) a b / 2 * z := by
  have hθ : pairCos (momentumMap L ∘ p) (momentumMap L ∘ q) i j = pairCos p q i j := by
    simpa only [one_smul] using pairCos_momentumMap_smul L zero_lt_one p q hP hc i j
  have hm : invariantMass (total (momentumMap L ∘ p)) = invariantMass (total p) := by
    rw [ordinary_total_momentumMap, invariantMass, L.metric]
    rfl
  simp only [pairKernel, ite_eq_right hne, hm]
  refine ⟨_,rfl,?_⟩
  intro a b ha hb
  have hθ' : pairCos (momentumMap L ∘ p) (momentumMap L ∘ q) a b = pairCos p q i j := by
    rw [← hθ, pairCos, pairCos, boostSpin_lead ha, boostSpin_lead hb]
  simp only [boostSpin_allScalar_iff ha, boostSpin_allScalar_iff hb, ite_eq_right hne,
    boostSpin_mixedPair ha, boostSpin_mixedPair hb, hθ']

theorem pairKernel_boost (A : CollisionData) (c : Constants) (full : Bool)
    (L : Lorentz) (p q : Shell 2) (hP : total p ∈ futureCone)
    (hc : total p = total q) (hreg : OffPairPoles 2 2 p q) :
    KernelBoostAt (pairKernel A c full) L p q := by
  intro i j
  by_cases h : allScalar i ∧ allScalar j
  · have hθ := pairCos_momentumMap_smul L zero_lt_one p q hP hc i j
    rw [one_smul, one_smul] at hθ
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [boostSpin_of_allScalar h.1, boostSpin_of_allScalar h.2, ite_eq_left rfl, ite_eq_left rfl,
          map_one, one_mul, mul_one]
        simp only [pairKernel, hθ, ite_eq_left h, ordinary_total_momentumMap, invariantMass, L.metric]
        rfl
      · intro b _ hb
        simp [boostSpin_of_allScalar h.2, hb]
      · simp
    · intro a _ ha
      simp [boostSpin_of_allScalar h.1, ha]
    · simp
  obtain ⟨z,hz,hz'⟩ := pairKernel_boost_factor A c full L p q hP hc i j h
  have hr := treeRegular_of_offPairPoles hP hc hreg
  have ht := treeEntry_boost c L p q (by decide) hr.1.1 hr.2.1.1 hc
    (fun X hX hY => hr.2.2 X (by simp [internal, PairIndex, hX]; omega)) i j
  rw [hz, ht, spinPull_congr _ _ hz']
  simp only [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QG.Scalar.Scattering
