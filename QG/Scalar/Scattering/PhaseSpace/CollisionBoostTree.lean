import QG.Scalar.Scattering.PhaseSpace.CollisionBoostScreen
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer

/-! Covariance of the bare regular tree with the actual Fock spin matrix.
The ordinary cutoff gives precisely the regularity needed by the Ward step. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private boostWeight boostWeight_cast boosted_basisMode from
  QG.Scalar.Scattering.PhaseSpace.CollisionBoostScreen
open private at4_neg' gaugeTensor_neg_neg signed_null tree_remove_screen_gauges
  basisMode_covariantScreen covariantScreen_neg' covariantScreen_sub' from
  QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz

variable {r s : ℕ}

private theorem boostSpin_cast (L : Lorentz) (p : Shell r) (i a : Spins r) :
    boostSpin L p i a = ((∏ l, boostWeight L (p l) (i l) (a l) : ℝ) : ℂ) := by
  simp only [boostSpin, Complex.ofReal_prod, boostWeight_cast]

theorem boostSpin_conj (L : Lorentz) (p : Shell r) (i a : Spins r) :
    conj (boostSpin L p i a) = boostSpin L p i a := by
  rw [boostSpin_cast, Complex.conj_ofReal]

theorem treeEntry_boost (c : Constants) (L : Lorentz) (p : Shell r) (q : Shell s)
    (hc : 3 ≤ r + s) (hp : ∀ l, p l ≠ 0) (hq : ∀ l, q l ≠ 0) (hcon : total p = total q)
    (hreg : ∀ X : Finset (PairIndex r s), 2 ≤ X.card → X.card + 2 ≤ r + s →
      squareMass (signedLegs p q) X ≠ 0) :
    KernelBoostAt (treeEntry c) L p q := by
  intro i j
  let p' := momentumMap L ∘ p
  let q' := momentumMap L ∘ q
  let k := signedLegs p' q'
  let u := Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
  let w (a : Fin r) := boostWeight L (p a) (i a)
  let z (b : Fin s) := boostWeight L (q b) (j b)
  let v := Sum.elim (fun a => ∑ d, w a d • basisMode (p' a) d)
    (fun b => ∑ d, z b d • basisMode (q' b) d)
  have he (a : PairIndex r s) : ∃ g : Index → ℂ, (∑ d, (at4 (k a) d : ℂ) * g d) = 0 ∧
      lorentzMode L (u a) = v a + (gaugeTensor (k a) g, 0) := by
    cases a with
    | inl a =>
      obtain ⟨g,hg,h⟩ := boosted_basisMode L (hp a) (i a)
      refine ⟨g,hg,?_⟩
      simpa only [← Complex.coe_algebraMap, algebraMap_smul] using! h
    | inr b =>
      obtain ⟨g,hg,h⟩ := boosted_basisMode L (hq b) (j b)
      refine ⟨-g,?_,?_⟩
      · change (∑ d, (at4 (-nullVec (q' b)) d : ℂ) * (-g) d) = 0
        simpa only [at4_neg', Complex.ofReal_neg, Pi.neg_apply, neg_mul_neg] using! hg
      · change lorentzMode L (basisMode (q b) (j b)) =
          (∑ d, z b d • basisMode (q' b) d) + (gaugeTensor (-nullVec (q' b)) (-g), 0)
        rw [gaugeTensor_neg_neg]
        simpa only [← Complex.coe_algebraMap, algebraMap_smul] using! h
  choose g hg heq using he
  have hk : k = fun a => L.L (signedLegs p q a) := ordinary_signedLegs_momentumMap L p q
  have hv (a : PairIndex r s) : CovariantScreen (k a) (v a).1 := by
    have hu : CovariantScreen (signedLegs p q a) (u a).1 := by
      cases a with
      | inl a => exact basisMode_covariantScreen (hp a) (i a)
      | inr b => exact covariantScreen_neg' (basisMode_covariantScreen (hq b) (j b))
    have hT : CovariantScreen (k a) (lorentzMode L (u a)).1 := by
      rw [hk]
      exact lorentz_covariantScreen L _ hu
    have hsub : (v a).1 = (lorentzMode L (u a)).1 - gaugeTensor (k a) (g a) :=
      eq_sub_iff_add_eq.mpr (congrArg Prod.fst (heq a)).symm
    rw [hsub]
    exact covariantScreen_sub' hT (gaugeTensor_covariantScreen _ (signed_null p' q' a) _ (hg a))
  have hs : ∑ a, k a = 0 := by rw [hk, ← map_sum, signedLegs_sum_eq, hcon, sub_self, map_zero]
  have hcard : Fintype.card (PairIndex r s) = r + s := by simp [PairIndex]
  have hm (X : Finset (PairIndex r s)) (hX : 2 ≤ X.card)
      (hY : X.card + 2 ≤ Fintype.card (PairIndex r s)) : squareMass k X ≠ 0 := by
    rw [hk, squareMass_lorentz]
    exact hreg X hX (hcard ▸ hY)
  calc
    _ = tree c k (fun a => lorentzMode L (u a)) := by
      rw [hk]
      exact (tree_lorentz L c (signedLegs p q) u).symm
    _ = tree c k v := by
      rw [funext heq]
      exact tree_remove_screen_gauges k (hcard.symm ▸ hc) (signed_null p' q') hs hm v g hv hg
    _ = _ := by
      simp only [boostSpin_cast, Complex.conj_ofReal]
      exact tree_spin_expansion c p' q' w z

theorem ordinaryBlock_boost (A : CollisionData) (c : Constants) (L : Lorentz)
    (p : Shell r) (q : Shell s) (hr : 2 ≤ r) (hs : 2 ≤ s) (hcon : total p = total q) :
    KernelBoostAt (ordinaryBlock A c) L p q := by
  intro i j
  simp only [ordinaryBlock, ordinaryWindow_momentumMap]
  by_cases h : ordinaryWindow A c p q = 0
  · simp [h]
  obtain ⟨hp,hq⟩ := ordinaryWindow_legs_ne_zero A c hr hs p q h
  rw [treeEntry_boost c L p q (by omega) hp hq hcon (ordinaryWindow_internal_ne_zero A c p q h) i j]
  simp only [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end QG.Scalar.Scattering
