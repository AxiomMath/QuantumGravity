import QG.Scalar.Scattering.Collision.Generators.Arity
import QG.Scalar.Scattering.Collision.Angular.Edge
import QG.Scalar.Scattering.LateTime.Groups.LogMassCoordinates
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzMomentum

/-! Nonvanishing and quantitative internal-transfer separation for the
ordinary window in the canonical conserving shell. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {r s : ℕ}

private theorem mixed_pair_internal (hr : 2 ≤ r) (hs : 2 ≤ s)
    (i : Fin r) (j : Fin s) :
    {(Sum.inl i : PairIndex r s), Sum.inr j} ∈ internal (PairIndex r s) := by
  simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
    Finset.card_pair (Sum.inl_ne_inr), PairIndex, Fintype.card_sum, Fintype.card_fin]
  omega

theorem ordinaryWindow_mass_pos (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (h : ordinaryWindow A c p q ≠ 0) : 0 < invariantMass (total p) := by
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm fun hm => ?_)
  exact h (ordinary_zero_mass A c p q hm _
    (mixed_pair_internal hr hs ⟨0, by omega⟩ ⟨0, by omega⟩))

theorem ordinaryWindow_transfer_pos (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) (h : ordinaryWindow A c p q ≠ 0)
    (B : Finset (PairIndex r s)) (hB : B ∈ internal (PairIndex r s)) :
    let m := invariantMass (total p)
    let L := 1 + Real.log (1 / (c.vertex * m))
    0 < L ∧ 0 < |squareMass (signedLegs p q) B| ∧
      m^2 / L < |squareMass (signedLegs p q) B| := by
  intro m L
  have hcut : 1 < L * |squareMass (signedLegs p q) B| / m^2 :=
    ordinary_cut A c p q h B hB
  have hm : 0 < m^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm fun he => by
    rw [he, div_zero] at hcut
    exact (not_lt_of_ge zero_le_one) hcut)
  have hprod : m^2 < L * |squareMass (signedLegs p q) B| := by
    simpa only [one_mul] using (lt_div_iff₀ hm).mp hcut
  have hprod' := hm.trans hprod
  have ha : 0 < |squareMass (signedLegs p q) B| := by
    by_contra! ha
    rw [le_antisymm ha (abs_nonneg _), mul_zero] at hprod'
    exact (lt_irrefl 0) hprod'
  have hL := pos_of_mul_pos_left hprod' ha.le
  exact ⟨hL, ha, (div_lt_iff₀ hL).mpr (by rw [mul_comm]; exact hprod)⟩

theorem ordinaryWindow_internal_ne_zero (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) (h : ordinaryWindow A c p q ≠ 0)
    (B : Finset (PairIndex r s)) (h₂ : 2 ≤ B.card) (hₐ : B.card + 2 ≤ r + s) :
    squareMass (signedLegs p q) B ≠ 0 := by
  have hB : B ∈ internal (PairIndex r s) := by
    simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      PairIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  exact abs_pos.mp (ordinaryWindow_transfer_pos A c p q h B hB).2.1

theorem ordinaryWindow_legs_ne_zero (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (h : ordinaryWindow A c p q ≠ 0) : (∀ i, p i ≠ 0) ∧ (∀ j, q j ≠ 0) := by
  have hpair (i : Fin r) (j : Fin s) :
      squareMass (signedLegs p q) {(Sum.inl i : PairIndex r s), Sum.inr j} ≠ 0 :=
    abs_pos.mp (ordinaryWindow_transfer_pos A c p q h _ (mixed_pair_internal hr hs i j)).2.1
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · let j : Fin s := ⟨0, by omega⟩
    apply hpair i j
    rw [squareMass, Finset.sum_pair Sum.inl_ne_inr]
    change minkowski (nullVec (p i) + -nullVec (q j)) (nullVec (p i) + -nullVec (q j)) = 0
    rw [hi, show nullVec (0 : Space3) = 0 by simp [nullVec], zero_add]
    simpa only [minkowski, Prod.fst_neg, Prod.snd_neg, neg_neg, mul_neg, neg_mul,
      inner_neg_left, inner_neg_right] using minkowski_null_self (q j)
  · let i : Fin r := ⟨0, by omega⟩
    apply hpair i j
    rw [squareMass, Finset.sum_pair Sum.inl_ne_inr]
    change minkowski (nullVec (p i) + -nullVec (q j)) (nullVec (p i) + -nullVec (q j)) = 0
    rw [hj, show nullVec (0 : Space3) = 0 by simp [nullVec], neg_zero, add_zero]
    exact minkowski_null_self _

theorem ordinary_total_future_of_mass_pos (p : Shell r) (hm : 0 < invariantMass (total p)) :
    total p ∈ futureCone := by
  have h := Real.sqrt_pos.mp hm
  rw [minkowski, real_inner_self_eq_norm_sq] at h
  have he : 0 ≤ (total p).1 := by
    simp only [total, Prod.fst_sum, nullVec]
    positivity
  exact (sq_lt_sq₀ (norm_nonneg _) he).mp (by nlinarith only [h])

theorem ordinary_total_momentumMap (B : Lorentz) (p : Shell r) :
    total (momentumMap B ∘ p) = B.L (total p) := by
  simp only [total, Function.comp_apply, ← momentum_null, map_sum]

theorem ordinary_signedLegs_momentumMap (B : Lorentz) (p : Shell r) (q : Shell s) :
    signedLegs (momentumMap B ∘ p) (momentumMap B ∘ q) =
      fun l => B.L (signedLegs p q l) := by
  funext l
  rcases l with i | j
  · exact (momentum_null B (p i)).symm
  · change -nullVec (momentumMap B (q j)) = B.L (-nullVec (q j))
    rw [map_neg, momentum_null]

theorem ordinaryWindow_momentumMap (A : CollisionData) (c : Constants) (B : Lorentz)
    (p : Shell r) (q : Shell s) :
    ordinaryWindow A c (momentumMap B ∘ p) (momentumMap B ∘ q) = ordinaryWindow A c p q := by
  simp only [ordinaryWindow, ordinary_total_momentumMap, invariantMass, B.metric,
    ordinary_signedLegs_momentumMap, squareMass_lorentz]

theorem ordinary_norm_le_rest_mass (p : Shell r) {m : ℝ} (hp : total p = (m, 0)) (i : Fin r) :
    ‖p i‖ ≤ m := by
  have he := congrArg Prod.fst hp
  simp only [total, Prod.fst_sum, nullVec] at he
  rw [← he]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (p j)) (Finset.mem_univ _)

/-- The actual ordinary cutoff has unit bound independently of the arity. -/
theorem abs_ordinaryWindow_le_one (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) : |ordinaryWindow A c p q| ≤ 1 := by
  let z := c.vertex * invariantMass (total p)
  let f (B : Finset (PairIndex r s)) :=
    A.χ ((1 + Real.log (1/z)) * |squareMass (signedLegs p q) B| / (invariantMass (total p))^2)
  have hz₀ : 0 ≤ A.zeta (z / A.R (r+s)) := sub_nonneg.mpr (step_bounds A _).2
  have hz₁ : A.zeta (z / A.R (r+s)) ≤ 1 := sub_le_self _ (step_bounds A _).1
  change |A.zeta (z / A.R (r+s)) * ∏ B ∈ internal (PairIndex r s), f B| ≤ 1
  have hp₀ : 0 ≤ ∏ B ∈ internal (PairIndex r s), f B :=
    Finset.prod_nonneg fun B _ => (step_bounds A _).1
  have hp₁ : (∏ B ∈ internal (PairIndex r s), f B) ≤ 1 :=
    Finset.prod_le_one₀ (fun B _ => (step_bounds A _).1) (fun B _ => (step_bounds A _).2)
  rw [abs_of_nonneg (mul_nonneg hz₀ hp₀)]
  simpa only [one_mul] using mul_le_mul hz₁ hp₁ hp₀ zero_le_one

theorem ordinaryWindow_mass_scale_lt (A : CollisionData) (c : Constants)
    (p : Shell r) (q : Shell s) (h : ordinaryWindow A c p q ≠ 0) :
    c.vertex * invariantMass (total p) < A.R (r+s) := by
  let z := c.vertex * invariantMass (total p)
  have hz : A.zeta (z / A.R (r+s)) ≠ 0 := left_ne_zero_of_mul h
  by_contra! he
  have hdiv : 1 ≤ z / A.R (r+s) := (le_div_iff₀ (A.decreasing.2.1 _)).mpr (by
    simpa only [one_mul] using he)
  exact hz (by unfold CollisionData.zeta; rw [A.step.2.2 _ (by linarith)]; norm_num)

end QG.Scalar.Scattering
