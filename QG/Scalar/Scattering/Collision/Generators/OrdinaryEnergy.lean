import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! All-active energy weights for the ordinary collision window. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {r s : ℕ}

/-- Energy product of every leg of one ordered active shell. -/
def activeEnergyProduct (p : Shell r) : ℝ := ∏ i, ‖p i‖

theorem activeEnergyProduct_nonneg (p : Shell r) : 0 ≤ activeEnergyProduct p :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem continuous_activeEnergyProduct : Continuous (activeEnergyProduct (r := r)) := by
  unfold activeEnergyProduct
  fun_prop

theorem activeEnergyProduct_pos (p : Shell r) (hp : ∀ i, p i ≠ 0) :
    0 < activeEnergyProduct p :=
  Finset.prod_pos fun i _ => norm_pos_iff.mpr (hp i)

private theorem null_pair_square_abs_le (u v : Space3) :
    |minkowski (nullVec u + nullVec v) (nullVec u + nullVec v)| ≤ 4 * (‖u‖ * ‖v‖) := by
  have he : minkowski (nullVec u + nullVec v) (nullVec u + nullVec v) =
      2 * minkowski (nullVec u) (nullVec v) := by
    simp only [minkowski, nullVec, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm v u]
    ring
  rw [he, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (minkowski_null_nonpos u v)),
    minkowski, nullVec, nullVec]
  linarith only [(abs_le.mp (abs_real_inner_le_norm u v)).1]

private theorem incoming_square_abs_le (p : Shell r) (q : Shell s) {i j : Fin r} (hij : i ≠ j) :
    |squareMass (signedLegs p q) {(Sum.inl i : PairIndex r s), Sum.inl j}| ≤ 4 * (‖p i‖ * ‖p j‖) := by
  rw [squareMass, Finset.sum_pair (fun h => hij (Sum.inl.inj h))]
  exact null_pair_square_abs_le (p i) (p j)

private theorem outgoing_square_abs_le (p : Shell r) (q : Shell s) {i j : Fin s} (hij : i ≠ j) :
    |squareMass (signedLegs p q) {(Sum.inr i : PairIndex r s), Sum.inr j}| ≤ 4 * (‖q i‖ * ‖q j‖) := by
  rw [squareMass, Finset.sum_pair (fun h => hij (Sum.inr.inj h))]
  change |minkowski (-nullVec (q i) + -nullVec (q j)) (-nullVec (q i) + -nullVec (q j))| ≤ _
  rw [← neg_add, show ∀ a : Four, minkowski (-a) (-a) = minkowski a a from fun a => by
    simp only [minkowski, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right, neg_neg]
    ring]
  exact null_pair_square_abs_le (q i) (q j)

private theorem activeEnergyProduct_lower (hr : 2 ≤ r) (p : Shell r) {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ i j, i ≠ j → a^2 ≤ ‖p i‖ * ‖p j‖) :
    a^r ≤ activeEnergyProduct p := by
  let σ := finRotate r
  have hσ (i : Fin r) : i ≠ σ i := by
    have hi : i ∈ σ.support := by
      change i ∈ (finRotate r).support
      rw [support_finRotate_of_le hr]
      exact Finset.mem_univ _
    exact (Equiv.Perm.mem_support.mp hi).symm
  have hprod := Finset.prod_le_prod₀ (fun _ (_ : _ ∈ Finset.univ) => sq_nonneg a)
    (fun i (_ : i ∈ Finset.univ) => hp i (σ i) (hσ i))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm 2 r, pow_mul,
    Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i => ‖p i‖), ← pow_two] at hprod
  exact (sq_le_sq₀ (pow_nonneg ha _) (activeEnergyProduct_nonneg p)).mp hprod

/-- On the ordinary window each entire energy product has a boost-uniform lower
bound. The estimate uses a cyclic permutation of distinct pairs on each side. -/
theorem activeEnergyProduct_bounds_of_ordinaryWindow_ne_zero (A : CollisionData) (c : Constants)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s) (h : ordinaryWindow A c p q ≠ 0) :
    let m := invariantMass (total p)
    let L := 1 + Real.log (1 / (c.vertex * m))
    (m / (2 * Real.sqrt L))^r ≤ activeEnergyProduct p ∧
      (m / (2 * Real.sqrt L))^s ≤ activeEnergyProduct q := by
  intro m L
  have hm : 0 < m := ordinaryWindow_mass_pos A c hr hs p q h
  have hp {i j : Fin r} (hij : i ≠ j) :
      {(Sum.inl i : PairIndex r s), Sum.inl j} ∈ internal (PairIndex r s) := by
    simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.card_pair (fun h => hij (Sum.inl.inj h)), PairIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hq {i j : Fin s} (hij : i ≠ j) :
      {(Sum.inr i : PairIndex r s), Sum.inr j} ∈ internal (PairIndex r s) := by
    simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.card_pair (fun h => hij (Sum.inr.inj h)), PairIndex, Fintype.card_sum, Fintype.card_fin]
    omega
  have hL : 0 < L := (ordinaryWindow_transfer_pos A c p q h _
    (hp (show (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ from fun e => by
      simpa using congrArg Fin.val e))).1
  have he : (m / (2 * Real.sqrt L))^2 = (m^2 / L) / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hL.le]
    ring_nf
  have ha : 0 ≤ m / (2 * Real.sqrt L) := by positivity
  refine ⟨activeEnergyProduct_lower hr p ha (fun i j hij => ?_),
    activeEnergyProduct_lower hs q ha (fun i j hij => ?_)⟩
  · have hle := (ordinaryWindow_transfer_pos A c p q h _ (hp hij)).2.2.le.trans
      (incoming_square_abs_le p q hij)
    rw [he]
    exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hle])
  · have hle := (ordinaryWindow_transfer_pos A c p q h _ (hq hij)).2.2.le.trans
      (outgoing_square_abs_le p q hij)
    rw [he]
    exact (div_le_iff₀ (by norm_num)).2 (by linarith only [hle])

/-- The sum over ordered distinct removed lists is controlled by the full
energy to the number of removed legs. -/
theorem sum_activeEnergyProduct_embeddings_le {n : ℕ} (p : Shell n) :
    (∑ e : Fin r ↪ Fin n, activeEnergyProduct (p ∘ e)) ≤ (total p).1^r := by
  have h (e f : Fin r ↪ Fin n) (he : (e : Fin r → Fin n) = f) : e = f :=
    Function.Embedding.ext fun i => congrFun he i
  rw [total, Prod.fst_sum]
  change (∑ e : Fin r ↪ Fin n, ∏ i, ‖p (e i)‖) ≤ (∑ j, ‖p j‖)^r
  rw [Finset.sum_pow', show (Fintype.piFinset fun _ : Fin r => (Finset.univ : Finset (Fin n))) =
    Finset.univ by ext e; simp]
  let f : (Fin r ↪ Fin n) ↪ (Fin r → Fin n) := ⟨fun e => e, fun _ _ => h _ _⟩
  change (∑ e, ∏ i, ‖p (f e i)‖) ≤ _
  rw [← Finset.sum_map Finset.univ f (fun e : Fin r → Fin n => ∏ i, ‖p (e i)‖)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
    Finset.prod_nonneg fun _ _ => norm_nonneg _

end QG.Scalar.Scattering
