import QG.Scalar.Scattering.Trees.Vertices.FourScalarCanonicalRoot
import QG.Scalar.Scattering.Trees.Vertices.FourScalarExchange
import QG.Scalar.Scattering.Trees.Vertices.FourScalarPlateau
import QG.Scalar.Scattering.Collision.Angular.PairAngles
import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

/-! The labelled four-scalar tree in physical two-body coordinates. -/

noncomputable section
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel Boson

private theorem wardDot_covectors (p q : Four) :
    wardDot (momentumCovector p) (momentumCovector q) = (minkowski p q : ℂ) := by
  rw [wardDot_momentumCovector, Fin.sum_univ_succ]
  simp only [momentumCovector_eq, wardSign, Fin.succ_ne_zero, ite_true, ite_false, at4, Fin.cases_zero,
    Fin.cases_succ, minkowski, PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply, star_trivial,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum]
  ring

theorem wardDot_scalar_legs {ι : Type} [DecidableEq ι] (k : ι → Four) (a b : ι) :
    wardDot (derivativeMultiplier k {a}) (derivativeMultiplier k {b}) =
      -(minkowski (k a) (k b) : ℂ) := by
  simp only [derivativeMultiplier_momentumCovector, Finset.sum_singleton]
  rw [← wardDot_covectors]
  unfold wardDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = (Complex.I * Complex.I) * (wardSign i * momentumCovector (k a) i * momentumCovector (k b) i) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_one_mul]

theorem squareMass_two_null {ι : Type} [DecidableEq ι] (k : ι → Four) {a b : ι}
    (hab : a ≠ b) (ha : minkowski (k a) (k a) = 0) (hb : minkowski (k b) (k b) = 0) :
    squareMass k {a,b} = 2 * minkowski (k a) (k b) := by
  rw [squareMass, Finset.sum_pair hab]
  have hs : minkowski (k a) (k b) = minkowski (k b) (k a) := by
    unfold minkowski
    rw [real_inner_comm]
    ring
  simp only [minkowski, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right] at *
  linarith

theorem scalarExchange_squareMass {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : Constants) (k : ι → Four) (a b l : ι)
    (ha : l ≠ a) (hb : l ≠ b) (hnull : ∀ i, minkowski (k i) (k i) = 0) :
    scalarExchange c k a b l = -(c.vertex : ℂ)^2 / 4 *
      ((squareMass k {l,a} : ℂ) * (squareMass k {l,b} : ℂ) / (squareMass k {a,b} : ℂ)) := by
  dsimp only [scalarExchange]
  rw [wardDot_scalar_legs, wardDot_scalar_legs, squareMass_two_null k ha (hnull l) (hnull a),
    squareMass_two_null k hb (hnull l) (hnull b)]
  push_cast
  ring

local notation "I₄" => PairIndex 2 2

theorem scalar_tree_mandelstam (c : Constants) (k : I₄ → Four)
    (hzero : (∑ a, k a) = 0) (hnull : ∀ a, minkowski (k a) (k a) = 0)
    (hpair : ∀ A : Finset I₄, A.card = 2 → squareMass k A ≠ 0) :
    let S := -(squareMass k {Sum.inl 0, Sum.inl 1} : ℂ)
    let T := -(squareMass k {Sum.inl 0, Sum.inr 0} : ℂ)
    let U := -(squareMass k {Sum.inl 1, Sum.inr 0} : ℂ)
    tree c k (fun _ => scalarMode) =
      (c.vertex : ℂ)^2 / 4 * (T * U / S + S * U / T + S * T / U) := by
  intro S T U
  have he : (Finset.univ.erase (Sum.inr 1) : Finset I₄) =
      {Sum.inl 0, Sum.inl 1, Sum.inr 0} := by decide
  rw [scalar_tree_root c k (Sum.inr 1) (by decide) hzero hnull hpair, he,
    scalar_wardEuler_triple c k hnull (by decide) (by decide) (by decide)]
  rw [scalarExchange_squareMass c k _ _ _ (by decide) (by decide) hnull,
    scalarExchange_squareMass c k _ _ _ (by decide) (by decide) hnull,
    scalarExchange_squareMass c k _ _ _ (by decide) (by decide) hnull]
  have hm (a b : I₄) : squareMass k {a,b} = squareMass k {b,a} := by rw [Finset.pair_comm]
  rw [hm (Sum.inr 0) (Sum.inl 0), hm (Sum.inr 0) (Sum.inl 1), hm (Sum.inl 1) (Sum.inl 0)]
  dsimp only [S, T, U]
  simp only [div_neg, neg_mul, mul_neg, neg_neg]
  ring

end QG.Scalar.Scattering
