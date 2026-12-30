import QG.Scalar.Fields.Occupation.OccupiedCubicTransfer
import QG.Scalar.Fields.Occupation.OccupiedSpinSlot
import QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators

/-! The retained factor of the occupied three-creation row. Its one
shifted slot is screened at the outgoing momentum, whereas its ball
occupancy is measured on the incoming list. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Boson Removal TensorTests Scattering
open private CubicTermIndex from QG.Scalar.Fields.Occupation.OccupiedCubicTransfer
open private ae_dm_to_shell from QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {n : ℕ}

private def shiftedList (j : Fin n) (p : Shell 3) (k : Shell n) : Shell n :=
  k + fun l => if l = j then ∑ i, p i else 0

private def retainedWeight (Λ η : ℝ) (ξ : Fin 3) (j : Fin n) (p : Shell 3) (k : Shell n) : ℝ :=
  let hit (l : Fin n) := dist (shiftedList j p k l) (p ξ) < η
  if hit j then (Λ + ∑ l, if hit l then (1 : ℝ) else 0)⁻¹ else 0

private def retainedSpin (Λ η : ℝ) (u : Lp ℂ 2 (dm n)) (p : Shell 3) (k : Shell n)
    (a : Spins n) : ℂ :=
  ∑ ξ, ∑ j : Fin n, (retainedWeight Λ η ξ j p k : ℂ) *
    cubicSpinSlot j (k j) (fun b => u (shiftedList j p k,b)) a

private theorem retained_term (Λ η : ℝ) (ξ : Fin 3) (j : Fin n) (K : Modes 3 → ℂ)
    (u : Lp ℂ 2 (dm n)) (p : Shell 3) (i : Spins 3) (k : Shell n) (a : Spins n) :
    (∑ d : Component, ∑ b : Component,
      cubicWeight Λ η ξ j d b ((p,i),(k,a)) *
        (K (p,i) * u (cubicIncoming j d b ((p,i),(k,a))))) =
      K (p,i) * (retainedWeight Λ η ξ j p k *
        cubicSpinSlot j (k j) (fun b => u (shiftedList j p k,b)) a) := by
  rw [cubicSpinSlot, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single (a j)]
  · have hIn : cubicIncoming j d (a j) ((p,i),(k,a)) =
        (shiftedList j p k, Function.update a j d) :=
      Prod.ext rfl (cubicIncoming_spin j d (a j) _ rfl)
    rw [hIn]
    have hM : cubicIncomingMomentum j ((p,i),(k,a)) = shiftedList j p k := rfl
    dsimp only [cubicWeight, retainedWeight]
    rw [hM]
    by_cases hj : dist (shiftedList j p k j) (p ξ) < η
    · simp only [hj, and_self, ite_true, div_eq_mul_inv, Complex.ofReal_inv]
      ring
    · simp [hj]
  · intro b _ hb
    simp only [cubicWeight, Ne.symm hb, false_and, ite_false, zero_mul]
  · simp

private theorem retained_read {K : Modes 3 → ℂ} (hK : MemLp K 2 (dm 3)) {Λ : ℝ}
    (hΛ : 0 < Λ) (η : ℝ) (u : Lp ℂ 2 (dm n)) :
    ∀ᵐ k : Shell n ∂volume, ∀ᵐ p : Shell 3 ∂volume, ∀ a : Spins n, ∀ i : Spins 3,
      (Complex.I • anchoredCubicLabelled hK hΛ η u : Lp ℂ 2 (dm (3+n)))
        (join (p,i) (k,a)) =
      Complex.I * K (p,i) * retainedSpin Λ η u p k a := by
  have hSmul := (join_preserving 3 n).quasiMeasurePreserving.ae
    (Lp.coeFn_smul Complex.I (anchoredCubicLabelled hK hΛ η u))
  have he : ∀ᵐ q ∂cubicProductMeasure n,
      (Complex.I • anchoredCubicLabelled hK hΛ η u : Lp ℂ 2 (dm (3+n)))
        (join q.1 q.2) =
      Complex.I * K q.1 * retainedSpin Λ η u q.1.1 q.2.1 q.2.2 := by
    filter_upwards [anchoredCubicLabelled_read hK hΛ η u, hSmul] with q hq hs
    rcases q with ⟨⟨p,i⟩,k,a⟩
    change (Complex.I • anchoredCubicLabelled hK hΛ η u : Lp ℂ 2 (dm (3+n)))
      (join (p,i) (k,a)) = Complex.I * anchoredCubicLabelled hK hΛ η u (join (p,i) (k,a)) at hs
    dsimp only [Prod.fst, Prod.snd] at hq ⊢
    rw [hs, hq, mul_assoc Complex.I]
    refine congrArg (Complex.I * ·) ?_
    simp only [CubicTermIndex, Fintype.sum_prod_type, retainedSpin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun j _ => ?_
    exact retained_term Λ η ξ j K u p i k a
  have hk := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae he)
  filter_upwards [ae_dm_to_shell hk] with k h
  rw [ae_all_iff]
  exact fun a => ae_dm_to_shell (h a)

end QG.Scalar.Fields.OccupiedSandwich
