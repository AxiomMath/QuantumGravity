import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTaylor
import QG.Witness.Apparatus

/-! The recoil estimate on the original field leg with an arbitrary receiver. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Binding.PrivatePhase

open QG.ScalarModel QG.Recognition QG.Witness
open PrivateTaylor (Moment ball phaseOp monomial coefficient)
open private ball_measurable from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateTaylor

variable {c : Constants} (x : Realized c) {D K : Hilbert} (J : Split x.H D K)

private theorem pull_mul (A B : Op x.H) :
    J.left.pull (A * B) = J.left.pull A * J.left.pull B := by
  apply onTotal (pairTotal J)
  rintro ⟨a, b⟩
  simp only [mul_apply_eq_comp, J.first]

/-- The remainder composed with the field momentum cut has the same operator norm bound. -/
theorem cut_remainder_norm (L : ℝ) (positive : Bool) (X : Space3) (k : ℕ)
    (hL : 0 ≤ L) (hsmall : ‖X‖ * L ≤ 1/2) :
    ‖(phaseOp x positive X - ∑ a : Moment k, coefficient positive X a • monomial x L a) *
        RowMomentum.cut x (ball L)‖ ≤ 2 * (‖X‖ * L) ^ (k+1) := by
  let Q := RowMomentum.cut x (ball L)
  have hQ : IsStarProjection Q := RowMomentum.cut_projection x (ball_measurable L)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hfixed : Q (Q v) = Q v :=
    congrArg (fun A : Op x.H => A v) hQ.isIdempotentElem.eq
  have hv := PrivateTaylor.taylor_remainder x L positive X k (Q v) hL hsmall hfixed
  simp only [mul_apply_eq_comp, sub_apply, sum_apply,
    smul_apply]
  exact hv.trans (mul_le_mul_of_nonneg_left (contractionNorm hQ.norm_le v) (by positivity))

/-- The uniform Taylor remainder on the joint carrier, for every vector fixed by the left cut. -/
theorem taylor_remainder (L : ℝ) (positive : Bool) (X : Space3) (k : ℕ) (v : K.E)
    (hL : 0 ≤ L) (hsmall : ‖X‖ * L ≤ 1/2)
    (hv : J.left.pull (RowMomentum.cut x (ball L)) v = v) :
    ‖J.left.pull (phaseOp x positive X) v -
        ∑ a : Moment k, coefficient positive X a • J.left.pull (monomial x L a) v‖ ≤
      2 * (‖X‖ * L) ^ (k+1) * ‖v‖ := by
  let R : Op x.H := phaseOp x positive X - ∑ a : Moment k, coefficient positive X a • monomial x L a
  let Q := RowMomentum.cut x (ball L)
  have hnorm : ‖J.left.pull (R * Q)‖ ≤ 2 * (‖X‖ * L) ^ (k+1) :=
    (pullNorm J.left.toOperation _).trans (cut_remainder_norm x L positive X k hL hsmall)
  have h := ((J.left.pull (R * Q)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
  rw [pull_mul x J R Q, mul_apply_eq_comp, show J.left.pull Q v = v from hv] at h
  simpa only [R, map_sub, map_sum, map_smul, sub_apply,
    sum_apply, smul_apply] using h

/-- The recoil commutator on a vector whose moments intertwine and whose two endpoints are supported. -/
theorem phase_commutator (L : ℝ) (positive : Bool) (X : Space3) (k : ℕ)
    (U : Unitary K K) (v : K.E) (hL : 0 ≤ L) (hsmall : ‖X‖ * L ≤ 1/2)
    (hv : J.left.pull (RowMomentum.cut x (ball L)) v = v)
    (huv : J.left.pull (RowMomentum.cut x (ball L)) (U v) = U v)
    (h : ∀ a : Moment k, U (J.left.pull (monomial x L a) v) =
      J.left.pull (monomial x L a) (U v)) :
    ‖U (J.left.pull (phaseOp x positive X) v) - J.left.pull (phaseOp x positive X) (U v)‖ ≤
      4 * (‖X‖ * L) ^ (k+1) * ‖v‖ := by
  let A := J.left.pull (phaseOp x positive X)
  let T (w : K.E) := ∑ a : Moment k, coefficient positive X a • J.left.pull (monomial x L a) w
  have hT : U (T v) = T (U v) := by simp only [T, map_sum, map_smul, h]
  have h₀ : ‖A v - T v‖ ≤ 2 * (‖X‖ * L) ^ (k+1) * ‖v‖ :=
    taylor_remainder x J L positive X k v hL hsmall hv
  have h₁ : ‖A (U v) - T (U v)‖ ≤ 2 * (‖X‖ * L) ^ (k+1) * ‖U v‖ :=
    taylor_remainder x J L positive X k (U v) hL hsmall huv
  change ‖U (A v) - A (U v)‖ ≤ _
  have he : U (A v) - A (U v) = U (A v - T v) + (T (U v) - A (U v)) := by
    rw [map_sub, hT]
    abel
  rw [he]
  calc
    _ ≤ ‖U (A v - T v)‖ + ‖T (U v) - A (U v)‖ := norm_add_le _ _
    _ ≤ (2 * (‖X‖ * L) ^ (k+1) * ‖v‖) + (2 * (‖X‖ * L) ^ (k+1) * ‖v‖) := by
      rw [U.norm_map, norm_sub_rev (T (U v))]
      rw [U.norm_map] at h₁
      exact add_le_add h₀ h₁
    _ = _ := by ring


end QG.Scalar.Binding.PrivatePhase
