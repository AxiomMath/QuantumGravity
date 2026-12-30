import QG.Scalar.Geometry.Flow.CommutatorTerms
import QG.Scalar.Geometry.Flow.ForcedRelative

/-! The projected commutator costs one spatial order. Its derivative is
a sum of the next-order nonlinear terms and a single Hessian variation.
The estimates at order six and at every higher order hold on the same
ball and are independent of the frequency cutoff. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

variable {m n : ℕ} {c : Constants} {B : StationaryEnergy c} {y : Amp}

namespace PhaseGradient
variable (G : PhaseGradient B)

private theorem remainder_axis_bound (hm : 6 ≤ m) (hn : n ≤ m)
    (hy : inBall G.radius y) (hs : SmoothEnergy y) (a : Fin n → Axis) (j : Axis)
    {C : ℝ} (hc : 0 < C)
    (hC : ∀ k ≤ m+1, ‖iteratedFDeriv ℝ k (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C) :
    X 0 (spatialAxis j (G.wordRemainder a y)) ∧
    xNorm 0 (spatialAxis j (G.wordRemainder a y)) ≤
      ((Fintype.card (OrderedFinpartition (n+1)) : ℝ) + 1) *
        (C * (max 1 (xNorm (m-1) y)) ^ (m+1) * xNorm (m-1) y * xNorm m y) := by
  have he := G.wordRemainder_axis hy hs a j
  have hr := G.wordRemainder_X hy hs (Fin.cons j a)
  have hj := G.jet_X y ![spatialAxis j y, spatialWord a y]
  refine ⟨(lower_X (by decide) (x_of_ae (x_sub hr hj) he.symm)).1, ?_⟩
  rw [xNorm_zero_eq_normAmp, add_mul, one_mul]
  have h := normAmp_sub_le_add (amplitude_norm_of_X hr).1 (amplitude_norm_of_X hj).1
  have he' : normAmp (spatialAxis j (G.wordRemainder a y)) =
      normAmp (G.wordRemainder (Fin.cons j a) y - G.jet y ![spatialAxis j y, spatialWord a y]) := by
    unfold normAmp
    rw [Boson.realFrame_pair_congr he he]
  rw [he']
  exact h.trans (add_le_add (G.word_remainder_bound hm hc hy hs hC (Nat.succ_pos _)
    (Nat.succ_le_succ hn) (Fin.cons j a)) (G.hessian_shift_bound hm hn hy hs a j hC))

/-- Removing the linear principal part permits a uniform bound for the
whole projected Hamiltonian remainder, including the empty word. -/
theorem tame_remainders : ∃ r > 0, r ≤ G.radius ∧ G.TameRemainders r := by
  obtain ⟨r, hr, hrG, hjet⟩ := G.jet_uniform
  refine ⟨r, hr, hrG, ?_⟩
  intro m hm
  obtain ⟨C, hc, hC⟩ := hjet (m+1)
  let P (i : ℕ) := (Fintype.card (OrderedFinpartition (i+1)) : ℝ)
  let D := (∑ i ∈ Finset.range (m+1), P i) + 1
  have hP (i) : 0 ≤ P i := Nat.cast_nonneg _
  have hd : 0 < D := add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun i _ => hP i)) zero_lt_one
  refine ⟨3 * D * C, by positivity, ?_⟩
  intro y hy hs n hn a N
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le hrG⟩
  have haxis := G.remainder_axis_bound hm hn hyG hs a
  have hpart : P n + 1 ≤ D :=
    add_le_add_left (Finset.single_le_sum (fun i _ => hP i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) 1
  let R := C * (max 1 (xNorm (m-1) y)) ^ (m+1) * xNorm (m-1) y * xNorm m y
  have hR : 0 ≤ R := by
    have h₁ := xNorm_nonneg (m-1) y
    have h₂ := xNorm_nonneg m y
    dsimp [R]
    positivity
  have hx (j) := haxis j hc (hC y hy)
  obtain ⟨hv, hvb⟩ := vectorField_bound_of_spatial 0 (fun j => (hx j).1)
  rw [← energyCutoff_vectorField, ← xNorm_zero_eq_normAmp]
  refine (cutoff_order_bound N hv).2.trans (hvb.trans ?_)
  calc
    _ ≤ ∑ _ : Axis, D * R := Finset.sum_le_sum fun j _ =>
      (hx j).2.trans (mul_le_mul_of_nonneg_right hpart hR)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show Fintype.card Axis = 3 by rfl]
      push_cast
      dsimp only [R]
      ring

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
