import QG.Scalar.Geometry.Flow.SpatialChain
import QG.Scalar.Geometry.Flow.JetUniform

/-! A nonlinear term of order at most m+1 has at most one factor beyond
X_(m-1) after the two strong weights are included. That factor is tested
in the unweighted slot of the gradient jet. -/

noncomputable section
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

variable {m n : ℕ} {c : Constants} {B : StationaryEnergy c} {y : Amp}

theorem spatialWord_norm_le (hs : SmoothEnergy y) (hn : n ≤ m) (a : Fin n → Axis) :
    normAmp (spatialWord a y) ≤ xNorm m y := by
  rw [← xNorm_zero_eq_normAmp]
  exact (spatialWord_bound 0 a (hs _)).2.trans (lower_X (by omega) (hs m)).2

theorem spatialWord_coordinates_le (hs : SmoothEnergy y) (hn : 2 + n ≤ m) (a : Fin n → Axis) :
    ‖coordinates 2 (spatialWord a y)‖ ≤ xNorm m y := by
  obtain ⟨hx, h⟩ := spatialWord_bound 2 a (hs _)
  exact (coordinates_norm_le_xNorm hx).trans (h.trans (lower_X hn (hs _)).2)

private theorem pow_le_tame {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m+1) :
    L ^ (k-1) ≤ (max 1 L) ^ (m+1) * L := by
  have hp : L ^ (k-2) ≤ (max 1 L) ^ (m+1) :=
    (pow_le_pow_left₀ hL (le_max_right 1 L) _).trans
      (pow_le_pow_right₀ (le_max_left 1 L) (by omega))
  calc
    _ = L ^ (k-2) * L := by rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hL

namespace PhaseGradient
variable (G : PhaseGradient B)

/-- The quantitative estimate on each nonlinear partition, retaining a
lower-order factor even when it is small. -/
theorem nonlinear_term_bound (hy : inBall G.radius y) (hs : SmoothEnergy y)
    (hm : 6 ≤ m) (hn : 0 < n) (hnm : n ≤ m+1) (a : Fin n → Axis)
    (p : OrderedFinpartition n) (hp : p ≠ singleBlock hn)
    {C : ℝ} (hC : ∀ k ≤ m+1,
      ‖iteratedFDeriv ℝ k (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C) :
    normAmp (G.jet y (blockWords a y p)) ≤
      C * (max 1 (xNorm (m-1) y)) ^ (m+1) * xNorm (m-1) y * xNorm m y := by
  obtain ⟨hl, j, hj, hother⟩ := nonlinear_block_orders hn p hp
  have hb (i) : X 2 (blockWords a y p i) :=
    (spatialWord_bound 2 (a ∘ p.emb i) (hs _)).1
  have hsmall (i) (hij : i ≠ j) :
      ‖coordinates 2 (blockWords a y p i)‖ ≤ xNorm (m-1) y := by
    have hi := hother i hij
    exact spatialWord_coordinates_le hs (by omega) (a ∘ p.emb i)
  have hj' : normAmp (blockWords a y p j) ≤ xNorm m y :=
    spatialWord_norm_le hs (by omega) (a ∘ p.emb j)
  have hlen := p.length_le.trans hnm
  have hjet := hC _ hlen
  have hc := (norm_nonneg _).trans hjet
  refine (G.jet_weak hy hb j hsmall).trans ?_
  apply mul_le_mul _ hj' (Real.sqrt_nonneg _) (by have := xNorm_nonneg (m-1) y; positivity)
  rw [mul_assoc C]
  exact mul_le_mul hjet (pow_le_tame (xNorm_nonneg _ _) hl hlen)
    (pow_nonneg (xNorm_nonneg _ _) _) hc

/-- The constants depend only on the order and on the single-radius jet
bounds. The order of the largest factor can reach m, even at length m+1. -/
theorem word_remainder_bound (hm : 6 ≤ m) {C : ℝ} (hc : 0 < C)
    (hy : inBall G.radius y) (hs : SmoothEnergy y)
    (hC : ∀ k ≤ m+1, ‖iteratedFDeriv ℝ k (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C)
    (hn : 0 < n) (hnm : n ≤ m+1) (a : Fin n → Axis) :
    normAmp (G.wordRemainder a y) ≤
      (Fintype.card (OrderedFinpartition n) : ℝ) *
        (C * (max 1 (xNorm (m-1) y)) ^ (m+1) * xNorm (m-1) y * xNorm m y) := by
  let s := Finset.univ.erase (singleBlock hn)
  let V := C * (max 1 (xNorm (m-1) y)) ^ (m+1) * xNorm (m-1) y * xNorm m y
  have hV : 0 ≤ V := by
    have := xNorm_nonneg (m-1) y
    have := xNorm_nonneg m y
    dsimp [V]
    positivity
  refine (G.wordRemainder_le_sum hy hs hn a).trans ?_
  calc
    _ ≤ ∑ _p ∈ s, V := Finset.sum_le_sum fun p hp =>
      G.nonlinear_term_bound hy hs hm hn hnm a p (Finset.mem_erase.mp hp).1 hC
    _ = (s.card : ℝ) * V := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hV

/-- The extra term when differentiating the commutator has one first
derivative and one derivative of possibly maximal order. -/
theorem hessian_shift_bound (hm : 6 ≤ m) (hn : n ≤ m)
    (hy : inBall G.radius y) (hs : SmoothEnergy y) (a : Fin n → Axis) (j : Axis)
    {C : ℝ} (hC : ∀ k ≤ m+1, ‖iteratedFDeriv ℝ k (physicalRiesz ∘ G.load) (coordinates 2 y)‖ ≤ C) :
    normAmp (G.jet y ![spatialAxis j y, spatialWord a y]) ≤
      C * (max 1 (xNorm (m-1) y)) ^ (m+1) * xNorm (m-1) y * xNorm m y := by
  let v : Fin 2 → Amp := ![spatialAxis j y, spatialWord a y]
  have hx (i) : X 2 (v i) := by
    fin_cases i
    · exact (spatialAxis_bound 2 j (hs _)).1
    · exact (spatialWord_bound 2 a (hs _)).1
  have hb (i : Fin 2) (hi : i ≠ 1) : ‖coordinates 2 (v i)‖ ≤ xNorm (m-1) y := by
    have he : i = 0 := by omega
    rw [he]
    obtain ⟨h, h'⟩ := spatialAxis_bound 2 j (hs _)
    exact (coordinates_norm_le_xNorm h).trans (h'.trans (lower_X (by omega) (hs _)).2)
  have h₂ := hC 2 (by omega)
  have hc := (norm_nonneg _).trans h₂
  refine (G.jet_weak hy hx 1 hb).trans ?_
  have hnonneg := xNorm_nonneg (m-1) y
  apply mul_le_mul _ (spatialWord_norm_le hs hn a) (Real.sqrt_nonneg _) (by positivity)
  rw [mul_assoc C]
  exact mul_le_mul h₂ (pow_le_tame hnonneg le_rfl (by omega)) (pow_nonneg hnonneg _) hc

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
