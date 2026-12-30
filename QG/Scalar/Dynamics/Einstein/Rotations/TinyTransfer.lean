import QG.Scalar.Dynamics.Einstein.Rotations.TinyFirst
import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree
import QG.Scalar.Dynamics.Einstein.Rotations.TinyInstalled
import QG.Scalar.Dynamics.Einstein.Rotations.TinyMove

/-! Transfer of the small applied norm of the two colours to the particle frame. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- A joint graph suffices for the first shifted free power of the
difference from the identity on the particle-cancelled entrance. -/
theorem tiny_installed_first {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (P Z : Unitary x.H x.H)
    (hMove : ∃ A ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph ((S.jointEnergy c.hbar 1).power 24) v z →
      let V := S.scaling L
      ‖Z (V v) - V v‖ ≤ A * L^(-3/4 : ℝ) * ‖z‖)
    (hInstalled : ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power k) v z →
      let R := x.F.scaling L
      let U := x.J.trans P.symm
      x.F.energy.graphBound 3 (R.symm (U (R v) - Z (R v))) (K/L * ‖z‖) ∧
      x.F.energy.graphBound 3 (R.symm (U (R v))) (K * ‖z‖)) :
    ∃ k : ℕ, ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v y : x.H.E},
      Graph ((S.jointEnergy c.hbar 1).power k) v y →
      let R := x.F.scaling L
      x.F.energy.graphBound 1 (R.symm (P.symm (x.J (R v))) - v)
        (K * L^(-1/2 : ℝ) * ‖y‖) := by
  obtain ⟨k, K, hK, hFull⟩ := hInstalled
  obtain ⟨A, hA, hColour⟩ := hMove
  let C := K+A+1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hE := (freeOrbit x.F c.quantum).positive
  have hG := S.joint_nonnegative c.quantum (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨max k 24, 3*C, by positivity, ?_⟩
  intro L hL v y hy R
  have hLp := zero_lt_one.trans_le hL
  let U := x.J.trans P.symm
  have hFree : x.F.energy.graphBound (max k 24 : ℕ) v ‖y‖ := by
    rw [hF]
    exact free_of_joint_graph S c.quantum (max k 24) hy
  obtain ⟨z, hz, hzN⟩ := hFree
  obtain ⟨z₀, hz₀, hz₀N⟩ := powerMono hE (Nat.cast_le.mpr (le_max_left k 24)) hz
  obtain ⟨z₁, hz₁, hz₁N⟩ := powerMono hE (show (3 : ℝ) ≤ ((max k 24 : ℕ) : ℝ) by
    exact_mod_cast (by omega : 3 ≤ max k 24)) hz
  obtain ⟨z₂, hz₂, hz₂N⟩ := powerMono hG (show (24 : ℝ) ≤ ((max k 24 : ℕ) : ℝ) by
    exact_mod_cast le_max_right k 24) hy
  obtain ⟨⟨s, hs, hsN⟩, t, ht, htN⟩ := hFull hL hz₀
  have hSmall : ‖U (R v) - Z (R v)‖ ≤ K * L^(-3/4 : ℝ) * ‖y‖ := by
    have hRate : K/L ≤ K*L^(-3/4 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hK
    rw [← R.symm.norm_map]
    exact (powerExpansive hE (by norm_num) hs).trans (hsN.trans
      (mul_le_mul hRate (hz₀N.trans hzN) (norm_nonneg _) (by positivity)))
  have hZ : ‖Z (R v) - R v‖ ≤ A * L^(-3/4 : ℝ) * ‖y‖ := by
    have he : R = S.scaling L := by dsimp only [R]; rw [hF]; rfl
    rw [he]
    exact (hColour hL hz₂).trans (mul_le_mul_of_nonneg_left hz₂N (by positivity))
  have hN : ‖R.symm (U (R v)) - v‖ ≤ C * ‖y‖ * L^(-3/4 : ℝ) := by
    rw [← R.norm_map, map_sub, R.apply_symm_apply]
    calc
      _ ≤ ‖U (R v) - Z (R v)‖ + ‖Z (R v) - R v‖ := by
        simpa only [dist_eq_norm] using dist_triangle (U (R v)) (Z (R v)) (R v)
      _ ≤ (K+A) * ‖y‖ * L^(-3/4 : ℝ) := (add_le_add hSmall hZ).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg y)) (by positivity)
  have h₃ : x.F.energy.graphBound 3 (R.symm (U (R v)) - v) (C * ‖y‖) := by
    refine ⟨t-z₁, graphSub ht hz₁, (norm_sub_le _ _).trans ?_⟩
    calc
      _ ≤ K * ‖y‖ + ‖y‖ := add_le_add
        (htN.trans (mul_le_mul_of_nonneg_left (hz₀N.trans hzN) hK)) (hz₁N.trans hzN)
      _ ≤ _ := by dsimp only [C]; nlinarith [mul_nonneg hA (norm_nonneg y)]
  have h := tiny_first_of_norm x.F.energy hE hL hN h₃
  rw [show 3 * (C * ‖y‖) * L^(-1/2 : ℝ) = 3*C * L^(-1/2 : ℝ) * ‖y‖ by ring] at h
  exact h

end QG.Scalar.Dynamics.Einstein
