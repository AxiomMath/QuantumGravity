import QG.Scalar.Dynamics.Einstein.Rotations.TinyJointCut
import QG.Scalar.Dynamics.Einstein.Rotations.TinyFlow

/-! Removing the two physical colours on a comoving joint graph. -/

noncomputable section
open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering

set_option autoImplicit false

private theorem tiny_count_price {L : ℝ} (hL : 1 ≤ L) :
    let R := L^(1/32 : ℝ)
    (R/L)^(7/8 : ℝ) * ((⌈R⌉₊ : ℝ)+1)^2 ≤ 9 * L^(-3/4 : ℝ) := by
  intro R
  have hL₀ := zero_lt_one.trans_le hL
  have hR : 1 ≤ R := Real.one_le_rpow hL (by norm_num)
  have hRound : (⌈R⌉₊ : ℝ)+1 ≤ 3*R := by
    linarith only [Nat.ceil_lt_add_one (zero_le_one.trans hR), hR]
  calc
    _ ≤ (R/L)^(7/8 : ℝ) * (3*R)^2 := by gcongr
    _ = 9 * L^(-201/256 : ℝ) := by
      have hB : R/L = L^(1/32-1 : ℝ) := by rw [Real.rpow_sub hL₀, Real.rpow_one]
      rw [hB, mul_pow, show (3 : ℝ)^2 = 9 by norm_num, mul_left_comm,
        ← Real.rpow_mul hL₀.le, ← Real.rpow_two R]
      dsimp only [R]
      rw [← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)

/-- The forward physical rotation differs from the identity by a
decaying power of the dilation on the twenty-fourth joint graph. -/
theorem tiny_rotation_move {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (Z : Unitary completedHilbert completedHilbert)
    (hZ : w.Rotation C R ρ completedSectors Z) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : completedHilbert.E},
      Graph ((completedSectors.jointEnergy c.hbar 1).power 24) v z →
      let V := completedSectors.scaling L
      ‖Z (V v) - V v‖ ≤ K * L^(-3/4 : ℝ) * ‖z‖ := by
  obtain ⟨K, hK, hFlow⟩ := tiny_flow_increment C R hρ hρ₀ hρ₁ w Z hZ
  refine ⟨2+9*K, by positivity, ?_⟩
  intro L hL v z hz V
  let Y := L^(1/32 : ℝ)
  let m := ⌈Y⌉₊
  have hL₀ := zero_lt_one.trans_le hL
  have hB : 0 < Y / L := div_pos (Real.rpow_pos_of_pos hL₀ _) hL₀
  obtain ⟨u, hCount, hEnergy, huN, hTail⟩ := tiny_joint_cut c hL hz
  have hMove : ‖Z u - u‖ ≤ K * (9*L^(-3/4 : ℝ)) * ‖z‖ := by
    refine (hFlow hB hCount hEnergy).trans ?_
    rw [mul_assoc K _ (((m : ℝ)+1)^2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (tiny_count_price hL) hK) huN
      (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖Z (V v) - Z u‖ + ‖Z u - u‖ + ‖V v - u‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (V v) u] using
        (dist_triangle (Z (V v)) u (V v)).trans
          (add_le_add (dist_triangle (Z (V v)) (Z u) u) le_rfl)
    _ ≤ L^(-3/4 : ℝ) * ‖z‖ + K * (9*L^(-3/4 : ℝ)) * ‖z‖ + L^(-3/4 : ℝ) * ‖z‖ := by
      rw [← map_sub, Z.norm_map]
      exact add_le_add (add_le_add hTail hMove) hTail
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
