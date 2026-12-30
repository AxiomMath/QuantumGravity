import QG.Scalar.Fields.Newton.Cubic.NewtonKicks
import QG.Scalar.Fields.Newton.Cubic.NewtonRmsPair

/-! Transfer a first graph on the unplaced kick to RMS on the placed kick. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private newton_second_graph from QG.Scalar.Fields.Newton.Cubic.NewtonKicks

set_option autoImplicit false

/-- The separate prices on the two placed graphs leave enough decay in
the displacement error to transfer the first-graph RMS estimate. -/
theorem newton_kicks_pair {H : Hilbert} {D : Spectrum H} (hD : D.nonnegative)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {E d : ℝ} {u v y : H.E},
      |E| ≤ M → |d-E| ≤ ε/8 → ‖u‖ = 1 →
      D.graphBound 1 u (L^(1+1/8 : ℝ)) → D.graphBound 2 u (L^(2+1/8 : ℝ)) →
      ‖u-v‖ ≤ L^(-3/4 : ℝ) → Graph D.operator v y →
      ‖y - (L*d) • v‖ ≤ L^(1/2 : ℝ) → rms D u (L*E) (L*ε) := by
  let K := 4 + 2*M
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).eventually_gt_atTop (4*(1+M)/ε),
    (tendsto_rpow_atTop (by norm_num : 0 < (5/8 : ℝ))).eventually_ge_atTop (2*K/ε^2)]
    with L hL₁ hFirstScale hSecondScale
  intro E d u v y hE hd hu hGraph₁ hGraph₂ hErr hy hyNorm
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  obtain ⟨g, k, hg, hk, _, hkNorm⟩ := newton_second_graph hD hGraph₂
  obtain ⟨a, ha, haNorm⟩ := hGraph₁
  have hAg : Graph D.operator u (a-u) := (powerOne D u (a-u)).mp (by rwa [sub_add_cancel])
  have hgNorm : ‖g‖ ≤ 2 * L^(1+1/8 : ℝ) := by
    rw [graphUnique hg hAg]
    calc
      _ ≤ ‖a‖ + ‖u‖ := norm_sub_le _ _
      _ ≤ L^(1+1/8 : ℝ) + 1 := by rw [hu]; exact add_le_add haNorm le_rfl
      _ ≤ L^(1+1/8 : ℝ) + L^(1+1/8 : ℝ) :=
        add_le_add le_rfl (Real.one_le_rpow hL₁ (by norm_num))
      _ = _ := (two_mul _).symm
  have hLE : |L*E| ≤ L*M := by
    rw [abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hE hL.le
  apply newton_rms_of_pairing hg hk hy (mul_pos hL hε)
  · have hvNorm : ‖v‖ ≤ 2 := by
      calc
        _ = ‖(v-u)+u‖ := by rw [sub_add_cancel]
        _ ≤ ‖v-u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ L^(-3/4 : ℝ) + 1 := by rw [hu, norm_sub_rev v u]; exact add_le_add hErr le_rfl
        _ ≤ 2 := by linarith only [Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by norm_num : (-3/4 : ℝ) ≤ 0)]
    have hDiff : ‖y - (L*E) • v‖ ≤ L^(1/2 : ℝ) + L*ε/4 := by
      have hScalar : |L*d-L*E| ≤ L*(ε/8) := by
        rw [← mul_sub, abs_mul, abs_of_pos hL]
        exact mul_le_mul_of_nonneg_left hd hL.le
      calc
        _ = ‖(y - (L*d) • v) + (L*d-L*E) • v‖ := by rw [sub_smul]; congr 1; abel
        _ ≤ ‖y - (L*d) • v‖ + ‖(L*d-L*E) • v‖ := norm_add_le _ _
        _ ≤ L^(1/2 : ℝ) + (L*(ε/8))*2 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add hyNorm (mul_le_mul hScalar hvNorm (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have hErrorPrice : |L*E| * ‖u-v‖ ≤ M * L^(1/2 : ℝ) := by
      calc
        _ ≤ (L*M) * L^(-3/4 : ℝ) := mul_le_mul hLE hErr (norm_nonneg _) (mul_nonneg hL.le hM)
        _ = M * (L^(1 : ℝ) * L^(-3/4 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = M * L^(1/4 : ℝ) := by rw [← Real.rpow_add hL]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)) hM
    have hFirstPrice : (1+M) * L^(1/2 : ℝ) < L*ε/4 := by
      have hCut : 1+M < L^(1/2 : ℝ) * (ε/4) := by
        linarith only [(div_lt_iff₀ hε).mp hFirstScale]
      calc
        _ < (L^(1/2 : ℝ) * (ε/4)) * L^(1/2 : ℝ) :=
          mul_lt_mul_of_pos_right hCut (Real.rpow_pos_of_pos hL _)
        _ = _ := by
          rw [mul_right_comm, ← Real.rpow_add hL, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
          ring
    exact (add_le_add hDiff hErrorPrice).trans_lt (by linarith only [hFirstPrice])
  · have hTwiceScale : L * L^(1+1/8 : ℝ) = L^(2+1/8 : ℝ) := by
      calc
        _ = L^(1 : ℝ) * L^(1+1/8 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL]; norm_num
    have hTotal : ‖k‖ + |L*E| * ‖g‖ ≤ K * L^(2+1/8 : ℝ) := by
      calc
        _ ≤ 4 * L^(2+1/8 : ℝ) + (L*M) * (2 * L^(1+1/8 : ℝ)) :=
          add_le_add hkNorm (mul_le_mul hLE hgNorm (norm_nonneg _) (mul_nonneg hL.le hM))
        _ = K * L^(2+1/8 : ℝ) := by rw [← hTwiceScale]; dsimp only [K]; ring
    have hCut : K ≤ L^(5/8 : ℝ) * (ε^2/2) := by
      linarith only [(div_le_iff₀ (sq_pos_of_pos hε)).mp hSecondScale]
    calc
      _ ≤ (K * L^(2+1/8 : ℝ)) * L^(-3/4 : ℝ) :=
        mul_le_mul hTotal hErr (norm_nonneg _) (by dsimp only [K]; positivity)
      _ = K * L^(11/8 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hL]; norm_num
      _ ≤ (L^(5/8 : ℝ) * (ε^2/2)) * L^(11/8 : ℝ) :=
        mul_le_mul_of_nonneg_right hCut (Real.rpow_nonneg hL.le _)
      _ = _ := by
        rw [mul_right_comm, ← Real.rpow_add hL, show (5/8 : ℝ) + 11/8 = 2 by norm_num, Real.rpow_two]
        ring

end QG.Scalar.Fields
