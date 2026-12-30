import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWeightedOverlap
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

/-! Uniform frequency alternatives for the enlarged annulus of a retained dyad. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem broad_annulus_band (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {d B s J : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      d/8 ≤ c.mass*B → c.mass*B ≤ 8*d → B^(2/3:ℝ) ≤ s →
      3 ≤ J → J ≤ 1+Real.log (1+s) →
      let H := wickVertexDyadic_annulus s (wickVertexDyadicStageLength J)
      (∀ p ∈ H, c.hbar*‖p‖ ≤ l^(-(53/100):ℝ)) ∧
      ((∀ p ∈ H, (B^3)⁻¹ ≤ frequency c p) ∨
        (∀ p ∈ H, c.hbar*‖p‖ < (l^2)⁻¹)) := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  have hħ := c.quantum
  have hScaleTop := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/2)
  have hLogTop := hScaleTop.eventually
    (broad_radius_log_power 1 (by norm_num : (0:ℝ) < 2/25) zero_lt_one)
  filter_upwards [eventually_ge_atTop (1:ℝ), hLogTop,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).eventually_ge_atTop (32*c.mass),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/100)).eventually_ge_atTop (6*c.hbar),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 6/25)).eventually_ge_atTop (24*c.mass/c.hbar),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually_ge_atTop (6*c.hbar)]
    with l hl hLog hMassGain hSoftGain hVisibleGain hHiddenGain
  intro d B s J hd₀ _hd₁ hB₀ _hB₁ hBs hJ hJmax H
  have hl₀ := zero_lt_one.trans_le hl
  have hBmin : l^(49/50:ℝ) ≤ B := by
    apply (mul_le_mul_iff_right₀ (show 0 < 32*c.mass by positivity)).mp
    calc
      _ ≤ l^(1/100:ℝ) * l^(49/50:ℝ) :=
        mul_le_mul_of_nonneg_right hMassGain (Real.rpow_nonneg hl₀.le _)
      _ = l^(99/100:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ (32*c.mass)*B := by linarith only [hd₀, hB₀]
  have hB := (Real.rpow_pos_of_pos hl₀ _).trans_le hBmin
  have hs : 0 < s := (Real.rpow_pos_of_pos hB _).trans_le hBs
  have hsMin : l^(3/5:ℝ) ≤ s := calc
    _ ≤ l^(49/75:ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = (l^(49/50:ℝ))^(2/3:ℝ) := by rw [← Real.rpow_mul hl₀.le]; norm_num
    _ ≤ B^(2/3:ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hl₀.le _) hBmin (by norm_num)
    _ ≤ s := hBs
  let len := wickVertexDyadicStageLength J
  have hLogJ : 0 ≤ Real.log J := Real.log_nonneg (by linarith only [hJ])
  have hLen : 0 < len := by
    dsimp only [len, wickVertexDyadicStageLength]
    linarith only [Real.log_nonneg (show 1 ≤ 1 + Real.log J by linarith only [hLogJ])]
  have hLenJ : len ≤ 1+J := by
    dsimp only [len, wickVertexDyadicStageLength]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log J by positivity),
      Real.log_le_sub_one_of_pos (show 0 < J by linarith only [hJ])]
  have hAnn (p : Space3) (hp : p ∈ H) : 1/(24*s*len) ≤ ‖p‖ ∧ ‖p‖ ≤ 6/s := hp
  have hUpper (p : Space3) (hp : p ∈ H) : c.hbar*‖p‖ ≤ (6*c.hbar)/s := calc
    _ ≤ c.hbar*(6/s) := mul_le_mul_of_nonneg_left (hAnn p hp).2 hħ.le
    _ = _ := by ring
  refine ⟨?_, ?_⟩
  · intro p hp
    refine (hUpper p hp).trans ((div_le_iff₀ hs).mpr ?_)
    calc
      _ ≤ l^(7/100:ℝ) := hSoftGain
      _ = l^(-(53/100):ℝ)*l^(3/5:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsMin (Real.rpow_nonneg hl₀.le _)
  · by_cases hr : s ≤ l^(5/2:ℝ)
    · left
      have hLenMax : len ≤ l^(1/5:ℝ) := calc
        _ ≤ 2 + Real.log (1+s) := by linarith only [hLenJ, hJmax]
        _ ≤ 2 + Real.log (1+l^(5/2:ℝ)) := by
          gcongr
        _ ≤ (l^(5/2:ℝ))^(2/25:ℝ) := by simpa only [pow_one, one_mul] using hLog
        _ = _ := by rw [← Real.rpow_mul hl₀.le]; norm_num
      have hGain : 24*c.mass ≤ c.hbar*l^(6/25:ℝ) := by
        simpa only [mul_comm c.hbar] using (div_le_iff₀ hħ).mp hVisibleGain
      have hPrice : c.mass*(24*s*len) ≤ c.hbar*B^3 := calc
        _ = (24*c.mass)*(s*len) := by ring
        _ ≤ (c.hbar*l^(6/25:ℝ))*(l^(5/2:ℝ)*l^(1/5:ℝ)) :=
          mul_le_mul hGain (mul_le_mul hr hLenMax hLen.le (Real.rpow_nonneg hl₀.le _))
            (mul_nonneg hs.le hLen.le) (mul_nonneg hħ.le (Real.rpow_nonneg hl₀.le _))
        _ = c.hbar*(l^(49/50:ℝ))^3 := by
          rw [← Real.rpow_mul_natCast hl₀.le, mul_assoc c.hbar,
            ← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.rpow_nonneg hl₀.le _) hBmin 3) hħ.le
      have hLower : c.mass*(B^3)⁻¹ ≤ c.hbar*(1/(24*s*len)) := by
        rw [← div_eq_mul_inv, mul_one_div,
          div_le_div_iff₀ (pow_pos hB 3) (by positivity)]
        exact hPrice
      intro p hp
      apply (mul_le_mul_iff_right₀ hm).mp
      rw [mass_mul_frequency]
      exact hLower.trans (mul_le_mul_of_nonneg_left (hAnn p hp).1 hħ.le)
    · right
      intro p hp
      refine (hUpper p hp).trans_lt ((div_lt_iff₀ hs).mpr ?_)
      rw [mul_comm (l^2)⁻¹ s, ← div_eq_mul_inv]
      apply (lt_div_iff₀ (pow_pos hl₀ 2)).mpr
      calc
        _ ≤ l^(1/2:ℝ)*l^2 := mul_le_mul_of_nonneg_right hHiddenGain (sq_nonneg _)
        _ = l^(5/2:ℝ) := by rw [← Real.rpow_natCast l 2, ← Real.rpow_add hl₀]; norm_num
        _ < _ := lt_of_not_ge hr

end QG.Scalar.Dynamics.Radiation
