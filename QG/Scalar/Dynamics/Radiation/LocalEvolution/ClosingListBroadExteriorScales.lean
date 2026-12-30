import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadAnnulusBand
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadGuardScales

/-! Uniform radius, frequency and grid bounds for the exterior cut. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (Windows)
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

theorem broad_exterior_scales (c : Constants) (W : Windows) (K : ℝ) :
    ∀ᶠ l : ℝ in atTop, let q := (W.stage (l^5):ℝ)^(-(23/32):ℝ)
      4*l*(l^2)⁻¹ ≤ c.mass^2*q ∧
      ∀ {s J : ℝ}, 1 ≤ s → 3 ≤ J → J ≤ 1+Real.log (1+s) →
        let u := wickVertexDyadicStageLength J
        let H := wickVertexDyadic_annulus s u
        (l^4 < s → ∀ p ∈ H, c.hbar*‖p‖ < (l^2)⁻¹) ∧
        (s ≤ l^(55/100:ℝ) → l^(-(56/100):ℝ) < c.hbar/(24*s*u)) ∧
        (l^(55/100:ℝ) ≤ s → 2*(K/s^2) ≤ c.mass^2*(4*(4*q)) ∧
          (∀ p ∈ H, c.hbar*‖p‖ ≤ l^(-(53/100):ℝ)) ∧
          ((∀ p ∈ H, (l^2)⁻¹ ≤ c.hbar*‖p‖) ∨
            (∀ p ∈ H, c.hbar*‖p‖ < l^(-(19/10):ℝ)))) := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hħ := c.quantum
  have hScale : Tendsto (fun l : ℝ => l^5) atTop atTop := tendsto_pow_atTop (by decide)
  have hLengthTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39/20)).eventually
    (broad_radius_log_power 1 (by norm_num : (0 : ℝ) < 1/390) zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hScale.eventually W.slow,
    hScale.eventually (W.unbounded.eventually_ge_atTop (1 : ℕ)),
    hScale.eventually (broad_radius_log_power 1 (by norm_num : (0 : ℝ) < 1/5) zero_lt_one),
    hLengthTop,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/32)).eventually_ge_atTop (4/c.mass^2),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 61/160)).eventually_ge_atTop (2*K/(c.mass^2*16)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/50)).eventually_ge_atTop (6*c.hbar),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/200)).eventually_ge_atTop (48/c.hbar)]
    with l hl hSlow hStage hStageLog hLengthLog hMassGain hCostGain hSoftGain hGapGain
  intro q
  have hl₀ := zero_lt_one.trans_le hl
  have hStage₁ : 1 ≤ (W.stage (l^5):ℝ) := by exact_mod_cast hStage
  have hStageMax : (W.stage (l^5):ℝ) ≤ l := calc
    _ ≤ 2+Real.log (1+l^5) := by linarith only [hSlow]
    _ ≤ (l^5)^(1/5:ℝ) := by simpa only [pow_one, one_mul] using hStageLog
    _ = l := by rw [← Real.rpow_natCast l 5, ← Real.rpow_mul hl₀.le]; norm_num
  have hq : l^(-(23/32):ℝ) ≤ q :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hStage₁) hStageMax (by norm_num)
  have hq₀ := (Real.rpow_pos_of_pos hl₀ (-(23/32):ℝ)).le.trans hq
  have hMassGain' : 4 ≤ l^(9/32:ℝ)*c.mass^2 :=
    (div_le_iff₀ (pow_pos hm 2)).mp hMassGain
  have hWideGain (a : ℝ) (ha : (1/50:ℝ) ≤ a) : 6*c.hbar ≤ l^a :=
    hSoftGain.trans (Real.rpow_le_rpow_of_exponent_le hl ha)
  have hGap : 48 ≤ l^(1/200:ℝ)*c.hbar := (div_le_iff₀ hħ).mp hGapGain
  refine ⟨?_, ?_⟩
  · calc
      _ = 4*l^(-1:ℝ) := by
        rw [Real.rpow_neg_one]
        field_simp [hl₀.ne']
      _ ≤ (l^(9/32:ℝ)*c.mass^2)*l^(-1:ℝ) :=
        mul_le_mul_of_nonneg_right hMassGain' (Real.rpow_nonneg hl₀.le _)
      _ = c.mass^2*l^(-(23/32):ℝ) := by
        rw [mul_comm (l^(9/32:ℝ)), mul_assoc, ← Real.rpow_add hl₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
  · intro s J hs hJ hJmax u H
    have hs₀ := zero_lt_one.trans_le hs
    have hLogJ : 0 ≤ Real.log J := Real.log_nonneg (by linarith only [hJ])
    have hu : 0 < u := by
      dsimp only [u, wickVertexDyadicStageLength]
      linarith only [Real.log_nonneg (show 1 ≤ 1+Real.log J by linarith only [hLogJ])]
    have huJ : u ≤ 1+J := by
      dsimp only [u, wickVertexDyadicStageLength]
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+Real.log J by positivity),
        Real.log_le_sub_one_of_pos (show 0 < J by linarith only [hJ])]
    have huMax (hsMax : s ≤ l^(39/20:ℝ)) : u ≤ l^(1/200:ℝ) := calc
      _ ≤ 2+Real.log (1+s) := by linarith only [huJ, hJmax]
      _ ≤ 2+Real.log (1+l^(39/20:ℝ)) := by gcongr
      _ ≤ (l^(39/20:ℝ))^(1/390:ℝ) := by simpa only [pow_one, one_mul] using hLengthLog
      _ = _ := by rw [← Real.rpow_mul hl₀.le]; norm_num
    have hDen : 0 < 24*s*u := by positivity
    have hAnn (p : Space3) (hp : p ∈ H) : 1/(24*s*u) ≤ ‖p‖ ∧ ‖p‖ ≤ 6/s := hp
    have hUpper (p : Space3) (hp : p ∈ H) : c.hbar*‖p‖ ≤ (6*c.hbar)/s := calc
      _ ≤ c.hbar*(6/s) := mul_le_mul_of_nonneg_left (hAnn p hp).2 hħ.le
      _ = _ := by ring
    refine ⟨?_, ?_, ?_⟩
    · intro hFar p hp
      refine (hUpper p hp).trans_lt ?_
      rw [← one_div, div_lt_div_iff₀ hs₀ (pow_pos hl₀ 2), one_mul]
      have hWide : 6*c.hbar ≤ l^2 := by
        simpa only [Real.rpow_two] using hWideGain 2 (by norm_num)
      calc
        _ ≤ l^2*l^2 := mul_le_mul_of_nonneg_right hWide (sq_nonneg _)
        _ = l^4 := (pow_add l 2 2).symm
        _ < _ := hFar
    · intro hNear
      have huSmall := huMax
        (hNear.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num)))
      apply (lt_div_iff₀ hDen).mpr
      calc
        _ = 24*(l^(-(56/100):ℝ)*(s*u)) := by ring
        _ ≤ 24*(l^(-(56/100):ℝ)*(l^(55/100:ℝ)*l^(1/200:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul hNear huSmall hu.le (Real.rpow_nonneg hl₀.le _))
            (Real.rpow_nonneg hl₀.le _)) (by norm_num)
        _ = 24*l^(-(1/200):ℝ) := by
          rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
          norm_num
        _ < _ := by
          rw [Real.rpow_neg hl₀.le, ← div_eq_mul_inv]
          exact (div_lt_iff₀ (Real.rpow_pos_of_pos hl₀ _)).mpr (by linarith only [hGap])
    · intro hMid
      refine ⟨?_, ?_, ?_⟩
      · have hsSq : l^(11/10:ℝ) ≤ s^2 := calc
          _ = (l^(55/100:ℝ))^2 := by rw [← Real.rpow_mul_natCast hl₀.le]; norm_num
          _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hl₀.le _) hMid 2
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (pow_pos hs₀ 2)).mpr
        calc
          _ ≤ l^(61/160:ℝ)*(c.mass^2*16) := (div_le_iff₀ (by positivity)).mp hCostGain
          _ = (c.mass^2*16)*(l^(-(23/32):ℝ)*l^(11/10:ℝ)) := by
            rw [← Real.rpow_add hl₀]; norm_num [mul_comm]
          _ ≤ (c.mass^2*16)*(q*s^2) := mul_le_mul_of_nonneg_left
            (mul_le_mul hq hsSq (Real.rpow_nonneg hl₀.le _) hq₀) (by positivity)
          _ = _ := by ring
      · intro p hp
        refine (hUpper p hp).trans ((div_le_iff₀ hs₀).mpr ?_)
        calc
          _ ≤ l^(1/50:ℝ) := hSoftGain
          _ = l^(-(53/100):ℝ)*l^(55/100:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left hMid (Real.rpow_nonneg hl₀.le _)
      · by_cases hSmall : s ≤ l^(39/20:ℝ)
        · left
          intro p hp
          have hVisibleGain : 24 ≤ c.hbar*l^(9/200:ℝ) := by
            have hGain := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1/200:ℝ) ≤ 9/200)) hħ.le
            linarith only [hGap.trans hGain]
          have hPrice : 24*s*u ≤ c.hbar*l^2 := calc
            _ = 24*(s*u) := by ring
            _ ≤ (c.hbar*l^(9/200:ℝ))*(l^(39/20:ℝ)*l^(1/200:ℝ)) :=
              mul_le_mul hVisibleGain
                (mul_le_mul hSmall (huMax hSmall) hu.le (Real.rpow_nonneg hl₀.le _))
                (mul_nonneg hs₀.le hu.le) (by positivity)
            _ = _ := by
              rw [mul_assoc c.hbar, ← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
              norm_num [Real.rpow_two]
          have hLower : (l^2)⁻¹ ≤ c.hbar*(1/(24*s*u)) := by
            rw [← one_div, mul_one_div, div_le_div_iff₀ (pow_pos hl₀ 2) hDen, one_mul]
            exact hPrice
          exact hLower.trans (mul_le_mul_of_nonneg_left (hAnn p hp).1 hħ.le)
        · right
          intro p hp
          refine (hUpper p hp).trans_lt ((div_lt_iff₀ hs₀).mpr ?_)
          calc
            _ ≤ l^(1/20:ℝ) := hWideGain _ (by norm_num)
            _ = l^(-(19/10):ℝ)*l^(39/20:ℝ) := by rw [← Real.rpow_add hl₀]; norm_num
            _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hSmall) (Real.rpow_pos_of_pos hl₀ _)

theorem broad_exterior_grid_scale (c : Constants) :
    ∀ᶠ l : ℝ in atTop, ∀ {d e : ℝ}, l^(99/100:ℝ)/4 ≤ d → |e-d| ≤ d/4000 →
      let t := l*(e/c.mass)/8
      t + 2*(6*c.hbar*l/c.mass) ≤ 21*t/20 := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).eventually_ge_atTop (8000*c.hbar)]
    with l hl hMin
  intro d e hLo hClose t
  have hd : 2000*c.hbar ≤ d := by linarith only [hLo, hMin]
  have he : 1920*c.hbar ≤ e := by
    linarith only [hd, (abs_le.mp hClose).1, c.quantum]
  have hTol : 2*(6*c.hbar*l/c.mass) ≤ t/20 := calc
    _ = ((1920*c.hbar)*(l/c.mass))/160 := by ring
    _ ≤ (e*(l/c.mass))/160 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (div_nonneg (zero_le_one.trans hl) hm.le)) (by norm_num)
    _ = _ := by dsimp only [t]; ring
  linarith only [hTol]

end QG.Scalar.Dynamics.Radiation
