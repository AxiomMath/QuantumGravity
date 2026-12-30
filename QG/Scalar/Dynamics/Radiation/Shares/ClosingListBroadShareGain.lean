import QG.Scalar.Dynamics.Einstein.Opening.OpeningGain

/-! Stage decay in the summed load of the active opening shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open Canonical.RadialDelay (Windows)
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private middle_stage_log middle_dyadic_below from QG.Scalar.Dynamics.Einstein.Rotations.MiddleDyadicPrice
open private newton_cubic_dyadic_sum from QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem gain_share_interpolation (p : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ j : ℝ in atTop, ∀ {x r : ℝ}, 0 ≤ x → 0 ≤ r →
      let u := wickVertexDyadicStageLength j
      x ≤ K*u^2*j^(-1/8 : ℝ) → x ≤ (144*u)^2*r →
        u^p * j^(1/64 : ℝ) * x ≤ ε * j^(-1/24 : ℝ) * r^(1/2 : ℝ) := by
  let D := ε^2 / (144^2*K)
  have hD : 0 < D := by unfold D; positivity
  have hSlow : ∀ᶠ j : ℝ in atTop, scaleCost j^(2*p+4) ≤ D*j^(1/96 : ℝ) := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos
      (by norm_num : (0 : ℝ) < 1/96) hD (2*p+4)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSlow] with j hj hS x r hx hr u hCap hRad
  have hj₀ := zero_lt_one.trans_le hj
  have hu : 0 ≤ u := by
    have hlog := Real.log_nonneg hj
    unfold u wickVertexDyadicStageLength
    linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + Real.log j)]
  have hUp : u^(2*p+4) ≤ D*j^(1/96 : ℝ) := by
    refine (pow_le_pow_left₀ hu ?_ _).trans hS
    have hlog := Real.log_le_log hj₀ (show j ≤ 2+j by linarith)
    unfold u scaleCost
    linarith only [middle_stage_log hj, hlog]
  have hSquare : x^2 ≤ (K*u^2*j^(-1/8 : ℝ)) * ((144*u)^2*r) := by
    rw [pow_two]
    exact mul_le_mul hCap hRad hx (by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow (ε * j^(-1/24 : ℝ)), mul_pow ε, ← Real.rpow_mul_natCast hj₀.le,
    show (-1/24 : ℝ) * (2 : ℕ) = -1/12 by norm_num,
    ← Real.rpow_mul_natCast hr, show (1/2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  calc
    _ ≤ (u^p * j^(1/64 : ℝ))^2 * ((K*u^2*j^(-1/8 : ℝ)) * ((144*u)^2*r)) :=
      mul_le_mul_of_nonneg_left hSquare (sq_nonneg _)
    _ = u^(2*p+4) * (144^2*K*r) * ((j^(1/64 : ℝ))^2 * j^(-1/8 : ℝ)) := by
      rw [pow_add, mul_comm 2 p, pow_mul]
      ring
    _ ≤ (D*j^(1/96 : ℝ)) * (144^2*K*r) * ((j^(1/64 : ℝ))^2 * j^(-1/8 : ℝ)) := by gcongr
    _ = ε^2 * j^(-1/12 : ℝ) * r := by
      rw [← Real.rpow_mul_natCast hj₀.le, ← Real.rpow_add hj₀,
        show (1/64 : ℝ) * (2 : ℕ) + -1/8 = -(3/32) by norm_num]
      calc
        _ = (D * (144^2*K))*r*(j^(1/96 : ℝ)*j^(-(3/32) : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hj₀, show (1/96 : ℝ) + -(3/32) = -1/12 by norm_num]
          unfold D
          rw [div_mul_cancel₀ _ (by positivity : 144^2*K ≠ 0), mul_right_comm]

/-- The total opening gain has an inverse stage power, uniformly on the
weighted unit ball and over finite sets of active shells. -/
theorem broad_share_gain {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (p : ℕ) {δ a A ε : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {B : ℝ}, 0 < B → B ≤ A*L → ∀ {f : Amp},
      Amplitude f → Amplitude (weightAmp (labelWeight 2) f) →
      normAmp (weightAmp (labelWeight 2) f) ≤ 1 → ∀ I : Finset ℕ,
      (∀ i ∈ I, OpeningActive w δ a L B f i) →
      ∑ i ∈ I, openingGain w p L f i ≤ ε * (W.stage (L^(98/100 : ℝ)) : ℝ)^(-1/24 : ℝ) := by
  classical
  let M := (1 - (1/2 : ℝ)^(1/2 : ℝ))⁻¹
  have hM : 0 < M := inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)))
  let η := (ε/2)/M
  have hη := div_pos (half_pos hε) hM
  obtain ⟨K, hK, hLoad⟩ := opening_active_load w hδ ha hA
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (gain_share_interpolation p (zero_lt_one.trans_le hK) hη)
  have hStage : Tendsto (fun l : ℝ => (W.stage (l^(98/100 : ℝ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (W.unbounded.comp (tendsto_rpow_atTop (by norm_num)))
  filter_upwards [hLoad, hStage.eventually_ge_atTop (max 1 J), eventually_gt_atTop (0 : ℝ)]
    with L hLoad hStageL hL B hB hTop f hf hf₂ h₂ I hI
  let R := idealColourCutRadius w
  let S : ℝ := W.stage (L^(98/100 : ℝ))
  let g (i : ℕ) := (min (L/R i) (R i/L))^(1/2 : ℝ)
  have hR (i : ℕ) : 0 < R i := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hS : 0 < S := zero_lt_one.trans_le ((le_max_left _ _).trans hStageL)
  have hBound (i : ℕ) (hi : i ∈ I) : openingGain w p L f i ≤ (η * S^(-1/24 : ℝ)) * g i := by
    have hStageI : S ≤ w.J i := by
      rw [hw.index]
      exact Nat.cast_le.mpr (W.increasing (hI i hi).1)
    have hj : J ≤ w.J i := (le_max_right _ _).trans (hStageL.trans hStageI)
    refine (hJ _ hj (openingLoad_nonneg ..) (by positivity [hR i])
      (hLoad hB hTop hf hf₂ h₂ i (hI i hi)) (opening_load_geometric w hL i hf hf₂ h₂)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hS hStageI (by norm_num)) hη.le)
      (by positivity [hR i])
  let I₁ := I.filter (fun i => R i ≤ L)
  let I₂ := I.filter (fun i => ¬ R i ≤ L)
  have hBelow : ∑ i ∈ I₁, g i ≤ M := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans
      (middle_dyadic_below w hL I₁ (fun _ hi => (Finset.mem_filter.mp hi).2))
    exact Real.rpow_le_rpow (by positivity [hR i]) (min_le_right _ _) (by norm_num)
  have hAbove : ∑ i ∈ I₂, g i ≤ M := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans
      (newton_cubic_dyadic_sum w hL I₂ (fun _ hi => le_of_not_ge (Finset.mem_filter.mp hi).2))
    exact Real.rpow_le_rpow (by positivity [hR i]) (min_le_left _ _) (by norm_num)
  have hSum : ∑ i ∈ I, g i ≤ M + M := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun i => R i ≤ L)]
    exact add_le_add hBelow hAbove
  calc
    _ ≤ ∑ i ∈ I, (η * S^(-1/24 : ℝ)) * g i := Finset.sum_le_sum hBound
    _ = (η * S^(-1/24 : ℝ)) * ∑ i ∈ I, g i := (Finset.mul_sum ..).symm
    _ ≤ (η * S^(-1/24 : ℝ)) * (M + M) :=
      mul_le_mul_of_nonneg_left hSum (mul_nonneg hη.le (Real.rpow_nonneg hS.le _))
    _ = (η*M + η*M) * S^(-1/24 : ℝ) := by ring
    _ = _ := by rw [show η*M = ε/2 from div_mul_cancel₀ _ hM.ne', add_halves]

end QG.Scalar.Dynamics.Radiation
