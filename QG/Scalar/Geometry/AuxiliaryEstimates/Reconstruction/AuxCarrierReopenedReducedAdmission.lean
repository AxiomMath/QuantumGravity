import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedEstimates
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierSelectedOfferFourierEntrance

/-! Actual Fourier budgets for local admission of the reopened cutoff orbit. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private tendsto_weakScale_power from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCharacteristicDefect
open private reachedConfigurationReadout_add from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedConfigurationReadout

set_option maxRecDepth 6000
set_option maxHeartbeats 9000000

/-- The cubic supplier gives an actual order-20 entrance smaller than the
order-ten trial caps, for exponents in the displayed range. -/
theorem eventually_reopenedFourier_below_trial_caps (c : Constants)
    {K J Jφ : ℝ≥0∞} (hK : K < ∞) (hJ : J < ∞) (hJφ : Jφ < ∞)
    {α ξ κ : ℝ} (hα : 0 ≤ α) (hαcap : α < 1/100) (hξ : ξ ≤ α)
    (hκ : κ < 1/2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ S : ℝ in atTop,
      let ε := S ^ (-1/2000 : ℝ)
      let μ := weakScale S
      let cap := S ^ (1/100 : ℝ)
      let B := K * reopenedFourierValueBudget c J Jφ S α ξ κ
      let W := K * reopenedFourierRateBudget c J S α ξ κ
      0 ≤ ε ∧ ε ≤ 1 ∧ 0 < cap*μ^2 ∧ B < ENNReal.ofReal δ ∧
        B < ENNReal.ofReal (cap*μ^2) ∧ W < ENNReal.ofReal (cap*μ) := by
  let D := freeCarrierConstant c
  let C := K * (J + D + affineValueConstant + (Jφ + 1) + affineRateConstant)
  have hC : C < ∞ := by
    exact ENNReal.mul_lt_top hK (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨hJ,freeCarrierConstant_lt_top c⟩,affineValueConstant_lt_top⟩,
        ENNReal.add_lt_top.mpr ⟨hJφ,ENNReal.one_lt_top⟩⟩,affineRateConstant_lt_top⟩)
  have hGap : 0 < 1/100 - α := sub_pos.mpr hαcap
  have hGrow := (tendsto_rpow_atTop hGap).eventually_gt_atTop C.toReal
  have hVlim : Tendsto (fun S : ℝ => C.toReal * (S^α * weakScale S^2)) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero, zero_mul, pow_two] using
      (((tendsto_weakScale_power (b := α) (by linarith)).mul weakScale_tendsto_zero).const_mul C.toReal)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hGrow, hVlim.eventually_lt_const hδ,
    (tendsto_weakScale_power hκ).eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    weakScale_tendsto_zero.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with
      S hS hGrowth hVδ hRadius hμ₁
  dsimp
  let μ := weakScale S
  let X := S^α * μ^2
  let Y := S^α * μ
  have hS₀ : 0 < S := zero_lt_one.trans hS
  have hμ : 0 < μ := mul_pos (Real.rpow_pos_of_pos hS₀ _)
    (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hX : 0 < X := by dsimp only [X]; positivity
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hSmallScale : μ^2 ≤ μ := by
    simpa only [pow_two, one_mul] using (mul_le_mul_of_nonneg_right hμ₁ hμ.le)
  have hXY : X ≤ Y := mul_le_mul_of_nonneg_left hSmallScale (Real.rpow_nonneg hS₀.le _)
  have hPow : μ^2 * S^ξ ≤ X := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS.le hξ) (sq_nonneg μ)
  have hρ : carrierReopenRadius S κ ≤ X := by
    calc
      _ = μ^2 * (S^κ * μ) / 14 := by dsimp only [carrierReopenRadius, μ]; ring
      _ ≤ μ^2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 14)]
        exact (mul_le_of_le_one_right (sq_nonneg μ) hRadius).trans
          (le_mul_of_one_le_right (sq_nonneg μ) (by norm_num))
      _ ≤ X := le_mul_of_one_le_left (sq_nonneg μ) (Real.one_le_rpow hS.le hα)
  have hB : K * reopenedFourierValueBudget c J Jφ S α ξ κ ≤ C * ENNReal.ofReal X := by
    dsimp only [reopenedFourierValueBudget, periodicValueBall, carrierOfferValueBudget, carrierRestartBudget, C]
    rw [mul_max, mul_assoc]
    apply max_le
    · apply mul_le_mul' le_rfl
      calc
        _ ≤ J*ENNReal.ofReal X + D*ENNReal.ofReal X + affineValueConstant*ENNReal.ofReal X :=
          add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hPow)))
            (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hρ))
        _ = (J + D + affineValueConstant) * ENNReal.ofReal X := by rw [add_mul, add_mul]
        _ ≤ (J+D+affineValueConstant+(Jφ+1)+affineRateConstant)*ENNReal.ofReal X := by
          exact mul_le_mul' (le_self_add.trans le_self_add) le_rfl
    · rw [show S^α * weakScale S^2 = X from rfl]
      apply mul_le_mul' le_rfl
      calc
        _ ≤ Jφ*ENNReal.ofReal X + 1*ENNReal.ofReal X := by
          rw [one_mul]
          exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hPow)
        _ = (Jφ+1)*ENNReal.ofReal X := by rw [add_mul]
        _ ≤ (J+D+affineValueConstant+(Jφ+1)+affineRateConstant)*ENNReal.ofReal X := by
          exact mul_le_mul' ((le_add_self : _ ≤ (J+D+affineValueConstant)+(Jφ+1)).trans le_self_add) le_rfl
  have hW : K * reopenedFourierRateBudget c J S α ξ κ ≤ C * ENNReal.ofReal Y := by
    dsimp only [reopenedFourierRateBudget, periodicRateBall, carrierOfferRateBudget, carrierRestartBudget, C]
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    calc
      _ ≤ J*ENNReal.ofReal Y + D*ENNReal.ofReal Y + affineRateConstant*ENNReal.ofReal Y :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hPow.trans hXY))))
          (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hρ.trans hXY)))
      _ = (J+D+affineRateConstant)*ENNReal.ofReal Y := by rw [add_mul, add_mul]
      _ ≤ (J+D+affineValueConstant+(Jφ+1)+affineRateConstant)*ENNReal.ofReal Y := by
        exact mul_le_mul'
          (add_le_add (le_self_add.trans le_self_add : J+D ≤ J+D+affineValueConstant+(Jφ+1)) le_rfl) le_rfl
  rw [← ENNReal.ofReal_toReal hC.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hB hW
  have hPower : S^(1/100 - α : ℝ) * S^α = S^(1/100 : ℝ) := by
    rw [← Real.rpow_add hS₀]
    ring_nf
  have hCapX : C.toReal * X < S^(1/100 : ℝ) * μ^2 := by
    calc
      _ < S^(1/100 - α : ℝ) * X := mul_lt_mul_of_pos_right hGrowth hX
      _ = _ := by rw [show X = _ from rfl, ← mul_assoc, hPower]
  have hCapY : C.toReal * Y < S^(1/100 : ℝ) * μ := by
    calc
      _ < S^(1/100 - α : ℝ) * Y := mul_lt_mul_of_pos_right hGrowth hY
      _ = _ := by rw [show Y = _ from rfl, ← mul_assoc, hPower]
  refine ⟨Real.rpow_nonneg hS₀.le _, Real.rpow_le_one_of_one_le_of_nonpos hS.le (by norm_num),
    mul_pos (Real.rpow_pos_of_pos hS₀ _) (sq_pos_of_pos hμ), ?_, ?_, ?_⟩
  · exact hB.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hVδ)
  · exact hB.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hCapX)
  · exact hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hCapY)

/-- Read the actual reopened local orbit on the physical Fourier graph.
The constants are independent of the cutoff, phase and spatial point.
The local time of existence can still depend on the cutoff. -/
theorem exists_eventually_reopenedReduced_local_physical_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor)
    {K J Jφ : ℝ≥0∞} (hK : K < ∞) (hJ : J < ∞) (hJφ : Jφ < ∞)
    {α ξ κ : ℝ} (hα : 0 ≤ α) (hαcap : α < 1/100) (hξ : ξ ≤ α) (hκ : κ < 1/2) :
    ∃ A ≥ (0 : ℝ), ∀ᶠ S : ℝ in atTop,
      let μ := weakScale S
      let cap := S ^ (1/100 : ℝ)
      ∀ {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
      (E : CarrierReopenedFourierEntrance c Q t τ v Z a
        (K * reopenedFourierValueBudget c J Jφ S α ξ κ)
        (K * reopenedFourierRateBudget c J S α ξ κ)) (n : ℕ),
      ∃ (R : CarrierReopenedReducedInputs E) (r : ℝ) (u : ℝ → CylinderReducedState), 0 < r ∧
        u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (R.velocity k)) ∧
        ∀ s ∈ Ioo (-r) r,
          let aₛ := configurationSources 2 n R.configuration (u s)
          HasDerivAt u (cylinderCompressedField P M 2 n Q R.configuration (u s)) s ∧
          (u s).FourierReal ∧ (u s).MetricSymmetric ∧
          P.Fits 2 aₛ ∧ M.Fits 2 aₛ ∧ ‖cylinderMassSource M 2 aₛ‖ < 1/2 ∧
          (∀ k, cylinderCut n (u s k) = u s k) ∧
          (∀ (i : Axis) j, u s (.inr (i.succ,j)) = cylinderCut n (R.velocity (i.succ,j)) +
            cylinderCutDerivative Q n i (u s (.inl j))) ∧
          (∀ θ x, ‖reachedConfigurationReadout 2 n Q θ x R.configuration (u s)‖ ≤ A*(cap*μ^2)) ∧
          (∀ θ x,
            ∃ d : ReducedComponent → ℝ, ‖d‖ ≤ A*(cap*μ) ∧
              HasDerivAt (fun y => reachedConfigurationReadout 2 n Q θ x R.configuration (u y)) d s) ∧
          (∀ i j θ x,
            ∃ d : ℝ, ‖d‖ ≤ A*(cap*μ) ∧
              HasLineDerivAt ℝ (fun y => reachedConfigurationReadout 2 n Q θ y R.configuration (u s) j)
                d x (axis i)) := by
  obtain ⟨δ,hδ,hFlow⟩ := exists_reopenedReduced_localFlow P M
  obtain ⟨L,hL,hRead⟩ := exists_cylinderRescaled_sup_bound
  let N := ‖(auxFourierNormalization : ℂ)‖
  let A := N + 2*L.toReal
  have hA : 0 ≤ A := by dsimp only [A,N]; positivity
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_reopenedFourier_below_trial_caps c hK hJ hJφ hα hαcap hξ hκ hδ,
    eventually_gt_atTop (1 : ℝ)] with S hCaps hS
  intro μ cap Q t τ v Z a E n
  obtain ⟨_,_,hH,hBδ,hB,hW⟩ := hCaps
  have hU : 0 ≤ cap*μ := mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hS).le _) (weakScale_nonneg hS.le)
  let R := E.reducedInputs (hBδ.trans ENNReal.ofReal_lt_top) (hW.trans ENNReal.ofReal_lt_top)
  have hSmall : ‖R.configuration‖ < δ := by
    apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
    rw [ofReal_norm]
    exact R.config_enorm.trans_lt hBδ
  obtain ⟨r,hr,u,h₀,hu⟩ := hFlow R hSmall n (ε := 1) (H := cap*μ^2)
    zero_le_one le_rfl hH hW
  have hReadCut (f : CylinderL2) {U : ℝ} (hU : 0 ≤ U)
      (hf : carrierRescaledNorm 1 5 (fun l ξ => cylinderCut n f (l,ξ)) ≤ ENNReal.ofReal U)
      (θ : ℝ) (x : Space3) : ‖(cylinderCutReadout n Q θ x f).re‖ ≤ L.toReal*U := by
    let g : ModeDensity := fun l ξ => cylinderCut n f (l,ξ)
    have hg (l : ℤ) : Measurable (g l) := (Lp.stronglyMeasurable (cylinderCut n f)).measurable.comp
      (measurable_const.prodMk measurable_id)
    have hf₂ := (carrierRescaledNorm_order_mono_density 1 (by decide : 2 ≤ 5) hg).trans hf
    have he := hRead (ε := 1) zero_lt_one hg Q θ x
    simp only [Real.one_rpow,ENNReal.ofReal_one,mul_one] at he
    have hBound := he.trans (mul_le_mul' le_rfl hf₂)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hU)).mp
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hL.ne]
    rw [cylinderCutReadout_apply, Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans (by rwa [ofReal_norm])
  refine ⟨R,r,u,hr,h₀,?_⟩
  intro s hs
  obtain ⟨hD,hReal,hSym,hP,hM,hMass,hCut,hGrad,hHigh,hRates⟩ := hu s hs
  refine ⟨hD,hReal,hSym,hP,hM,hMass,hCut,hGrad,?_,?_,?_⟩
  · intro θ x
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hA hH.le)).mpr
    intro j
    have hf : ‖(evalMode Q (sourceDensity 2 (R.configuration j)) θ x).re‖ ≤ N*(cap*μ^2) := by
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) hH.le)).mp
      rw [Real.norm_eq_abs, ENNReal.ofReal_mul (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans ?_
      rw [ofReal_norm, show ENNReal.ofReal N = ‖(auxFourierNormalization : ℂ)‖ₑ from ofReal_norm _]
      exact (evalMode_enorm_le (s := 2) Q θ x
        (fun l => (sourceDensity_measurable 2 (R.configuration j) l).aestronglyMeasurable)).trans
        (mul_le_mul' le_rfl (((modeSourceNorm_order_mono (by decide : 2 ≤ 20) 1 _).trans
          (R.config_price j)).trans hB.le))
    have hv := hReadCut (u s (.inl j)) hH.le
      ((carrierReachedConfigurationHigh_bounds 1 5 n (u s) j).trans
        (ENNReal.ofReal_le_ofReal hHigh.le)) θ x
    rw [reachedConfigurationReadout_add]
    exact ((norm_add_le _ _).trans (add_le_add hf hv)).trans (by
      dsimp only [A]; nlinarith [mul_nonneg (show 0 ≤ L.toReal from ENNReal.toReal_nonneg) hH.le])
  · intro θ x
    refine ⟨fun j => (cylinderCutReadout n Q θ x (u s (.inr (0,j)))).re,?_,
      hasDerivAt_reachedConfigurationReadout 2 n Q θ x R.configuration u s
        (fun j => hasDerivAt_pi.mp hD (.inl j))⟩
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hA hU)).mpr
    intro j
    exact (hReadCut (u s (.inr (0,j))) hU (hRates (0,j)).le θ x).trans
      (mul_le_mul_of_nonneg_right (by
        dsimp only [A]
        linarith [norm_nonneg (auxFourierNormalization : ℂ), (ENNReal.toReal_nonneg : 0 ≤ L.toReal)]) hU)
  · intro i j θ x
    let k : ReducedRate := (i.succ,j)
    have hVcut := hReadCut (R.velocity k) hU
      ((carrierRescaledNorm_cut_le 1 5 n _).trans ((R.rate_price 1 zero_le_one le_rfl 5 (by decide) k).trans hW.le))
      θ x
    have hV : ‖(evalMode Q (phaseModeDerivative Q i (sourceDensity 2 (R.configuration j))) θ x).re‖ ≤ N*(cap*μ) := by
      rw [← evalMode_congr_ae Q θ x (R.spatial_rate i j)]
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) hU)).mp
      rw [Real.norm_eq_abs, ENNReal.ofReal_mul (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm _)).trans ?_
      rw [ofReal_norm, show ENNReal.ofReal N = ‖(auxFourierNormalization : ℂ)‖ₑ from ofReal_norm _]
      exact (evalMode_enorm_le (s := 20) Q θ x
        (fun l => ((Lp.stronglyMeasurable (R.velocity k)).measurable.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).trans
        (mul_le_mul' le_rfl ((R.rate_mode_price k 1 (Or.inl rfl)).trans hW.le))
    have hMoment : modeSourceNorm 1 1 (sourceDensity 2 (R.configuration j)) < ∞ :=
      ((modeSourceNorm_order_mono (by decide : 1 ≤ 20) 1 _).trans
        (R.config_price j)).trans_lt (hBδ.trans ENNReal.ofReal_lt_top)
    refine ⟨_,?_,hasLineDerivAt_reachedConfigurationReadout 2 n Q θ x R.configuration (u s)
      i j (R.velocity k) hMoment (hGrad i j)⟩
    exact ((norm_add_le _ _).trans (add_le_add
      (hReadCut (u s (.inr k)) hU (hRates k).le θ x)
      ((norm_sub_le _ _).trans (add_le_add hV hVcut)))).trans_eq (by dsimp only [A]; ring)

end QG.Scalar.Geometry.AuxiliaryPrice
