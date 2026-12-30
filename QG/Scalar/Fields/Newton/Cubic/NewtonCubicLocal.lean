import QG.Scalar.Fields.Newton.Profiles.NewtonProfileRegion
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseRegionPrice

/-! The infrared label weight pays for the quadratic translation of all
active Newton shells, without growth in the incident scale. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Dynamics.Radiation
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private idealColourLocalRegion_measurable
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {N : ℕ}

/-- Pull the physical annulus back through the dilation and use its upper
radius against the singular part of the order-zero label weight. -/
theorem newton_cubic_local_center (w : SplittingWindows N c) (n : ℕ) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hW : Amplitude (weightAmp (labelWeight 0) f)) :
    normAmp (idealColourLocalCenter w n (dilate L (L • f))) ≤
      L * (6*L/idealColourCutRadius w n)^(3/4:ℝ) * normAmp (weightAmp (labelWeight 0) f) := by
  let R := idealColourCutRadius w n
  let A := idealColourLocalRegion w n
  let I := (fun k : Space3 => L⁻¹ • k) ⁻¹' A
  let W := I.indicator (fun _ => (1 : ℝ))
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w n)
  have hScale : Continuous (fun k : Space3 => L⁻¹ • k) := by fun_prop
  have hI : MeasurableSet I := (idealColourLocalRegion_measurable w n).preimage hScale.measurable
  have hWk (k : Space3) : |W k| ≤ (6*L/R)^(3/4:ℝ) * |labelWeight 0 k| := by
    by_cases hk : k ∈ I
    · have hReg : ‖L⁻¹ • k‖ ∈ Icc (1/(24*R*wickVertexDyadicStageLength (w.J n))) (6/R) := hk
      have hℓ := zero_lt_one.trans_le (idealColourCut_stage w n).1
      have hLow : 0 < ‖L⁻¹ • k‖ := (by positivity :
        0 < 1/(24*R*wickVertexDyadicStageLength (w.J n))).trans_le hReg.1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hLow
      have hk₀ : 0 < ‖k‖ := pos_of_mul_pos_right hLow (inv_nonneg.mpr hL.le)
      have hUpper := hReg.2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hUpper
      have hkU : ‖k‖ ≤ 6*L/R := calc
        _ = L * (L⁻¹ * ‖k‖) := by rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
        _ ≤ L * (6/R) := mul_le_mul_of_nonneg_left hUpper hL.le
        _ = _ := by ring
      rw [show W k = 1 from indicator_of_mem hk _, abs_one, abs_of_nonneg (labelWeight_nonneg 0 k)]
      calc
        _ = ‖k‖^(3/4:ℝ) * ‖k‖^(-3/4:ℝ) := by rw [← Real.rpow_add hk₀]; norm_num
        _ ≤ (6*L/R)^(3/4:ℝ) * (labelWeight 0 k) := by
          refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hkU (by norm_num)) ?_ (by positivity) (by positivity)
          simp only [labelWeight, pow_zero, one_mul]
          exact le_add_of_nonneg_left zero_le_one
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  have hWeighted := weightAmp_budget hf (measurable_const.indicator hI) hW
    (Real.rpow_nonneg (by positivity : 0 ≤ 6*L/R) _) hWk
  have hCut : weightAmp W f = I.indicator f := by
    funext k i
    by_cases hk : k ∈ I <;> simp [W, weightAmp, hk]
  rw [hCut] at hWeighted
  have hMem (k : Space3) : L • k ∈ I ↔ k ∈ A := by
    change L⁻¹ • (L • k) ∈ A ↔ k ∈ A
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have hEq : idealColourLocalCenter w n (dilate L (L • f)) = dilate L (L • I.indicator f) := by
    funext k i
    change A.indicator (dilate L (L • f)) k i = dilate L (L • I.indicator f) k i
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      change _ * (L • f (L • k)) i = _ * (L • I.indicator f (L • k)) i
      rw [indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk]
      change (0 : ℂ) = _ * (L • I.indicator f (L • k)) i
      rw [indicator_of_notMem (fun h => hk ((hMem k).mp h))]
      simp
  rw [hEq, normAmp_dilate hL, normAmp_real_smul _ hWeighted.1, abs_of_pos hL, mul_assoc]
  exact mul_le_mul_of_nonneg_left hWeighted.2 hL.le

private theorem newton_cubic_stage_price {j : ℝ} (hj : 1 ≤ j) :
    wickVertexDyadicStageLength j ^ 122 ≤ (18 : ℝ)^122 * j^8 := by
  have hj₀ := zero_lt_one.trans_le hj
  have hLog : 0 ≤ Real.log j := Real.log_nonneg hj
  have hLogLog : Real.log (1 + Real.log j) ≤ Real.log j := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by positivity)]
  have hPower := Real.log_le_rpow_div hj₀.le (by norm_num : (0 : ℝ) < 1/16)
  have hOne : 1 ≤ j^(1/16:ℝ) := Real.one_le_rpow hj (by norm_num)
  have hLength : wickVertexDyadicStageLength j ≤ 18*j^(1/16:ℝ) := by
    unfold wickVertexDyadicStageLength
    linarith only [hLogLog, hPower, hOne]
  have hPositive : 0 ≤ wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    exact add_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right hLog))
  calc
    _ ≤ (18*j^(1/16:ℝ))^122 := pow_le_pow_left₀ hPositive hLength _
    _ = (18:ℝ)^122 * j^(122/16:ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hj₀.le]
      congr 2
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by rw [← Real.rpow_natCast j 8]; exact Real.rpow_le_rpow_of_exponent_le hj (by norm_num))
      (by positivity)

private theorem newton_cubic_dyadic_sum (w : SplittingWindows N c) {L : ℝ} (hL : 0 < L)
    (I : Finset ℕ) (hR : ∀ n ∈ I, L ≤ idealColourCutRadius w n) :
    (∑ n ∈ I, (L/idealColourCutRadius w n)^(1/2:ℝ)) ≤ (1 - (1/2:ℝ)^(1/2:ℝ))⁻¹ := by
  classical
  let q := (1/2:ℝ)^(1/2:ℝ)
  have hq : 0 ≤ q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  by_cases hEmpty : I.Nonempty
  · let m := I.min' hEmpty
    have hm := hR m (Finset.min'_mem I hEmpty)
    have hMin (n : ℕ) (hn : n ∈ I) : m ≤ n := Finset.min'_le I n hn
    have hDecay (n : ℕ) (hn : n ∈ I) : (L/idealColourCutRadius w n)^(1/2:ℝ) ≤ q^(n-m) := by
      have hEq : idealColourCutRadius w n = idealColourCutRadius w m * (2:ℝ)^(n-m) := by
        unfold idealColourCutRadius
        rw [← pow_add]
        congr 1
        have := hMin n hn
        omega
      have hRatio : L/idealColourCutRadius w n ≤ (1/2:ℝ)^(n-m) := calc
        _ = (L/idealColourCutRadius w m)/(2:ℝ)^(n-m) := by rw [hEq, div_div]
        _ ≤ 1/(2:ℝ)^(n-m) := div_le_div_of_nonneg_right
          ((div_le_one (hL.trans_le hm)).mpr hm) (by positivity)
        _ = _ := by rw [one_div, one_div, inv_pow]
      refine (Real.rpow_le_rpow (div_nonneg hL.le (zero_lt_one.trans_le
        (idealColourCut_radius_one w n)).le) hRatio (by norm_num)).trans_eq ?_
      dsimp only [q]
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hInject : Set.InjOn (fun n : ℕ => n-m) (↑I : Set ℕ) := by
      intro i hi j hj he
      have hi' := hMin i hi
      have hj' := hMin j hj
      change i-m = j-m at he
      omega
    refine (Finset.sum_le_sum hDecay).trans ?_
    rw [← Finset.sum_image (f := fun k : ℕ => q^k) hInject, ← tsum_geometric_of_lt_one hq hq₁]
    exact (summable_geometric_of_lt_one hq hq₁).sum_le_tsum _ (fun _ _ => by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty]
    exact inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)

/-- Every finite subset of the active dyadic shells has a uniform
quadratic translation price on the order-zero weighted amplitude. -/
theorem newton_cubic_local_cost (w : SplittingWindows N c) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight 0) f) → ∀ z (I : Finset ℕ),
      (∀ n ∈ I, newtonProfileRegion w z L n) →
      pulseQuadraticCost w L (dilate L (L • f)) I ≤ C * normAmp (weightAmp (labelWeight 0) f) := by
  let q := (1/2:ℝ)^(1/2:ℝ)
  let K := (18:ℝ)^122 * (pulseShellWidth w + 1) * (6:ℝ)^(3/4:ℝ)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hWidth := pulseShellWidth_one w
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K * (1-q)⁻¹, mul_nonneg hK (inv_nonneg.mpr (sub_nonneg.mpr hq.le)), ?_⟩
  intro L hL f hf hW z I hI
  let M := normAmp (weightAmp (labelWeight 0) f)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hL₀ := zero_lt_one.trans_le hL
  have hJ (n : ℕ) : 1 ≤ w.J n := (by norm_num : (1:ℝ) ≤ 3).trans (w.stage n).1
  have hR (n : ℕ) (hn : n ∈ I) : L ≤ idealColourCutRadius w n :=
    (le_mul_of_one_le_right hL₀.le (one_le_pow₀ (hJ n))).trans (hI n hn).2.1
  unfold pulseQuadraticCost
  calc
    _ ≤ ∑ n ∈ I, (K*M) * (L/idealColourCutRadius w n)^(1/2:ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      let R := idealColourCutRadius w n
      let ℓ := wickVertexDyadicStageLength (w.J n)
      have hR₀ : 0 < R := hL₀.trans_le (hR n hn)
      have hRatio : 1 ≤ R/L := (le_div_iff₀ hL₀).mpr (by simpa only [one_mul] using hR n hn)
      have hStagePower : (w.J n)^8 ≤ (R/L)^(1/4:ℝ) := by
        have h := Real.rpow_le_rpow (pow_nonneg (zero_le_one.trans (hJ n)) 32)
          ((le_div_iff₀ hL₀).mpr (mul_comm L _ ▸ (hI n hn).2.1)) (by norm_num : (0:ℝ) ≤ 1/4)
        rwa [← Real.rpow_natCast_mul (zero_le_one.trans (hJ n)),
          show (↑(32 : ℕ) : ℝ)*(1/4) = ↑(8 : ℕ) by norm_num, Real.rpow_natCast] at h
      have hWidth' : pulseShellWidth w + R/L ≤ (pulseShellWidth w + 1)*(R/L) := by
        rw [add_mul, one_mul]
        exact add_le_add (le_mul_of_one_le_right (zero_le_one.trans hWidth) hRatio) le_rfl
      have hPowers : (R/L)^(1/4:ℝ) * (6*L/R)^(3/4:ℝ) = (6:ℝ)^(3/4:ℝ) * (L/R)^(1/2:ℝ) := by
        have hLR : 0 < L/R := div_pos hL₀ hR₀
        rw [show R/L = (L/R)⁻¹ by rw [inv_div], Real.inv_rpow hLR.le, ← Real.rpow_neg hLR.le,
          show 6*L/R = 6*(L/R) by ring, Real.mul_rpow (by norm_num) hLR.le,
          mul_left_comm, ← Real.rpow_add hLR]
        norm_num
      have hStage : ℓ^122 ≤ (18:ℝ)^122 * (R/L)^(1/4:ℝ) :=
        (newton_cubic_stage_price (hJ n)).trans (mul_le_mul_of_nonneg_left hStagePower (by positivity))
      have hCancel : R⁻¹ * L * (R/L) = 1 := by field_simp
      unfold pulseShellCost
      change ℓ^122 * R⁻¹ * normAmp (idealColourLocalCenter w n (dilate L (L • f))) *
        (pulseShellWidth w + R/L) ≤ _
      calc
        _ ≤ ((18:ℝ)^122 * (R/L)^(1/4:ℝ)) * R⁻¹ * (L * (6*L/R)^(3/4:ℝ) * M) *
            ((pulseShellWidth w + 1)*(R/L)) := by
          have hPrice := mul_le_mul_of_nonneg_right hStage (inv_nonneg.mpr hR₀.le)
          have hCenter := newton_cubic_local_center w n hL₀ hf hW
          have hWidth₀ : 0 ≤ pulseShellWidth w + R/L :=
            add_nonneg (zero_le_one.trans hWidth) (div_nonneg hR₀.le hL₀.le)
          have hPrice₀ : 0 ≤ (18:ℝ)^122 * (R/L)^(1/4:ℝ) * R⁻¹ := by positivity
          have hCenter₀ : 0 ≤ L * (6*L/R)^(3/4:ℝ) * M :=
            mul_nonneg (mul_nonneg hL₀.le (Real.rpow_nonneg (by positivity) _)) hM
          exact mul_le_mul (mul_le_mul hPrice hCenter (Real.sqrt_nonneg _) hPrice₀)
            hWidth' hWidth₀ (mul_nonneg hPrice₀ hCenter₀)
        _ = (18:ℝ)^122 * (pulseShellWidth w + 1) * M *
            ((R/L)^(1/4:ℝ) * (6*L/R)^(3/4:ℝ)) * (R⁻¹ * L * (R/L)) := by ac_rfl
        _ = _ := by rw [hPowers, hCancel, mul_one]; dsimp only [K]; ac_rfl
    _ = (K*M) * ∑ n ∈ I, (L/idealColourCutRadius w n)^(1/2:ℝ) := by rw [Finset.mul_sum]
    _ ≤ (K*M) * (1-q)⁻¹ :=
      mul_le_mul_of_nonneg_left (newton_cubic_dyadic_sum w hL₀ I hR) (mul_nonneg hK hM)
    _ = _ := by ring

end QG.Scalar.Fields
