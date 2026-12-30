import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftLegCut
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! The high-frequency count of the scaled Newton ray is paid by the
hard part of the coherent displacement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Fields
open private soft_count_tail from QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftLegCut
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_real_smul ordinaryStone_exists
  from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048

private def rayHardWeight (c : Constants) (L : ℝ) (k : Space3) : ℝ :=
  if L^(1/4 : ℝ) ≤ frequency c k then 1 else 0

private theorem rayHardWeight_measurable (c : Constants) (L : ℝ) :
    Measurable (rayHardWeight c L) :=
  measurable_const.ite
    (measurableSet_le measurable_const (measurable_const.mul measurable_norm)) measurable_const

private theorem rayHardWeight_budget (c : Constants) {L : ℝ} (hL : 0 < L)
    {q : Space3 → ℝ} (hq : ∀ k, 0 ≤ q k ∧ q k ≤ labelWeight 1 k) (k : Space3) :
    |rayHardWeight c L k * q k| ≤ (c.length^64 * (L^16)⁻¹) * |labelWeight 65 k| := by
  rw [abs_of_nonneg (labelWeight_nonneg _ _)]
  unfold rayHardWeight
  split_ifs with hk
  · rw [one_mul, abs_of_nonneg (hq k).1]
    refine (hq k).2.trans ?_
    have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
    have hK : L^(1/4:ℝ) ≤ c.length * (1 + ‖k‖) :=
      hk.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le)
    have hPow := pow_le_pow_left₀ (Real.rpow_nonneg hL.le (1/4:ℝ)) hK 64
    rw [← Real.rpow_mul_natCast hL.le, show (1/4:ℝ) * (64:ℕ) = (16:ℕ) by norm_num,
      Real.rpow_natCast, mul_pow] at hPow
    have hRatio : 1 ≤ c.length^64 * (L^16)⁻¹ * (1 + ‖k‖)^64 := by
      rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hL _), one_mul]
      exact hPow
    have hWeight : labelWeight 65 k = (1 + ‖k‖)^64 * labelWeight 1 k := by
      unfold labelWeight
      rw [show (65 : ℕ) = 64 + 1 by decide, pow_add, mul_assoc]
    rw [hWeight, ← mul_assoc]
    exact le_mul_of_one_le_left (labelWeight_nonneg _ _) hRatio
  · rw [zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg
      (Real.sqrt_nonneg (c.G * c.hbar)) _) (inv_nonneg.mpr (pow_nonneg hL.le _)))
      (labelWeight_nonneg _ _)

private theorem rayHardWeight_vanishes (c : Constants) {L : ℝ} (hL : 0 < L)
    (hGap : c.length / c.hbar < L^(1/8:ℝ))
    {v : completedHilbert.E}
    (hv : (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v) :
    Graph (Spectrum.operator ((sharpAdditiveObservable _ (rayHardWeight_measurable c L)).spectral
      completedSectors)) v 0 := by
  let A := sharpAdditiveObservable _ (rayHardWeight_measurable c L)
  apply (A.spectral_graph completedSectors freqMeas v 0).mpr
  intro n
  have h := (shellEnergy c.hbar 1).spectral_event completedSectors (Iic (L^(1/8:ℝ)))
    measurableSet_Iic n v
  rw [show ((shellEnergy c.hbar 1).spectral completedSectors).P (Iic (L^(1/8:ℝ))) v = v
    from hv] at h
  filter_upwards [h, Fields.wave_zero completedSectors n] with k hk hz
  rw [hz]
  by_cases hb : (shellEnergy c.hbar 1).value n k ≤ L^(1/8:ℝ)
  · have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
    have hw (i : Fin n) : rayHardWeight c L (k i) = 0 := by
      apply ite_eq_right
      have hLeg : c.hbar * ‖k i‖ ≤ (shellEnergy c.hbar 1).value n k := by
        refine (le_add_of_nonneg_right zero_le_one).trans ?_
        change c.hbar * ‖k i‖ + 1 ≤ ∑ j, (c.hbar * ‖k j‖ + 1)
        exact Finset.single_le_sum (f := fun j : Fin n => c.hbar * ‖k j‖ + 1)
          (fun j _ => add_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) zero_le_one)
          (Finset.mem_univ i)
      have hPrice : c.length / c.hbar * L^(1/8:ℝ) < L^(1/4:ℝ) := by
        calc
          _ < L^(1/8:ℝ) * L^(1/8:ℝ) :=
            mul_lt_mul_of_pos_right hGap (Real.rpow_pos_of_pos hL _)
          _ = _ := by rw [← Real.rpow_add hL]; norm_num
      refine not_le.mpr (lt_of_le_of_lt ?_ hPrice)
      rw [frequency, div_mul_eq_mul_div]
      apply (le_div_iff₀ c.quantum).mpr
      calc
        c.length * ‖k i‖ * c.hbar = c.length * (c.hbar * ‖k i‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hLeg.trans hb) hc.le
    have hA : A.value n k = 0 := by
      change (∑ i, rayHardWeight c L (k i)) = 0
      simp only [hw, Finset.sum_const_zero]
    rw [hA, freq, Complex.ofReal_zero, zero_smul]
    rfl
  · rw [ite_eq_right (show (shellEnergy c.hbar 1).value n k ∉ Iic (L^(1/8:ℝ)) from hb)] at hk
    rw [hk, smul_zero]
    rfl

/-- Uniformly on the small comoving joint band, all legs of the scaled
displaced column can be cut below the same physical frequency. -/
theorem newton_ray_leg_cut_scaled (c : Constants) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ D * L^(1/4:ℝ) →
      ∀ v : completedHilbert.E,
        (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
        ‖v‖ ≤ 1 →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        ∃ y, ‖u-y‖ ≤ (L^8)⁻¹ ∧ ∀ n, ∀ᵐ k ∂volume,
          completedSectors.wave n y k ≠ 0 → ∀ i, frequency c (k i) < L^(-(3/4):ℝ) := by
  let S := completedSectors
  let K := c.length^64
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C,hC,price⟩ := marked_ordinary_stone_graph_price S c.quantum
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/4)).eventually_ge_atTop D,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually_gt_atTop (c.length / c.hbar),
    (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).eventually_ge_atTop (K*(2*C+1))]
    with L hL hCost hGap hLarge
  intro f hf hfW h65 v hv hvN u
  have hL₀ := zero_lt_one.trans_le hL
  let w := rayHardWeight c L
  let hw := rayHardWeight_measurable c L
  let F : Amp := L • f
  let g := weightAmp w F
  let B := K * (L^16)⁻¹
  have hB : 0 ≤ B := mul_nonneg hK (by positivity)
  have hF := line_valid hf L
  have hFW (j : ℕ) : Amplitude (weightAmp (labelWeight j) F) := by
    rw [show F = L • f from rfl, weightAmp_real_smul]
    exact line_valid (hfW j) L
  have hN : normAmp (weightAmp (labelWeight 65) F) ≤ L^2 := by
    rw [show F = L • f from rfl, weightAmp_real_smul, normAmp_real_smul _ (hfW 65),
      abs_of_pos hL₀, pow_two]
    refine mul_le_mul_of_nonneg_left (h65.trans ?_) hL₀.le
    exact (mul_le_mul_of_nonneg_right hCost (Real.rpow_nonneg hL₀.le _)).trans_eq
      (by rw [← Real.rpow_add hL₀]; norm_num)
  have hFN : normAmp F ≤ L^2 := by
    have hDom (k : Space3) : |(1:ℝ)| ≤ 1 * |labelWeight 65 k| := by
      rw [abs_one, one_mul, abs_of_nonneg (labelWeight_nonneg _ _)]
      exact labelWeight_ge_one 65 k
    have p := (weightAmp_budget (w := fun _ => 1) hF measurable_const (hFW 65)
      zero_le_one hDom).2
    have he : weightAmp (fun _ => 1) F = F := by
      funext k
      change (1 : ℂ) • F k = F k
      exact one_smul _ _
    rw [one_mul, he] at p
    exact p.trans hN
  have cutBudget {q : Space3 → ℝ} (hm : Measurable q)
      (hq : ∀ k, 0 ≤ q k ∧ q k ≤ labelWeight 1 k) :
      Amplitude (weightAmp (fun k => w k * q k) F) ∧
        normAmp (weightAmp (fun k => w k * q k) F) ≤ B * L^2 := by
    obtain ⟨hamp,hNorm⟩ := weightAmp_budget hF (hw.mul hm) (hFW 65) hB
      (rayHardWeight_budget c hL₀ hq)
    exact ⟨hamp,hNorm.trans (mul_le_mul_of_nonneg_left hN hB)⟩
  have hgBudget : Amplitude g ∧ normAmp g ≤ B * L^2 := by
    simpa only [mul_one] using cutBudget measurable_const
      (fun k => ⟨zero_le_one, labelWeight_ge_one 1 k⟩)
  have hCommute : weightAmp (labelWeight 1) g = weightAmp w (weightAmp (labelWeight 1) F) := by
    funext k i
    simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  have hgOne : Amplitude (weightAmp (labelWeight 1) g) ∧
      normAmp (weightAmp (labelWeight 1) g) ≤ B * L^2 := by
    have hEq : weightAmp (labelWeight 1) g =
        weightAmp (fun k => w k * labelWeight 1 k) F := by
      funext k i
      simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hEq]
    exact cutBudget (LabelBounds.measurable_labelWeight 1)
      (fun k => ⟨labelWeight_nonneg _ _, le_rfl⟩)
  have hJoint := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨z, hz, hzN⟩ := newton_projected_power hJoint (p := 1) zero_le_one
    (Real.rpow_nonneg hL₀.le (1/8:ℝ)) v
  rw [hv] at hz
  obtain ⟨z₁,hz₁,hz₁N⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum zero_le_one hz).2
  have hFirst : ‖z₁‖ ≤ 2*L := by
    refine hz₁N.trans (hzN.trans ?_)
    rw [Real.rpow_one]
    refine (mul_le_of_le_one_right (by positivity) hvN).trans ?_
    have hr : L^(1/8:ℝ) ≤ L := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (by norm_num : (1/8:ℝ) ≤ 1)
    linarith only [hr,hL]
  have hgI : Amplitude (Complex.I • g) := amplitude_smul _ hgBudget.1
  have hgIEq : weightAmp (labelWeight 1) (Complex.I • g) =
      Complex.I • weightAmp (labelWeight 1) g := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
    ring
  have hgI₁ : Amplitude (weightAmp (labelWeight 1) (Complex.I • g)) := by
    rw [hgIEq]
    exact amplitude_smul _ hgOne.1
  have hgIN : normAmp (weightAmp (labelWeight 1) (Complex.I • g)) ≤ B * L^2 := by
    rw [← ampLp_norm hgI₁, hgIEq, ampLp_smul _ hgOne.1, norm_smul, Complex.norm_I,
      one_mul, ampLp_norm hgOne.1]
    exact hgOne.2
  obtain ⟨X,hX⟩ := ordinaryStone_exists S hgI
  obtain ⟨ℓ,hℓ,hℓN⟩ := price hgI hgI₁ hX hz₁
  have hGraph := sharpAdditiveObservable_graph_displacement c.quantum S hw hF (hFW 1)
    hgBudget.1 (hCommute ▸ hgOne.1) hX hz₁ (rayHardWeight_vanishes c hL₀ hGap hv) hℓ
  let a := S.displacement F v
  let A := sharpAdditiveObservable (fun k => w (L • k)) (hw.comp (by fun_prop))
  let y := (A.spectral S).P (Iio 1) u
  refine ⟨y,?_,?_⟩
  · change ‖S.scaling L a - (A.spectral S).P (Iio 1) (S.scaling L a)‖ ≤ _
    rw [newton_band_scaling S hw hL₀ measurableSet_Iio a, ← map_sub,
      LinearIsometryEquiv.norm_map]
    refine (soft_count_tail hGraph).trans ?_
    rw [LinearIsometryEquiv.norm_map, zero_add]
    have hMean : |(pairAmp F g).re| ≤ normAmp F * normAmp g :=
      (Complex.abs_re_le_norm _).trans (pair_bound hF hgBudget.1)
    calc
      _ ≤ ‖ℓ‖ + |(pairAmp F g).re| * ‖v‖ := (norm_add_le _ _).trans_eq
        (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ C * (B*L^2) * (2*L) + (L^2 * (B*L^2)) := by
        refine add_le_add (hℓN.trans ?_) ((mul_le_of_le_one_right (abs_nonneg _) hvN).trans ?_)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hgIN hC.le) hFirst
            (norm_nonneg z₁) (mul_nonneg hC.le (mul_nonneg hB (pow_nonneg hL₀.le 2)))
        · exact hMean.trans (mul_le_mul hFN hgBudget.2 (Real.sqrt_nonneg _)
            (pow_nonneg hL₀.le 2))
      _ = (2*C)*(B*L^3) + B*L^4 := by ring
      _ ≤ (2*C)*(B*L^4) + B*L^4 := by
        have hPow : L^3 ≤ L^4 := pow_le_pow_right₀ hL (by decide)
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPow hB) (mul_nonneg zero_le_two hC.le)) le_rfl
      _ = (2*C+1) * (B*L^4) := by ring
      _ = K*(2*C+1) * (L^12)⁻¹ := by
        have hInv : (L^16)⁻¹ * L^4 = (L^12)⁻¹ := by
          rw [show L^16 = L^4 * L^12 from pow_add L 4 12, mul_inv_rev, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hL₀.ne'), mul_one]
        rw [show B*L^4 = K * ((L^16)⁻¹ * L^4) from mul_assoc .., hInv]
        ring
      _ ≤ (L^8)⁻¹ := by
        calc
          _ ≤ L^4 * (L^12)⁻¹ := mul_le_mul_of_nonneg_right hLarge (by positivity)
          _ = _ := by
            rw [mul_comm (L^4), show L^12 = L^4 * L^8 from pow_add L 4 8, mul_inv_rev,
              mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL₀.ne'), mul_one]
  · intro n
    filter_upwards [A.spectral_event S (Iio 1) measurableSet_Iio n u] with k hk hne i
    have hInside : A.value n k < 1 := by
      by_contra h
      exact hne (hk.trans (ite_eq_right (show A.value n k ∉ Iio (1:ℝ) from h)))
    by_contra h
    have hScale : frequency c (L • k i) = L * frequency c (k i) := by
      rw [frequency, frequency, norm_smul, Real.norm_of_nonneg hL₀.le]
      ring
    have hHard : L^(1/4:ℝ) ≤ frequency c (L • k i) := by
      rw [hScale]
      calc
        _ = L * L^(-(3/4):ℝ) := by
          conv_rhs => lhs; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL₀]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt h) hL₀.le
    have hOne : w (L • k i) = 1 := ite_eq_left hHard
    change (∑ j, w (L • k j)) < 1 at hInside
    exact hInside.not_ge (hOne.symm.trans_le (Finset.single_le_sum (f := fun j => w (L • k j))
      (fun j _ => by unfold w rayHardWeight; split <;> norm_num) (Finset.mem_univ i)))

/-- Uniformly on the small comoving joint band, all legs of the scaled
displaced column can be cut below the same physical frequency. -/
theorem newton_ray_leg_cut (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ) →
      ∀ v : completedHilbert.E,
        (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
        ‖v‖ ≤ 1 →
        let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
        ∃ y, ‖u-y‖ ≤ (L^8)⁻¹ ∧ ∀ n, ∀ᵐ k ∂volume,
          completedSectors.wave n y k ≠ 0 → ∀ i, frequency c (k i) < L^(-(3/4):ℝ) := by
  simpa only [one_mul] using newton_ray_leg_cut_scaled c 1

end QG.Scalar.Laboratory
