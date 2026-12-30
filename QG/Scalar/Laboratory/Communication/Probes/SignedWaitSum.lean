import QG.Scalar.Laboratory.Communication.Probes.ProjectedWait

/-! Joint square budgets for the signed projected wait on the actual columns. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem interval_average_sq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, f s)^2 ≤ ∫ s in (0 : ℝ)..1, f s^2 := by
  let m := ∫ s in (0 : ℝ)..1, f s
  have hInt : IntervalIntegrable f volume (0 : ℝ) 1 := hf.intervalIntegrable_of_Icc zero_le_one
  have h := intervalIntegral.integral_mono_on zero_le_one
    ((hInt.const_mul (2 * m)).sub intervalIntegrable_const)
    ((hf.pow 2).intervalIntegrable_of_Icc zero_le_one)
    (fun s _ => show 2 * m * f s - m^2 ≤ f s^2 by nlinarith only [sq_nonneg (f s - m)])
  rw [intervalIntegral.integral_sub (hInt.const_mul (2 * m)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul] at h
  change 2 * m * m - m^2 ≤ _ at h
  change m^2 ≤ _
  convert h using 1
  ring

private theorem interval_integral_square_sum (f : ℕ → ℝ → ℝ) {M : ℝ≥0∞}
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 1))
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, (∑' i, ENNReal.ofReal (f i s ^ 2)) ≤ M) :
    (∑' i, ENNReal.ofReal ((∫ s in (0 : ℝ)..1, f i s)^2)) ≤ M := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let g (i : ℕ) (s : ℝ) := ENNReal.ofReal (f i s ^ 2)
  have hG (i : ℕ) : AEMeasurable (g i) μ :=
    (((hf i).pow 2).mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc |>.ennreal_ofReal
  calc
    _ ≤ ∑' i, ∫⁻ s, g i s ∂μ := by
      apply ENNReal.tsum_le_tsum
      intro i
      refine (ENNReal.ofReal_le_ofReal (interval_average_sq (hf i))).trans_eq ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact ofReal_integral_eq_lintegral_ofReal
        (((hf i).pow 2).intervalIntegrable_of_Icc zero_le_one).1
        (ae_of_all _ fun s => sq_nonneg (f i s))
    _ = ∫⁻ s, (∑' i, g i s) ∂μ := (lintegral_tsum hG).symm
    _ ≤ ∫⁻ _ : ℝ, M ∂μ := lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun s hs => hM s (Ioc_subset_Icc_self hs)))
    _ = M := by rw [lintegral_const, show μ univ = 1 by simp [μ, Real.volume_Ioc], mul_one]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j : ℕ} {ε : ℝ}

/-- A uniform joint square estimate at each date controls the actual
endpoint after the signed physical wait. The time integral uses the
original unit-interval Lebesgue law and retains all incident columns. -/
theorem signedWait_error_sum (U : Canonical.Timing.StockBand A j ε)
    (t h : ℝ) (v : ℕ → x.H.E) {b r : ℝ → ℕ → x.H.E}
    (hb : ∀ i, ContinuousOn (fun s => b s i) (Icc 0 1))
    (hr : ∀ i, ContinuousOn (fun s => r s i) (Icc 0 1))
    (hd : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s => b s i) ((-Complex.I * (h / physicalS j : ℝ)) • U.kernel (b s i) + r s i) s)
    {E M R L : ℝ≥0∞}
    (hEntrance : (∑' i, ENNReal.ofReal
      (‖x.J.symm (v i) - cis (-baseMass j * (t + physicalS j)) • U.P (b 0 i)‖ ^ 2)) ≤ E)
    (hMass : (∑' i, ENNReal.ofReal (‖U.P (b 0 i)‖ ^ 2)) ≤ M)
    (hResidual : ∀ s ∈ Icc (0 : ℝ) 1, (∑' i, ENNReal.ofReal (‖r s i‖ ^ 2)) ≤ R)
    (hLeak : ∀ s ∈ Icc (0 : ℝ) 1, (∑' i, ENNReal.ofReal (‖U.P (b s i) - b s i‖ ^ 2)) ≤ L) :
    (∑' i, ENNReal.ofReal (‖x.J.symm (x.wait (c.length * h) (v i)) -
      cis (-baseMass j * (t + h + physicalS j)) • U.P (b 1 i)‖ ^ 2)) ≤
      4 * (E + ENNReal.ofReal ((|h| * Real.exp (-physicalS j))^2) * M + R +
        ENNReal.ofReal ((|h / physicalS j| * ‖U.kernel‖)^2) * L) := by
  let a := |h| * Real.exp (-physicalS j)
  let k := |h / physicalS j| * ‖U.kernel‖
  let f (i : ℕ) (s : ℝ) := ‖r s i‖
  let g (i : ℕ) (s : ℝ) := ‖U.P (b s i) - b s i‖
  let e₀ (i : ℕ) := ‖x.J.symm (v i) - cis (-baseMass j * (t + physicalS j)) • U.P (b 0 i)‖
  let m₀ (i : ℕ) := ‖U.P (b 0 i)‖
  let d (i : ℕ) := ‖x.J.symm (x.wait (c.length * h) (v i)) -
    cis (-baseMass j * (t + h + physicalS j)) • U.P (b 1 i)‖
  have hf (i : ℕ) : ContinuousOn (f i) (Icc 0 1) := (hr i).norm
  have hg (i : ℕ) : ContinuousOn (g i) (Icc 0 1) :=
    ((U.P.continuous.comp_continuousOn (hb i)).sub (hb i)).norm
  have hRSum := interval_integral_square_sum f hf hResidual
  have hLSum := interval_integral_square_sum g hg hLeak
  let p (i : ℕ) := ∫ s in (0 : ℝ)..1, f i s
  let q (i : ℕ) := ∫ s in (0 : ℝ)..1, g i s
  have hPoint (i : ℕ) : d i ≤ e₀ i + a * m₀ i + p i + k * q i := by
    have hc := projectedWait_error U t h (v i) (hb i) (hr i) (hd i)
    have hInt : (∫ s in (0 : ℝ)..1, f i s + k * g i s) = p i + k * q i := by
      rw [intervalIntegral.integral_add ((hf i).intervalIntegrable_of_Icc zero_le_one)
        (((hg i).intervalIntegrable_of_Icc zero_le_one).const_mul k), intervalIntegral.integral_const_mul]
    calc
      _ ≤ e₀ i + a * m₀ i + ∫ s in (0 : ℝ)..1, f i s + k * g i s := hc
      _ = _ := by simp only [hInt, add_assoc]
  have hSq (i : ℕ) : d i ^ 2 ≤
      4 * (e₀ i ^ 2 + (a * m₀ i)^2 + p i ^ 2 + (k * q i)^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hPoint i) 2).trans ?_
    nlinarith only [sq_nonneg (e₀ i - a * m₀ i), sq_nonneg (e₀ i - p i),
      sq_nonneg (e₀ i - k * q i), sq_nonneg (a * m₀ i - p i),
      sq_nonneg (a * m₀ i - k * q i), sq_nonneg (p i - k * q i)]
  calc
    _ ≤ ∑' i, ENNReal.ofReal (4 * (e₀ i ^ 2 + (a * m₀ i)^2 + p i ^ 2 + (k * q i)^2)) :=
      ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hSq i)
    _ = 4 * ((∑' i, ENNReal.ofReal (e₀ i ^ 2)) +
        ENNReal.ofReal (a^2) * (∑' i, ENNReal.ofReal (m₀ i ^ 2)) +
        (∑' i, ENNReal.ofReal (p i ^ 2)) +
        ENNReal.ofReal (k^2) * (∑' i, ENNReal.ofReal (q i ^ 2))) := by
      have hSplit (i : ℕ) : ENNReal.ofReal (e₀ i ^ 2 + (a * m₀ i)^2 + p i ^ 2 + (k * q i)^2) =
          ENNReal.ofReal (e₀ i ^ 2) + ENNReal.ofReal (a^2) * ENNReal.ofReal (m₀ i ^ 2) +
          ENNReal.ofReal (p i ^ 2) + ENNReal.ofReal (k^2) * ENNReal.ofReal (q i ^ 2) := by
        rw [ENNReal.ofReal_add (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _), ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), mul_pow a (m₀ i) 2, mul_pow k (q i) 2,
          ENNReal.ofReal_mul (sq_nonneg a), ENNReal.ofReal_mul (sq_nonneg k)]
      simp only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
        hSplit, ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := by gcongr

end QG.Scalar.Measurements.Laboratory
