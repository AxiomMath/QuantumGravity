import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedOrderTen
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Spatial mean derivatives and their localized Fourier norms. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_of_mean_support localized_carrierMeanReadout from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMean
open private reopened_localCarrierMode_price_uniform from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedNegative
open private carrierBump_mode_norm_eq cutoff_norm_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderLocalizedInitial

private abbrev axisDerivative (i : Axis) (d : ℕ) (f : ModeDensity) : ModeDensity :=
  (phaseModeDerivative 0 i)^[d] f

private theorem axisDerivative_measurable (i : Axis) (d : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) : ∀ l, Measurable (axisDerivative i d f l) := by
  induction d with
  | zero => exact hf
  | succ d ih =>
    rw [show axisDerivative i (d+1) f =
      phaseModeDerivative 0 i (axisDerivative i d f) from Function.iterate_succ_apply' ..]
    exact phaseModeDerivative_measurable 0 i ih

private theorem axisDerivative_L1_le (i : Axis) (d n : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm n 1 (axisDerivative i d f) ≤ modeSourceNorm (n+d) 1 f := by
  induction d generalizing n with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show axisDerivative i (d+1) f =
      phaseModeDerivative 0 i (axisDerivative i d f) from Function.iterate_succ_apply' ..]
    have h := modeSourceNorm_phaseModeDerivative_le 0 i n (axisDerivative_measurable i d hf)
    simp at h
    exact h.trans ((ih (n+1)).trans_eq (by congr 1; omega))

private theorem axisDerivative_apply (i : Axis) (d : ℕ) (f : ModeDensity) (l : ℤ) (k : Space3) :
    axisDerivative i d f l k = auxModeMultiplier 0 i l k ^ d * f l k := by
  induction d with
  | zero => simp [axisDerivative]
  | succ d ih =>
    rw [show axisDerivative i (d+1) f =
      phaseModeDerivative 0 i (axisDerivative i d f) from Function.iterate_succ_apply' ..]
    rw [phaseModeDerivative, ih, pow_succ', mul_assoc]

private theorem axisDerivative_L2_le (i : Axis) (d : ℕ) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    modeSourceNorm 0 2 (axisDerivative i d f) ≤ modeSourceNorm d 2 f := by
  apply ENNReal.tsum_le_tsum
  intro l
  apply eLpNorm_mono (weightedMode_measurable
    ((axisDerivative_measurable i d hf l).aestronglyMeasurable))
  intro k
  rw [norm_weightedMode, norm_weightedMode, axisDerivative_apply, norm_mul, norm_pow]
  have h := (norm_auxModeMultiplier_le 0 i l k).trans (phaseFrequency_norm_le 0 (l,k))
  simp at h
  simp only [auxModeWeight, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [auxModeWeight, pow_one] using h) d)
    (norm_nonneg _)

private theorem hasDerivAt_mean_line {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (h₁ : modeSourceNorm 1 1 f < ∞) (i : Axis) (x : Space3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => carrierMeanReadout f (x + r • axis i))
      (carrierMeanReadout (phaseModeDerivative 0 i f) (x + s • axis i)) s := by
  have he : carrierMeanReadout f = evalMode 0 (carrierMeanMode f) 0 :=
    funext fun x => (evalMode_carrierMeanMode 0 0 f x).symm
  have hD : Differentiable ℝ (carrierMeanReadout f) := by
    rw [he]
    exact (contDiff_evalMode_of_modeNorm 0 0 1 (carrierMeanMode_measurable hf)
      ((modeSourceNorm_mean_le 1 1 hf).trans_lt h₁)).differentiable (by norm_num)
  have hLine : HasDerivAt (fun r : ℝ => x + r • axis i) (axis i) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (axis i)).const_add x
  have h := (hD (x + s • axis i)).hasFDerivAt.comp_hasDerivAt s hLine
  rwa [fderiv_carrierMeanReadout_apply_axis f _ i hf h₁] at h

private theorem iteratedDeriv_mean_line {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (i : Axis) (d : ℕ) (h₁ : modeSourceNorm d 1 f < ∞) (x : Space3) :
    iteratedDeriv d (fun r : ℝ => carrierMeanReadout f (x + r • axis i)) =
      fun s => carrierMeanReadout (axisDerivative i d f) (x + s • axis i) := by
  induction d with
  | zero => simp [iteratedDeriv_zero, axisDerivative]
  | succ d ih =>
    rw [iteratedDeriv_succ, ih ((modeSourceNorm_order_mono (Nat.le_succ d) 1 f).trans_lt h₁)]
    funext s
    have h₁' : modeSourceNorm 1 1 (axisDerivative i d f) < ∞ :=
      (axisDerivative_L1_le i d 1 hf).trans_lt (by simpa only [Nat.add_comm 1 d] using h₁)
    exact (hasDerivAt_mean_line (axisDerivative_measurable i d hf) h₁' i x s).deriv.trans
      (congrArg (fun F => carrierMeanReadout F (x + s • axis i)) (Function.iterate_succ_apply' ..)).symm

private theorem contDiff_mean_line {f : ModeDensity} (hf : ∀ l, Measurable (f l))
    (d : ℕ) (h₁ : modeSourceNorm d 1 f < ∞) (x : Space3) (i : Axis) :
    ContDiff ℝ d (fun r : ℝ => carrierMeanReadout f (x + r • axis i)) := by
  simp_rw [← evalMode_carrierMeanMode 0 0 f]
  exact (contDiff_evalMode_of_modeNorm 0 0 d (carrierMeanMode_measurable hf)
    ((modeSourceNorm_mean_le d 1 hf).trans_lt h₁)).comp (by fun_prop)

private theorem localized_mean_axis_derivatives_le {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ J : ℝ≥0∞, J < ∞ ∧
      ∀ (o : Space3) (β : ContDiffBump o), β.rIn = rIn → β.rOut = rOut →
      ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
        modeSourceNorm 10 1 f < ∞ → modeSourceNorm 10 2 f < ∞ →
        ∀ {L : ℝ}, 0 ≤ L →
        (∀ (x : Space3) (i : Axis) (d : ℕ), d ≤ 10 →
          ‖iteratedDeriv d (fun s : ℝ => carrierMeanReadout f (x + s • axis i)) 0‖ ≤ L) →
        ∀ (i : Axis) (d : ℕ), d ≤ 10 →
          eLpNorm (axisDerivative i d (localCarrierMode (carrierBumpFourier β) f) 0)
            2 volume ≤ J * ENNReal.ofReal L := by
  obtain ⟨K,hK,hLocal⟩ := reopened_localCarrierMode_price_uniform hIn hOut 10
  let β₀ : ContDiffBump (0 : Space3) := ⟨rIn,rOut,hIn,hOut⟩
  let A := ‖(auxFourierNormalization : ℂ)‖ₑ *
    modeSourceNorm 10 1 (spatialCutMode (carrierBumpFourier β₀))
  have hA : A < ∞ := ENNReal.mul_lt_top enorm_lt_top (cutoff_norm_lt_top β₀ 10 1)
  let J₀ := (volume (closedBall (0 : Space3) rOut)) ^ (1/2 : ℝ)
  have hJ₀ : J₀ < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  let J := ENNReal.ofReal (1024 * A.toReal) * J₀
  refine ⟨J, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ₀, ?_⟩
  intro o β hβIn hβOut f hf h₁ h₂ L hL hDeriv i d hd
  let χ := carrierBumpFourier β
  let U := localCarrierMode χ f
  let V := spatialCutMode χ
  have hχ := χ.continuous.measurable
  have hU := localCarrierMode_measurable hχ hf
  have hV := spatialCutMode_measurable hχ
  have hU₁ : modeSourceNorm 10 1 U < ∞ :=
    (hLocal o β hβIn hβOut (Or.inl rfl) hf).trans_lt (ENNReal.mul_lt_top hK h₁)
  have hU₂ : modeSourceNorm 10 2 U < ∞ :=
    (hLocal o β hβIn hβOut (Or.inr rfl) hf).trans_lt (ENNReal.mul_lt_top hK h₂)
  have hV₁ : modeSourceNorm 10 1 V < ∞ := cutoff_norm_lt_top β 10 1
  have hVRead (x : Space3) : carrierMeanReadout V x = (β x : ℂ) := by
    rw [← evalMode_carrierMeanMode 0 0 V]
    have e : carrierMeanMode V = V := by
      funext l k
      by_cases hl : l = 0 <;> simp [V, carrierMeanMode, spatialCutMode, hl]
    rw [e, evalMode_carrierBump]
  have hURead (x : Space3) : carrierMeanReadout U x = (β x : ℂ) * carrierMeanReadout f x :=
    localized_carrierMeanReadout β hf
      ((modeSourceNorm_order_mono (Nat.zero_le 10) 1 f).trans_lt h₁) x
  have hUJet (x : Space3) :
      iteratedDeriv d (fun s : ℝ => carrierMeanReadout U (x + s • axis i)) 0 =
        carrierMeanReadout (axisDerivative i d U) x := by
    rw [iteratedDeriv_mean_line hU i d ((modeSourceNorm_order_mono hd 1 U).trans_lt hU₁)]
    simp only [zero_smul, add_zero]
    rfl
  have hBump (x : Space3) (b : ℕ) (hb : b ≤ 10) :
      ‖iteratedDeriv b (fun s : ℝ => carrierMeanReadout V (x + s • axis i)) 0‖ ≤ A.toReal := by
    rw [iteratedDeriv_mean_line hV i b ((modeSourceNorm_order_mono hb 1 V).trans_lt hV₁)]
    simp only [zero_smul, add_zero, ← toReal_enorm]
    apply ENNReal.toReal_mono hA.ne
    refine (carrierMeanReadout_enorm_le x
      ((axisDerivative_measurable i b hV 0).aestronglyMeasurable)).trans ?_
    apply mul_le_mul_right
    exact (axisDerivative_L1_le i b 0 hV).trans
      ((modeSourceNorm_order_mono (by simpa using hb) 1 V).trans_eq
        (carrierBump_mode_norm_eq β β₀ hβIn hβOut 10 1))
  have hWeightedBound (x : Space3) : ‖carrierMeanReadout (axisDerivative i d U) x‖ ≤
      1024 * A.toReal * L := by
    rw [← hUJet]
    have hProd : (fun s : ℝ => carrierMeanReadout U (x + s • axis i)) =
        (fun s : ℝ => carrierMeanReadout V (x + s • axis i)) *
        (fun s : ℝ => carrierMeanReadout f (x + s • axis i)) := by
      funext s
      rw [Pi.mul_apply, hVRead, hURead]
    rw [hProd, iteratedDeriv_mul
      (contDiff_mean_line hV d ((modeSourceNorm_order_mono hd 1 V).trans_lt hV₁) x i).contDiffAt
      (contDiff_mean_line hf d ((modeSourceNorm_order_mono hd 1 f).trans_lt h₁) x i).contDiffAt]
    calc
      _ ≤ ∑ b ∈ Finset.range (d + 1), (d.choose b : ℝ) * A.toReal * L := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have hb' : b ≤ 10 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).trans hd
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hBump x b hb') (by positivity))
          (hDeriv x i (d-b) ((Nat.sub_le ..).trans hd)) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ d * A.toReal * L := by
        simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := by
        gcongr
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd).trans_eq (by norm_num)
  have hSupport (x : Space3) (hx : x ∉ closedBall o β.rOut) :
      carrierMeanReadout (axisDerivative i d U) x = 0 := by
    have hPath : Continuous (fun s : ℝ => x + s • axis i) := by fun_prop
    have hNear : ∀ᶠ s : ℝ in 𝓝 0, x + s • axis i ∈ (closedBall o β.rOut)ᶜ :=
      hPath.continuousAt.eventually_mem (isClosed_closedBall.isOpen_compl.mem_nhds (by simpa using hx))
    have hZero : (fun s : ℝ => carrierMeanReadout U (x + s • axis i)) =ᶠ[𝓝 0]
        (fun _ : ℝ => (0 : ℂ)) := hNear.mono fun s hs => by
      change carrierMeanReadout U (x + s • axis i) = 0
      have hs' : β.rOut < dist (x + s • axis i) o :=
        lt_of_not_ge (by simpa only [mem_compl_iff, mem_closedBall] using hs)
      rw [hURead, β.zero_of_le_dist hs'.le, Complex.ofReal_zero, zero_mul]
    rw [← hUJet, hZero.iteratedDeriv_eq, iteratedDeriv_fun_const_zero]
  have hPrice := eLpNorm_of_mean_support (axisDerivative_measurable i d hU)
    ((axisDerivative_L1_le i d 0 hU).trans_lt
      ((modeSourceNorm_order_mono (by simpa using hd) 1 U).trans_lt hU₁))
    ((axisDerivative_L2_le i d hU).trans_lt ((modeSourceNorm_order_mono hd 2 U).trans_lt hU₂))
    (show 0 ≤ 1024 * A.toReal * L by positivity) hWeightedBound hSupport
  simpa only [hβOut, ENNReal.ofReal_mul (show 0 ≤ 1024 * A.toReal by positivity),
    J, J₀, mul_right_comm (ENNReal.ofReal (1024 * A.toReal)) (ENNReal.ofReal L)] using hPrice

private theorem bracket_nine_le_pure_tenth (k : Space3) :
    ScalarModel.bracket k ^ 9 ≤ 256 * (1 + ∑ i : Axis, ‖k i‖ ^ 10) := by
  let a (i : Option Axis) : ℝ := i.elim 1 (fun j => ‖k j‖ ^ 2)
  have hSum : ∑ i, a i = 1 + ‖k‖ ^ 2 := by
    rw [Fintype.sum_option, PiLp.norm_sq_eq_of_L2]
    rfl
  have hPow : ∑ i, a i ^ (4+1) = 1 + ∑ i : Axis, ‖k i‖ ^ 10 := by
    rw [Fintype.sum_option]
    simp only [a, Option.elim_none, Option.elim_some, one_pow, ← pow_mul]
  have ha (i : Option Axis) : 0 ≤ a i := by
    cases i with
    | none => exact zero_le_one
    | some i => exact sq_nonneg ‖k i‖
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := a)
    (fun i _ => ha i) 4
  rw [hSum, hPow, Finset.card_univ, Fintype.card_option] at h
  have hCard : Fintype.card Axis = 3 := by decide
  rw [hCard] at h
  calc
    _ ≤ ScalarModel.bracket k ^ 10 := pow_le_pow_right₀ (QG.Geometry.one_le_bracket _) (by decide)
    _ = (1 + ‖k‖ ^ 2) ^ (4+1) := by
      rw [show (10 : ℕ) = 2 * (4+1) from rfl, pow_mul,
        show ScalarModel.bracket k ^ 2 = 1 + ‖k‖ ^ 2 from QG.Geometry.bracket_sq k]
    _ ≤ _ := by norm_num at h ⊢; exact h

private theorem eLpNorm_weighted_zero_le_of_axis_derivatives {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) {J : ℝ≥0∞}
    (h₀ : eLpNorm (f 0) 2 volume ≤ J)
    (h₁₀ : ∀ i : Axis, eLpNorm (axisDerivative i 10 f 0) 2 volume ≤ J) :
    eLpNorm (weightedMode 9 f 0) 2 volume ≤ 1024 * J := by
  let v (i : Option Axis) : Space3 → ℂ := i.elim (f 0) (fun j => axisDerivative j 10 f 0)
  let a (i : Option Axis) : Space3 → ℝ := fun k => ‖v i k‖
  let b : Space3 → ℝ := (256 : ℝ) • ∑ i, a i
  have hv (i : Option Axis) : Measurable (v i) := by
    cases i with
    | none => exact hf 0
    | some i => exact axisDerivative_measurable i 10 hf 0
  have hB : eLpNorm b 2 volume ≤ 1024 * J := by
    rw [show b = (256 : ℝ) • (∑ i, a i) from rfl, eLpNorm_const_smul]
    have h256 : ‖(256 : ℝ)‖ₑ = 256 := by rw [← ofReal_norm]; norm_num
    rw [h256]
    have hSum : eLpNorm (∑ i, a i) 2 volume ≤ 4 * J := by
      refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
      calc
        _ ≤ ∑ _ : Option Axis, J := by
          apply Finset.sum_le_sum
          intro i _
          rw [show a i = fun k => ‖v i k‖ from rfl,
            eLpNorm_norm _ (hv i).aestronglyMeasurable]
          cases i with
          | none => exact h₀
          | some i => exact h₁₀ i
        _ = _ := by simp [Fintype.card_option, show Fintype.card Axis = 3 by decide]
    exact (mul_le_mul_right hSum _).trans_eq (by rw [← mul_assoc]; norm_num)
  refine (eLpNorm_mono (g := b) (weightedMode_measurable (hf 0).aestronglyMeasurable)
    fun k => ?_).trans hB
  have hAxis (i : Axis) : a (some i) k = ‖k i‖ ^ 10 * ‖f 0 k‖ := by
    change ‖axisDerivative i 10 f 0 k‖ = _
    rw [axisDerivative_apply, norm_mul, norm_pow]
    simp [auxModeMultiplier, Complex.norm_real]
  have hb : b k = 256 * (1 + ∑ i : Axis, ‖k i‖ ^ 10) * ‖f 0 k‖ := by
    change (256 : ℝ) * (∑ i, a i) k = _
    rw [Finset.sum_apply, Fintype.sum_option]
    simp_rw [hAxis]
    rw [← Finset.sum_mul, show a none k = ‖f 0 k‖ from rfl]
    ring
  rw [hb, Real.norm_of_nonneg (by positivity), norm_weightedMode]
  simpa [auxModeWeight] using mul_le_mul_of_nonneg_right (bracket_nine_le_pure_tenth k) (norm_nonneg _)

/-- Pointwise pure spatial derivatives of the physical time mean through order
ten give the order-nine Fourier L² price on every fixed-radius localization. -/
theorem exists_reopenedLocalized_weighted_mean_le_from_physical_derivatives {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ (o : Space3) (β : ContDiffBump o), β.rIn = rIn → β.rOut = rOut →
      ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
        modeSourceNorm 10 1 f < ∞ → modeSourceNorm 10 2 f < ∞ →
        ∀ {L : ℝ}, 0 ≤ L →
        (∀ (x : Space3) (i : Axis) (d : ℕ), d ≤ 10 →
          ‖iteratedDeriv d (fun s : ℝ => carrierMeanReadout f (x + s • axis i)) 0‖ ≤ L) →
        eLpNorm (weightedMode 9 (localCarrierMode (carrierBumpFourier β) f) 0)
          2 volume ≤ K * ENNReal.ofReal L := by
  obtain ⟨J,hJ,hDeriv⟩ := localized_mean_axis_derivatives_le hIn hOut
  refine ⟨1024 * J, ENNReal.mul_lt_top (by norm_num) hJ, ?_⟩
  intro o β hβIn hβOut f hf h₁ h₂ L hL hBound
  have hD := hDeriv o β hβIn hβOut hf h₁ h₂ hL hBound
  rw [mul_assoc]
  exact eLpNorm_weighted_zero_le_of_axis_derivatives
    (localCarrierMode_measurable (carrierBumpFourier β).continuous.measurable hf)
    (hD 0 0 (Nat.zero_le 10)) (fun i => hD i 10 le_rfl)

/-- The localized order-ten divided Cauchy rate and its homogeneous signed
response are controlled by the physical phase-mean derivatives and the
ordinary order-20 entrance price. The same representative works for every
rescaling, cutoff and elapsed time. -/
theorem exists_reopenedLocalized_orderTen_rate_le_from_physical_mean {rIn rOut : ℝ}
    (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ K₀ K₁ : ℝ≥0∞, K₀ < ∞ ∧ K₁ < ∞ ∧
      ∀ (o : Space3) (β : ContDiffBump o), β.rIn = rIn → β.rOut = rOut →
      ∀ {c : Constants} {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux}
        {B W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z a B W),
        W < ∞ → ∀ j : ReducedComponent, 0 < Q → ∀ {L : ℝ}, 0 ≤ L →
        (∀ (x : Space3) (i : Axis) (d : ℕ), d ≤ 10 →
          ‖iteratedDeriv d (fun s : ℝ => (carrierPhaseMean (2 * Real.pi)
            (fun θ => d4 (carrierField (E.extension θ) j) 0 (τ, x + s • axis i)) : ℂ)) 0‖ ≤ L) →
      let G := localCarrierMode (carrierBumpFourier β) (E.rate (0,j))
      ∃ g : CylinderL2,
        (⇑g =ᵐ[phaseFrequencyMeasure] fun p => G p.1 p.2) ∧
        (∀ θ x, evalMode Q (fun l ξ => g (l,ξ)) θ x =
          (β x : ℂ) * (d4 (carrierField (E.extension θ) j) 0 (τ,x) : ℂ)) ∧
        ∀ ε : ℝ, |ε| ≤ 1 → ∀ n : ℕ,
          let A := K₀ * ENNReal.ofReal L + ENNReal.ofReal (2 / Q) * (K₁ * W)
          carrierDividedRescaledNorm ε Q 5 (cylinderCut n g) ≤ A ∧
            ∀ s : ℝ, ‖cylinderCutRescaledWeight ε 5 n
              (cylinderCutWaveSine Q n s (cylinderCut n g))‖ₑ ≤ ENNReal.ofReal (1 + |s|) * A := by
  obtain ⟨K₀,hK₀,hMean⟩ := exists_reopenedLocalized_weighted_mean_le_from_physical_derivatives hIn hOut
  obtain ⟨K₁,hK₁,hRate⟩ := exists_reopenedLocalized_orderTen_divided_cut_rate_le hIn hOut
  refine ⟨K₀,K₁,hK₀,hK₁,?_⟩
  intro o β hβIn hβOut c Q t τ v Z a B W E hW j hQ L hL hDeriv G
  have hF := E.rate_measurable (0,j)
  have hFNorm (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) : modeSourceNorm 10 p (E.rate (0,j)) < ∞ :=
    (modeSourceNorm_order_mono (by decide : 10 ≤ 20) p _).trans_lt
      ((E.rate_bound (0,j) p hp).trans_lt hW)
  have hMeanPrice : eLpNorm (weightedMode 9 G 0) 2 volume ≤ K₀ * ENNReal.ofReal L :=
    hMean o β hβIn hβOut hF (hFNorm 1 (Or.inl rfl)) (hFNorm 2 (Or.inr rfl)) hL
      (fun x i d hd => by simpa only [E.timeMean_readout hW j] using hDeriv x i d hd)
  exact hRate o β hβIn hβOut E hW j hQ hMeanPrice

end QG.Scalar.Geometry.AuxiliaryPrice
