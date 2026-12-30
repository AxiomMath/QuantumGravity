import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMassPointwise
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass

/-! Configuration and lifted-gradient profiles on the same reached state.
The entrance configuration is estimated in Fourier L¹ and the increment in L². -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing
open private tendsto_weakScale_power from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierBootstrapMass
open private evalMode_change_carrier from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private hasDerivAt_evalMode_lifted_axis from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierMassGradientHigh
private theorem evalMode_norm_le_of_price {s : ℕ} {Q t : ℝ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) {T : ℝ≥0∞} (hT : T < ∞) (hPrice : modeSourceNorm s 1 f ≤ T)
    (x : Space3) : ‖evalMode Q f t x‖ ≤ (‖(auxFourierNormalization : ℂ)‖ₑ * T).toReal := by
  have h := (evalMode_enorm_le Q t x (fun l => (hf l).aestronglyMeasurable)).trans
    (mul_le_mul_right hPrice _)
  have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top hT).ne h
  simpa only [toReal_enorm] using hh

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 5500 in
theorem exists_eventually_carrierReached_frozen_duhamel_profiles
    {γ B B₀ G L : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1/2000)
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) (hL : 0 ≤ L)
    {s : ℕ} (hs : 2 ≤ s) :
    ∃ A : ℝ, 1 ≤ A ∧ B ≤ A ∧ G ≤ A ∧ L ≤ A ∧
    ∀ (δ : ℝ) (δF : ℝ≥0∞), 0 < δ → 0 < δF →
    ∀ᶠ S : ℝ in atTop, ∀ Q : ℝ,
    let ε := S^(-γ)
    let μ := weakScale S
    let cap := S^(1/100 : ℝ)
    ∀ᶠ n : ℕ in atTop,
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g : Axis → ReducedComponent → CylinderL2),
      let Z := configurationSources s n a u
      let N (v : CylinderL2) := carrierRescaledNorm ε 22 (fun l ξ => v (l,ξ))
      let y θ x j := (evalMode Q (sourceDensity s (a j)) θ x).re
      let z θ x := reachedConfigurationReadout s n Q θ x a u
      carrierReachedConfigurationHigh ε 22 n u ≤ cap*μ^2 →
      (∀ k, cylinderCut n (u k) = u k) →
      (∀ i j l, (fun ξ => g i j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a j)) l) →
      (∀ i j, u (.inr (i.succ,j)) = cylinderCut n (g i j) + cylinderCutDerivative Q n i (u (.inl j))) →
      (∀ i j, eLpNorm (cylinderWeightedMode 4 (fun l ξ => g i j (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal B₀) →
      (∀ i j, N (cylinderCut n (g i j)) ≤ ENNReal.ofReal (B*μ)) →
      (∀ k : ReducedRate, N (cylinderCut n (u (.inr k))) ≤ ENNReal.ofReal (2*(cap*μ))) →
      (∀ j, modeSourceNorm 44 1 (sourceDensity s (a j)) ≤ ENNReal.ofReal (L*μ^2)) →
      (∀ i k, modeSourceNorm 44 1 (liftedCoefficientInputs s Q i a k) ≤ ENNReal.ofReal (B*μ)) →
      (∀ k θ x, ‖(cylinderCutReadout n 0 θ x (u (.inr k))).re‖ ≤ G*μ) →
      (∀ θ x, ‖y θ x‖ < δ ∧ ‖y θ x‖ ≤ μ) ∧
      (∀ θ x, ‖z θ x‖ < δ ∧ ‖z θ x‖ ≤ μ) ∧
      (∀ i θ x, ‖fun j => (evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re‖ ≤ A*μ) ∧
      (∀ i θ x, ‖fun j => (evalMode Q (phaseModeDerivative Q i (sourceDensity s (Z j))) θ x).re‖ ≤ A*μ) ∧
      (∀ j, modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ ENNReal.ofReal μ) ∧
      (∀ i k, modeSourceNorm 0 1 (liftedCoefficientInputs s Q i Z k) ≤ δF) := by
  obtain ⟨K,hK,hL1⟩ := exists_cylinderRescaledL1_bound
  obtain ⟨J,hJ,hInputs⟩ := exists_reached_liftedCoefficientInputs_split_prices (m := 22) (by decide)
  obtain ⟨D,hD,hTail⟩ := exists_spatialEntranceTail_value_and_derivative_le
  let cN := ‖(auxFourierNormalization : ℂ)‖
  let A := 1+B+G+L+cN*B
  have hA : 1 ≤ A := by dsimp only [A,cN]; nlinarith [norm_nonneg (auxFourierNormalization : ℂ)]
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hAB : B ≤ A := by dsimp only [A,cN]; nlinarith [norm_nonneg (auxFourierNormalization : ℂ)]
  have hAG : G ≤ A := by dsimp only [A,cN]; nlinarith [norm_nonneg (auxFourierNormalization : ℂ)]
  have hAL : L ≤ A := by dsimp only [A,cN]; nlinarith [norm_nonneg (auxFourierNormalization : ℂ)]
  have hAN : cN*B ≤ A := by dsimp only [A]; linarith
  have hAgrad : G+1 ≤ A := by
    dsimp only [A,cN]
    nlinarith [norm_nonneg (auxFourierNormalization : ℂ)]
  refine ⟨A,hA,hAB,hAG,hAL,?_⟩
  intro δ δF hδ hδF
  let d := min δF 1
  have hd : 0 < d := lt_min hδF zero_lt_one
  have hd' : d < ∞ := (min_le_right _ _).trans_lt (by norm_num)
  have hdR : 0 < d.toReal := ENNReal.toReal_pos hd.ne' hd'.ne
  let w (S : ℝ) := S^(3/2*γ+1/100 : ℝ)*weakScale S
  have hw : Tendsto w atTop (𝓝 0) := tendsto_weakScale_power (by linarith)
  let p (S : ℝ) := L*weakScale S+K.toReal*w S
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa only [p,mul_zero,add_zero,Function.comp_def] using
      (weakScale_tendsto_zero.const_mul L).add (hw.const_mul K.toReal)
  have hpN := hp.const_mul cN
  simp only [mul_zero] at hpN
  have hδScale : Tendsto (fun S : ℝ => cN*p S*weakScale S) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using hpN.mul weakScale_tendsto_zero
  have hjScale : Tendsto (fun S : ℝ => B*weakScale S + J.toReal*(3+B)*w S) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,add_zero] using
      (weakScale_tendsto_zero.const_mul B).add (hw.const_mul (J.toReal*(3+B)))
  filter_upwards [eventually_gt_atTop (1 : ℝ), weakScale_tendsto_zero.eventually_lt_const zero_lt_one,
    hp.eventually_lt_const zero_lt_one,hpN.eventually_lt_const zero_lt_one,
    hδScale.eventually_lt_const hδ,hjScale.eventually_lt_const hdR] with S hS hμ₁ hpS hpNS hδS hjS
  intro Q ε μ cap
  have hS₀ := zero_lt_one.trans hS
  have hε : 0 < ε := Real.rpow_pos_of_pos hS₀ _
  have hμ : 0 < μ := by
    dsimp [μ,weakScale]
    exact mul_pos (Real.rpow_pos_of_pos hS₀ _) (Real.rpow_pos_of_pos (Real.log_pos hS) _)
  have hcap : 1 ≤ cap := Real.one_le_rpow hS.le (by norm_num)
  have hcap₀ : 0 ≤ cap := zero_le_one.trans hcap
  have hμsq : μ^2 ≤ μ := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hμ₁.le hμ.le
  have hScale : ε^(-3/2 : ℝ)*cap*μ = w S := by
    dsimp only [ε,cap,w,μ]
    rw [← Real.rpow_mul hS₀.le,← Real.rpow_add hS₀]
    congr 2
    ring
  have hBase : Tendsto (fun n : ℕ => 1+(n : ℝ)^2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have hTailSmall : Tendsto (fun n : ℕ => D*(1+(n : ℝ)^2)⁻¹*B₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero,zero_mul] using ((tendsto_inv_atTop_zero.comp hBase).const_mul D).mul_const B₀
  filter_upwards [hTailSmall.eventually_lt_const hμ] with n hn
  intro a u g Z N y z hH hProj hg hComp hEntry hEntryHi hRate hFixed hLift hSup
  have hA44 (j : ReducedComponent) := hFixed j
  have hA₀₁ j := (modeSourceNorm_order_mono (by decide : 0 ≤ 44) 1 _).trans (hA44 j)
  have hNorm j : modeSourceNorm 0 1 (sourceDensity s (Z j)) ≤ ENNReal.ofReal (p S*μ) := by
    let f := sourceDensity s (Z j)
    let a₀ := sourceDensity s (a j)
    have hMeas l : Measurable ((f-a₀) l) :=
      (sourceDensity_measurable s (Z j) l).sub (sourceDensity_measurable s (a j) l)
    have hh := (hL1 hε hMeas).trans (mul_le_mul' le_rfl
      ((carrierRescaledNorm_order_mono_density ε (by decide : 2 ≤ 22) hMeas).trans
        ((carrierRescaledNorm_reached_source_sub_entrance ε 22 s n a u j).trans
          (ENNReal.ofReal_le_ofReal hH))))
    change modeSourceNorm 0 1 f ≤ _
    conv_lhs => rw [show f = a₀ + (f-a₀) by abel]
    refine (modeSourceNorm_add_le 0 le_rfl _ _).trans ((add_le_add (hA₀₁ j) hh).trans_eq ?_)
    rw [← ENNReal.ofReal_toReal hK.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [p]
    rw [← hScale]
    ring
  have hValue (X : ReducedComponent → HarmonicLp 1) {b : ℝ} (hb : 0 ≤ b)
      (hX : ∀ j, modeSourceNorm 0 1 (sourceDensity s (X j)) ≤ ENNReal.ofReal b) (θ : ℝ) (x : Space3) :
      ‖fun j => (evalMode Q (sourceDensity s (X j)) θ x).re‖ ≤ cN*b := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hb)).mpr
    intro j
    refine (Complex.abs_re_le_norm _).trans ((evalMode_norm_le_of_price (sourceDensity_measurable s (X j))
      ENNReal.ofReal_lt_top (hX j) x).trans_eq ?_)
    rw [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal hb]
  have hpμ : 0 ≤ p S*μ := by dsimp only [p,w]; positivity
  have hAprice : cN*(L*μ^2) ≤ cN*p S*μ := by
    have h₁ : 0 ≤ K.toReal*w S := by dsimp only [w]; positivity
    dsimp only [p]
    nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg (auxFourierNormalization : ℂ)) h₁) hμ.le]
  have hZprice : cN*p S*μ ≤ μ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpNS.le hμ.le
  have hAgrad' i θ x : ‖fun j => (evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x).re‖ ≤ A*μ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hA₀ hμ.le)).mpr
    intro j
    have hh : modeSourceNorm 44 1 (phaseModeDerivative Q i (sourceDensity s (a j))) ≤ ENNReal.ofReal (B*μ) :=
      hLift i (true,j)
    refine (Complex.abs_re_le_norm _).trans ((evalMode_norm_le_of_price
      (phaseModeDerivative_measurable Q i (sourceDensity_measurable s (a j)))
      ENNReal.ofReal_lt_top hh x).trans ?_)
    rw [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal (mul_nonneg hB hμ.le)]
    exact (show cN*(B*μ) ≤ A*μ from by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAN hμ.le)
  have hZgrad' i θ (x : Space3) :
      ‖fun j => (evalMode Q (phaseModeDerivative Q i (sourceDensity s (Z j))) θ x).re‖ ≤ A*μ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hA₀ hμ.le)).mpr
    intro j
    have hMoment (X : ReducedComponent → HarmonicLp 1) :
        modeSourceNorm 1 1 (sourceDensity s (X j)) < ∞ :=
      (modeSourceNorm_order_mono (by omega : 1 ≤ s) 1 _).trans_lt
        ((modeSourceNorm_sourceDensity s (X j)).trans_lt enorm_lt_top)
    have hActual := hasLineDerivAt_reachedConfigurationReadout s n Q θ x a u i j
      (g i j) (hMoment a) (hComp i j)
    have hFourier := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_evalMode_lifted_axis Q θ x i (sourceDensity_measurable s (Z j)) (hMoment Z))
    have hDerivative := hFourier.unique hActual
    simp only [Complex.reCLM_apply] at hDerivative
    rw [hDerivative]
    let φ := θ + Q*x 2
    have hcut (v : CylinderL2) : cylinderCutReadout n Q θ x v = cylinderCutReadout n 0 φ x v := by
      rw [cylinderCutReadout_apply, cylinderCutReadout_apply, ← evalMode_change_carrier Q 0]
      congr 2
      dsimp only [φ]
      ring
    have hShift : evalMode Q (phaseModeDerivative Q i (sourceDensity s (a j))) θ x =
        evalMode 0 (phaseModeDerivative Q i (sourceDensity s (a j))) φ x := by
      rw [← evalMode_change_carrier Q 0]
      congr 2
      dsimp only [φ]
      ring
    have ht := ((hTail s n hs Q i (a j) (g i j) (hg i j) hB₀ (hEntry i j)).2 (x,φ)).1
    rw [hcut, hShift, hcut]
    exact ((norm_add_le _ _).trans (add_le_add (hSup (i.succ,j) φ x)
      ((by simpa only [Real.norm_eq_abs, realEnvelopeMode] using ht : _ ≤ D*(1+(n:ℝ)^2)⁻¹*B₀).trans hn.le))).trans
      (by rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right hAgrad hμ.le)
  have hpPrice : p S*μ ≤ μ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpS.le hμ.le
  refine ⟨fun θ x => ?_,fun θ x => ?_,hAgrad',hZgrad',
    fun j => (hNorm j).trans (ENNReal.ofReal_le_ofReal hpPrice),?_⟩
  · have hh := (hValue a (mul_nonneg hL (sq_nonneg μ)) hA₀₁ θ x).trans hAprice
    exact ⟨hh.trans_lt hδS,hh.trans hZprice⟩
  · have hh := hValue Z hpμ hNorm θ x
    rw [← mul_assoc] at hh
    exact ⟨hh.trans_lt hδS,hh.trans hZprice⟩
  · intro i k
    have hh := (hInputs hε s n Q i a u (g i) (show 0 ≤ 2*(cap*μ) by positivity) (mul_nonneg hB hμ.le)
      (hg i) (hComp i) (fun j => by simpa only [hProj] using hRate (i.succ,j))
      (hEntryHi i) (hLift i)).2 k
    have hh' : carrierReachedConfigurationHigh ε 22 n u + 2*(cap*μ)+B*μ ≤ (3+B)*(cap*μ) := by
      nlinarith only [hH,mul_le_mul_of_nonneg_left hμsq hcap₀,
        mul_le_mul_of_nonneg_right hcap (mul_nonneg hB hμ.le)]
    refine hh.trans ((add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hh'))).trans ?_)
    rw [← ENNReal.ofReal_toReal hJ.ne,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((ENNReal.ofReal_toReal hd'.ne).le.trans (min_le_left _ _))
    convert hjS.le using 1
    rw [← hScale]
    ring

end QG.Scalar.Geometry.AuxiliaryPrice
