import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalizationPrice
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeAnnularPrice

/-! Uniform first and second energy derivatives of the literal ball cutoff. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r)
open Metric
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_pow from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private nativeNormalizerFloor nativeEnergyPlateau nativeEnergyPlateau_smooth nativeEnergyPlateau_zero from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

private theorem transition_jet_bound :
    ∃ C ≥ (1 : ℝ), ∀ n ≤ 2, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ n Real.smoothTransition t‖ ≤ C := by
  have hS : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hBound (i : Fin 3) : ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ i.val Real.smoothTransition t‖ ≤ K := by
    have hi : (i.val : ℕ∞ω) ≤ 2 := by exact_mod_cast show i.val ≤ 2 by omega
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hS.continuous_iteratedFDeriv hi).continuousOn)
    exact ⟨max 0 K, le_max_left _ _, fun t ht => (hK t ht).trans (le_max_right _ _)⟩
  choose K hK₀ hK using hBound
  let C := 1 + ∑ i, K i
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hK₀ i)
  refine ⟨C, hC, fun n hn t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · let i : Fin 3 := ⟨n, by omega⟩
    exact (hK i t ht).trans ((Finset.single_le_sum (fun i _ => hK₀ i) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))
  · have hConst (c : ℝ) (hc : ‖c‖ ≤ 1)
        (he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => c) :
        ‖iteratedFDeriv ℝ n Real.smoothTransition t‖ ≤ C := by
      rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
      rcases n with _ | n
      · simpa only [norm_iteratedFDeriv_zero] using hc.trans hC
      · simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact zero_le_one.trans hC
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · exact hConst 0 (by norm_num) ((eventually_lt_nhds ht).mono fun _ hu =>
        Real.smoothTransition.zero_of_nonpos hu.le)
    · exact hConst 1 (by norm_num) ((eventually_gt_nhds ht).mono fun _ hu =>
        Real.smoothTransition.one_of_one_le hu.le)

/-- The auxiliary energy-ball cutoff has a single numerical price through
order two for every radius at least one and every upper-band energy space. -/
theorem physicalTrace_nativeEnergyPlateau_price :
    ∃ C ≥ (1 : ℝ), ∀ {b R : ℝ}, 1 ≤ R → ∀ n ≤ 2, ∀ z : SignedFreeNativeEnergy b,
      ‖iteratedFDeriv ℝ n (nativeEnergyPlateau R) z‖ ≤ C := by
  obtain ⟨C, hC, hTransition⟩ := transition_jet_bound
  refine ⟨32 * C, by linarith, ?_⟩
  intro b R hR n hn z
  let E := SignedFreeNativeEnergy b
  let f (v : E) := (2 : ℝ) - ‖v‖ ^ 2
  have hf : ContDiff ℝ 2 f := contDiff_const.sub (contDiff_id.norm_sq ℝ)
  have hfd : fderiv ℝ f = fun v => -((2 : ℝ) • innerSL ℝ v) := by
    funext v
    rw [fderiv_const_sub, fderiv_norm_sq_apply]
    simp only [two_smul]
  have hbound (v : E) : ‖iteratedFDeriv ℝ n (nativeEnergyPlateau 1) v‖ ≤ 32 * C := by
    by_cases hv : ‖v‖ ≤ 2
    · have hfBound (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
          ‖iteratedFDeriv ℝ i f v‖ ≤ (4 : ℝ) ^ i := by
        have hi₂ := hin.trans hn
        have hBase : ‖innerSL ℝ (E := E)‖ ≤ 1 := norm_innerSL_le ℝ
        interval_cases i
        · rw [norm_iteratedFDeriv_one, hfd, norm_neg, norm_smul]
          norm_num at ⊢
          change ‖(v : RealFrameAmbient)‖ ≤ 2 at hv
          linarith only [hv]
        · rw [← norm_iteratedFDeriv_fderiv, hfd, norm_iteratedFDeriv_one]
          have hD : fderiv ℝ (fun w : E => -((2 : ℝ) • innerSL ℝ w)) v =
              -((2 : ℝ) • (innerSL ℝ (E := E))) := by
            exact (-((2 : ℝ) • (innerSL ℝ (E := E)))).fderiv (x := v)
          rw [hD, norm_neg, norm_smul]
          norm_num at ⊢
          linarith
      have heq : nativeEnergyPlateau (b := b) 1 = Real.smoothTransition ∘ f := by
        funext v
        simp [nativeEnergyPlateau, f, Function.comp_apply]
      rw [heq]
      have h := norm_iteratedFDeriv_comp_le (N := 2) Real.smoothTransition.contDiff hf
        (by exact_mod_cast hn) v (fun i hi => hTransition i (hi.trans hn) (f v)) hfBound
      refine h.trans ?_
      have hfac : (n.factorial : ℝ) ≤ 2 := by
        have h := Nat.factorial_le hn
        norm_num at h
        exact_mod_cast h
      have hpow : (4 : ℝ) ^ n ≤ 16 := by
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn).trans (by norm_num)
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hfac (show 0 ≤ C by linarith)) hpow
        (by positivity) (by positivity : 0 ≤ 2 * C)).trans_eq (by ring)
    · have hva : 2 * (1 : ℝ) < ‖v‖ := by simpa using lt_of_not_ge hv
      have hOff : nativeEnergyPlateau (b := b) 1 =ᶠ[𝓝 v] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hva] with x hx
        exact nativeEnergyPlateau_zero (R := 1) (by norm_num) (by linarith only [hx])
      have hZero : iteratedFDeriv ℝ n (nativeEnergyPlateau (b := b) 1) v = 0 := by
        simpa using (hOff.iteratedFDeriv ℝ n).eq_of_nhds
      rw [hZero, norm_zero]
      positivity
  let L : E →L[ℝ] E := R⁻¹ • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖R⁻¹ • v‖ ≤ 1 * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hR))]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) (norm_nonneg _)
  have hEq : nativeEnergyPlateau (b := b) R = nativeEnergyPlateau 1 ∘ L := by
    funext v
    simp only [nativeEnergyPlateau, Function.comp_apply, L, smul_apply,
      ContinuousLinearMap.id_apply, one_pow, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (zero_le_one.trans hR)), mul_pow, inv_pow, div_eq_mul_inv, inv_one, one_mul, mul_comm]
  rw [hEq, L.iteratedFDeriv_comp_right (nativeEnergyPlateau_smooth 1 2) z (by exact_mod_cast hn)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans (hbound (L z))

/-- The fixed plateau and the original bank give the entire cutoff
price once the numerator and the floored aperture have been priced. -/
theorem physicalTrace_nativeLocalizedCorrection_bank_jets :
    ∃ C ≥ (1 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j) (hb : 0 ≤ s.band j)
      (χ : ℝ → ℝ) (F H : SignedFreeNativeEnergy (s.band j) → ℝ)
      {δ R A : ℝ} (_hδ : 0 < δ) (_hR : 1 ≤ R) (_hA : 0 ≤ A)
      (_hχ : ContDiff ℝ 4 χ) (_hF : ContDiff ℝ 3 F) (_hH : ContDiff ℝ 2 H)
      (B : NativeCollarBankCostThrough 2 S (2 * R)) (J : ℕ → ℝ) (_hJ₀ : ∀ n, 0 ≤ J n),
      let U := ball (0 : SignedFreeNativeEnergy (s.band j)) (2 * R)
      let D := nativeNormalizerFloor δ ∘ physicalTraceNativeNormalizer S
      ContDiffOn ℝ 2 (physicalTraceNativeNormalizer S) U →
      (∀ n ≤ 2, ∀ w ∈ U, ‖iteratedFDeriv ℝ n (physicalTraceNativeCorrection hb χ F H) w‖ ≤ J n) →
      (∀ n, 1 ≤ n → n ≤ 2 → ∀ w ∈ U, ‖iteratedFDeriv ℝ n D w‖ ≤ A ^ n) →
      ∀ n ≤ 2, ∀ w, ‖iteratedFDeriv ℝ n (physicalTraceNativeLocalizedCorrection S hb χ F H δ R) w‖ ≤
        physicalTraceNativeLocalizationPrice δ A (fun _ => C)
          (fun k => B.multiplier * nativeCollarProbePrice S ^ k) J n := by
  obtain ⟨C, hC, hPlateau⟩ := physicalTrace_nativeEnergyPlateau_price
  refine ⟨C, hC, ?_⟩
  intro s j S hb χ F H δ R A hδ hR hA hχ hF hH B J hJ₀ U D hD hJ hAjet
  exact physicalTrace_nativeLocalizedCorrection_jets S hb χ F H hδ (zero_lt_one.trans_le hR) hA hχ hF hH
    (fun _ => C) (fun k => B.multiplier * nativeCollarProbePrice S ^ k) J
    (fun _ => zero_le_one.trans hC) (fun k =>
      mul_nonneg B.multiplierNonneg (pow_nonneg (nativeCollarProbePrice_nonneg S) k)) hJ₀
    hD (fun n hn w _ => hPlateau hR n hn w)
    (fun n hn w hw => physicalTrace_nativeAnnularMultiplier_price S B n hn w (mem_ball_zero_iff.mp hw).le)
    hJ hAjet

/-- The same explicit price is subpower at either derivative order when
the registered normalizer, original probe bank and numerator pay their rows. -/
theorem physicalTrace_nativeLocalizedCorrection_bank_price_subpower
    {δ A B K : ℕ → ℝ} {J : ℕ → ℕ → ℝ} (C : ℝ) (n : ℕ)
    (hδ : subpower atTop r (fun j => (δ j)⁻¹) 0) (hA : subpower atTop r A 0)
    (hB : subpower atTop r B 0) (hK : subpower atTop r K 0)
    (hJ : ∀ k ≤ n, subpower atTop r (fun j => J j k) 0) :
    subpower atTop r (fun j => physicalTraceNativeLocalizationPrice (δ j) (A j) (fun _ => C)
      (fun k => B j * K j ^ k) (J j) n) 0 :=
  physicalTrace_nativeLocalizationPrice_subpower n hδ hA (fun _ _ => tubeRatio_subpower_const C)
    (fun k _ => tubeRatio_subpower_mul hB (tubeRatio_subpower_pow hK k)) hJ

end QG.Scalar.Fields
