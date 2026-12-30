import QG.Scalar.Scattering.Delay.ActiveRadialPairing
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Cartesian Schur control of the original conserving quartic on arbitrary
ordered spectator and active columns. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ENNReal ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

open private leftCartesian rightCartesian shellEnergySet measurableSet_shellEnergySet
  shellLeftWeight shellRightWeight measurable_jac from QG.Scalar.Scattering.LowerClock.LiftIntegrability

private theorem weighted_square_lintegral_le {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {κ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite κ] [SFinite ν] [SFinite ρ]
    {w : Z → ℝ≥0∞} (hw : Measurable w) {b : Z → Y} (hb : Measurable b) {C : ℝ≥0∞}
    (hdom : (ρ.withDensity w).map b ≤ C • ν)
    {F : X × Y → ℂ} (hF : Measurable F) :
    (∫⁻ z, w z.2 * ‖F (z.1, b z.2)‖ₑ ^ 2 ∂κ.prod ρ) ≤
      C * ∫⁻ z, ‖F z‖ₑ ^ 2 ∂κ.prod ν := by
  let ρw := ρ.withDensity w
  have : SFinite ρw := inferInstanceAs (SFinite (ρ.withDensity w))
  have hmap : (κ.prod ρw).map (Prod.map id b) ≤ C • (κ.prod ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hb, Measure.map_id, ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hdom
  have hW : κ.prod ρw = (κ.prod ρ).withDensity (fun z => w z.2) := prod_withDensity_right hw
  have hfun : Measurable (fun z : X × Y => ‖F z‖ₑ ^ (2 : ℕ)) := hF.enorm.pow_const 2
  calc
    _ = ∫⁻ z : X × Z, ‖F (z.1, b z.2)‖ₑ ^ 2 ∂κ.prod ρw := by
      rw [hW]
      exact (lintegral_withDensity_eq_lintegral_mul₀'
        (show AEMeasurable (fun z : X × Z => w z.2) (κ.prod ρ) from
          (hw.comp measurable_snd).aemeasurable)
        (show AEMeasurable (fun z : X × Z => ‖F (z.1, b z.2)‖ₑ ^ 2) _ from
          (hfun.comp (measurable_id.prodMap hb)).aemeasurable)).symm
    _ = ∫⁻ z : X × Y, ‖F z‖ₑ ^ 2 ∂(κ.prod ρw).map (Prod.map id b) :=
      (lintegral_map hfun (measurable_id.prodMap hb)).symm
    _ ≤ ∫⁻ z : X × Y, ‖F z‖ₑ ^ 2 ∂C • (κ.prod ν) := lintegral_mono' hmap le_rfl
    _ = _ := lintegral_smul_measure C _

private abbrev ActiveColumn (n : ℕ) :=
  Lp ℂ 2 ((volume : Measure (Shell n)).prod (volume : Measure (Shell 2)))

private def pairSlotTerm (c : Constants) {n : ℕ} (K : KernelRS 2 2) (i j : Spins 2)
    (u v : ActiveColumn n) (z : Shell n × (Shell 2 × Shell 2)) : ℂ :=
  conj ((jac c z.2.2 : ℂ) * v (z.1, rightCartesian c z.2)) * K z.2.1 z.2.2 i j *
    ((jac c z.2.1 : ℂ) * u (z.1, leftCartesian c z.2))

private theorem slot_square_lintegral (n : ℕ) (v : ActiveColumn n) :
    (∫⁻ z, ‖v z‖ₑ ^ (2 : ℕ) ∂(volume : Measure (Shell n)).prod volume) =
      ENNReal.ofReal (‖v‖ ^ 2) := by
  have h := (Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hn := Recognition.sqNorm (Lp.memLp v)
  rw [Recognition.sqRepEq (Lp.memLp v), Lp.toLp_coeFn] at hn
  rw [hn, ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem sqrt_weight_mul_pow (a : ℂ) (b : ℝ) (z : ℂ) :
    (ENNReal.ofReal (Real.sqrt ‖a‖) * ‖b‖ₑ * ‖z‖ₑ) ^ 2 =
      (‖a‖ₑ * ‖b‖ₑ ^ 2) * ‖z‖ₑ ^ 2 := by
  rw [mul_pow, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _),
    ofReal_norm]

private theorem pairSlotTerm_absolute_bound (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (n : ℕ) (i j : Spins 2) {C L : ℝ}
    (hdom : ShellWeightedMarginalAt p K D i j C L) (u v : ActiveColumn n) :
    let ρ := (volume : Measure (Shell n)).prod ((p.measure 2 2).restrict (shellEnergySet 2 2 D))
    Integrable (pairSlotTerm c K i j u v) ρ ∧
      (∫ z, ‖pairSlotTerm c K i j u v z‖ ∂ρ) ≤ Real.sqrt C * Real.sqrt L * ‖u‖ * ‖v‖ := by
  let ν : Measure (Shell n) := volume
  let ψ := (p.measure 2 2).restrict (shellEnergySet 2 2 D)
  let ρ := ν.prod ψ
  have : SigmaFinite (p.measure 2 2) := conservation_sigmaFinite (p.coarea 2 2 (by decide) (by decide))
  let wL := shellLeftWeight c K i j
  let wR := shellRightWeight c K i j
  have hl : Measurable (leftCartesian c : Shell 2 × Shell 2 → Shell 2) :=
    (measurable_const_smul _).comp measurable_fst
  have hr : Measurable (rightCartesian c : Shell 2 × Shell 2 → Shell 2) :=
    (measurable_const_smul _).comp measurable_snd
  have hJL := (measurable_jac c 2).comp (measurable_fst : Measurable (Prod.fst : Shell 2 × Shell 2 → _))
  have hJR := (measurable_jac c 2).comp (measurable_snd : Measurable (Prod.snd : Shell 2 × Shell 2 → _))
  have hwL : Measurable wL := (hK i j).enorm.mul (hJL.enorm.pow_const 2)
  have hwR : Measurable wR := (hK i j).enorm.mul (hJR.enorm.pow_const 2)
  let f (z : Shell n × (Shell 2 × Shell 2)) :=
    ENNReal.ofReal (Real.sqrt ‖K z.2.1 z.2.2 i j‖) * ‖jac c z.2.1‖ₑ * ‖u (z.1, leftCartesian c z.2)‖ₑ
  let g (z : Shell n × (Shell 2 × Shell 2)) :=
    ENNReal.ofReal (Real.sqrt ‖K z.2.1 z.2.2 i j‖) * ‖jac c z.2.2‖ₑ * ‖v (z.1, rightCartesian c z.2)‖ₑ
  have hkernel := (hK i j).comp (measurable_snd : Measurable (Prod.snd : Shell n × (Shell 2 × Shell 2) → _))
  have hu := (Lp.stronglyMeasurable u).measurable.comp (measurable_id.prodMap hl)
  have hv := (Lp.stronglyMeasurable v).measurable.comp (measurable_id.prodMap hr)
  have hw := (hkernel.norm.sqrt).ennreal_ofReal
  have hf : Measurable f := (hw.mul (hJL.comp measurable_snd).enorm).mul hu.enorm
  have hg : Measurable g := (hw.mul (hJR.comp measurable_snd).enorm).mul hv.enorm
  have habs (z : Shell n × (Shell 2 × Shell 2)) : ‖pairSlotTerm c K i j u v z‖ₑ = f z * g z := by
    have hj (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
    simp only [pairSlotTerm, enorm_mul, RCLike.enorm_conj, hj, f, g]
    nth_rw 1 [show ‖K z.2.1 z.2.2 i j‖ₑ =
      (ENNReal.ofReal (Real.sqrt ‖K z.2.1 z.2.2 i j‖)) ^ 2 by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _), ofReal_norm]]
    ring
  have hf2 : (∫⁻ z, f z ^ (2 : ℕ) ∂ρ) ≤ ENNReal.ofReal C * ENNReal.ofReal (‖u‖ ^ 2) := by
    simp_rw [f, sqrt_weight_mul_pow]
    exact (weighted_square_lintegral_le (κ := ν) (ρ := ψ) hwL hl hdom.1
      (Lp.stronglyMeasurable u).measurable).trans_eq (congrArg (_ * ·) (slot_square_lintegral n u))
  have hg2 : (∫⁻ z, g z ^ (2 : ℕ) ∂ρ) ≤ ENNReal.ofReal L * ENNReal.ofReal (‖v‖ ^ 2) := by
    simp_rw [g, sqrt_weight_mul_pow]
    exact (weighted_square_lintegral_le (κ := ν) (ρ := ψ) hwR hr hdom.2
      (Lp.stronglyMeasurable v).measurable).trans_eq (congrArg (_ * ·) (slot_square_lintegral n v))
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ h2 hf.aemeasurable hg.aemeasurable
  simp only [ENNReal.rpow_two] at hh
  have hbound : (∫⁻ z, ‖pairSlotTerm c K i j u v z‖ₑ ∂ρ) ≤
      ENNReal.ofReal (Real.sqrt C * Real.sqrt L * ‖u‖ * ‖v‖) := by
    simp_rw [habs]
    refine hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hf2 (by norm_num))
      (ENNReal.rpow_le_rpow hg2 (by norm_num))) |>.trans ?_
    have hs (a : ℝ) : (ENNReal.ofReal a) ^ (1 / 2 : ℝ) = ENNReal.ofReal √a := by
      by_cases ha : 0 ≤ a
      · rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]
      · simp [ENNReal.ofReal_eq_zero.mpr (le_of_lt (lt_of_not_ge ha)),
          Real.sqrt_eq_zero_of_nonpos (le_of_lt (lt_of_not_ge ha)), ENNReal.zero_rpow_of_pos]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      hs, hs, hs, hs, Real.sqrt_sq (norm_nonneg u), Real.sqrt_sq (norm_nonneg v),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg C), ← ENNReal.ofReal_mul (Real.sqrt_nonneg L),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u))]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hS : AEStronglyMeasurable (pairSlotTerm c K i j u v) ρ :=
    ((((Complex.continuous_ofReal.measurable.comp (hJR.comp measurable_snd)).mul hv).aestronglyMeasurable.star).mul
      hkernel.aestronglyMeasurable).mul
      (((Complex.continuous_ofReal.measurable.comp (hJL.comp measurable_snd)).mul hu).aestronglyMeasurable)
  have hI : Integrable (pairSlotTerm c K i j u v) ρ :=
    ⟨hS, hasFiniteIntegral_iff_enorm.mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm hI]
  exact hbound

private theorem pairSlotTerm_integrable_bound (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (n : ℕ) (i j : Spins 2) {C L : ℝ}
    (hdom : ShellWeightedMarginalAt p K D i j C L) (u v : ActiveColumn n) :
    let ρ := (volume : Measure (Shell n)).prod ((p.measure 2 2).restrict (shellEnergySet 2 2 D))
    Integrable (pairSlotTerm c K i j u v) ρ ∧
      ‖∫ z, pairSlotTerm c K i j u v z ∂ρ‖ ≤ Real.sqrt C * Real.sqrt L * ‖u‖ * ‖v‖ := by
  obtain ⟨hi, hb⟩ := pairSlotTerm_absolute_bound p K hK D n i j hdom u v
  exact ⟨hi, (norm_integral_le_integral_norm _).trans hb⟩

end QG.Scalar.Scattering
