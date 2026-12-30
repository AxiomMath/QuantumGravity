import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Absolute estimates for the literal positive-cutoff primal kernel. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Area.Resolvent

open private primalWeight primalKernel weight_integrable primalKernel_integrable
  from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial
open private inverse_sinh_integrable from QG.Scalar.Measurements.Area.Resolvent.AreaScalarPrimalSine

private def primalTailConstant : ℝ := 2 / (1 - Real.exp (-2 * Real.pi)) / Real.pi

private theorem primalTailConstant_pos : 0 < primalTailConstant := by
  unfold primalTailConstant
  apply div_pos _ Real.pi_pos
  apply div_pos (by norm_num)
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))

private theorem primalWeight_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) : 0 ≤ primalWeight τ r := by
  by_cases h : r ∈ Ioi τ
  · rw [primalWeight, indicator_of_mem h]
    exact inv_nonneg.mpr ((Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos (hτ.trans_lt h))).le)
  · simp [primalWeight, indicator_of_notMem h]

private theorem primalWeight_tail {T : ℝ} (hT : 1 ≤ T) :
    (∫ r, primalWeight T r) ≤ primalTailConstant * Real.exp (-(Real.pi * T)) := by
  let C := 2 / (1 - Real.exp (-2 * Real.pi))
  have hTd : 0 < T := zero_lt_one.trans_le hT
  have hD : 0 < 1 - Real.exp (-2 * Real.pi) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hInt : IntegrableOn (fun r => C * Real.exp (-Real.pi * r)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) T).const_mul C
  unfold primalWeight
  rw [integral_indicator measurableSet_Ioi]
  calc
    _ ≤ ∫ r in Ioi T, C * Real.exp (-Real.pi * r) := by
      apply setIntegral_mono_on (inverse_sinh_integrable hTd) hInt measurableSet_Ioi
      intro r hr
      let b := Real.pi * r
      have hb : 0 < b := mul_pos Real.pi_pos (hTd.trans hr)
      have hsh : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
      have hrel : 2 * Real.sinh b * Real.exp (-b) = 1 - Real.exp (-2*b) := by
        rw [show 2 * Real.sinh b = Real.exp b - Real.exp (-b) by rw [Real.sinh_eq]; ring,
          sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          show -b + -b = -2*b by ring]
      change (Real.sinh b)⁻¹ ≤ C * Real.exp (-Real.pi * r)
      rw [show -Real.pi*r = -b by dsimp [b]; ring, inv_eq_one_div, div_le_iff₀ hsh]
      unfold C
      rw [show 2 / (1 - Real.exp (-2 * Real.pi)) * Real.exp (-b) * Real.sinh b =
        (2 * Real.sinh b * Real.exp (-b)) / (1 - Real.exp (-2 * Real.pi)) by ring, hrel]
      apply (le_div_iff₀ hD).mpr
      have hArg : -2*b ≤ -2*Real.pi := by
        dsimp [b]
        have hr₁ : 1 ≤ r := hT.trans hr.le
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hr₁)]
      linarith [Real.exp_le_exp.mpr hArg]
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos)]
      unfold primalTailConstant C
      rw [show -Real.pi*T = -(Real.pi*T) by ring]
      ring

private theorem primalWeight_mass {L : ℝ} (hL : 1 ≤ L) :
    (∫ r, primalWeight L⁻¹ r) ≤ Real.log L + primalTailConstant := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hτ : 0 < L⁻¹ := inv_pos.mpr hL₀
  have hτ' : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  let f (r : ℝ) := (Real.sinh (Real.pi*r))⁻¹
  have hsmall : IntegrableOn f (Ioc L⁻¹ 1) :=
    (inverse_sinh_integrable hτ).mono_set fun _ hr => hr.1
  have hlarge : IntegrableOn f (Ioi 1) := inverse_sinh_integrable zero_lt_one
  have hsplit : Ioc L⁻¹ (1 : ℝ) ∪ Ioi 1 = Ioi L⁻¹ := by
    ext r
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hτ'.trans_lt h
    · intro h
      exact (le_or_gt r 1).imp (fun hr => ⟨h, hr⟩) id
  unfold primalWeight
  rw [integral_indicator measurableSet_Ioi, ← hsplit]
  change (∫ r in Ioc L⁻¹ (1 : ℝ) ∪ Ioi 1, f r) ≤ _
  have hd : Disjoint (Ioc L⁻¹ (1 : ℝ)) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂
  rw [setIntegral_union hd measurableSet_Ioi hsmall hlarge]
  have hs : (∫ r in Ioc L⁻¹ (1 : ℝ), f r) ≤ Real.log L := by
    have hi : IntegrableOn (fun r : ℝ => r⁻¹) (Ioc L⁻¹ 1) :=
      ((continuousOn_id.inv₀ fun r hr => (hτ.trans_le hr.1).ne').integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    calc
      _ ≤ ∫ r in Ioc L⁻¹ (1 : ℝ), r⁻¹ := by
        refine setIntegral_mono_on hsmall hi measurableSet_Ioc fun r hr => ?_
        have hr₀ : 0 < r := hτ.trans hr.1
        exact inv_anti₀ hr₀ ((le_mul_of_one_le_left hr₀.le (by linarith [Real.pi_gt_three])).trans
          (Real.self_le_sinh_iff.mpr (mul_nonneg Real.pi_pos.le hr₀.le)))
      _ = _ := by
        rw [← intervalIntegral.integral_of_le hτ', integral_inv_of_pos hτ zero_lt_one,
          one_div, inv_inv]
  have ht : (∫ r in Ioi (1 : ℝ), f r) ≤ primalTailConstant := by
    have ht := primalWeight_tail (T := 1) le_rfl
    unfold primalWeight at ht
    rw [integral_indicator measurableSet_Ioi] at ht
    exact ht.trans (mul_le_of_le_one_right primalTailConstant_pos.le
      (Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])))
  exact add_le_add hs ht

private theorem primalKernel_norm_le {τ : ℝ} (hτ : 0 < τ) (s r : ℝ) :
    ‖primalKernel s τ r‖ ≤ primalWeight τ r + primalWeight τ (-r) := by
  rw [primalKernel, norm_mul, norm_div, show ‖cis _‖ = 1 from Complex.norm_exp_I_mul_ofReal _, norm_mul,
    Complex.norm_I]
  have h₁ := primalWeight_nonneg hτ.le r
  have h₂ := primalWeight_nonneg hτ.le (-r)
  have he : ‖(primalWeight τ r : ℂ) - (primalWeight τ (-r) : ℂ)‖ ≤
      primalWeight τ r + primalWeight τ (-r) :=
    (norm_sub_le _ _).trans_eq (by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂])
  have hhalf : 1 / (‖(2 : ℂ)‖ * 1) ≤ 1 := by norm_num
  exact (mul_le_of_le_one_left (norm_nonneg _) hhalf).trans he

private theorem weight_reflection_integral (τ : ℝ) :
    (∫ r, primalWeight τ (-r)) = ∫ r, primalWeight τ r :=
  (Measure.measurePreserving_neg volume).integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding _

/-- The absolute kernel mass is logarithmic at the spatial reciprocal cutoff. -/
theorem primalKernel_mass_le {L : ℝ} (hL : 1 ≤ L) (s : ℝ) :
    (∫ r, ‖primalKernel s L⁻¹ r‖) ≤ 2 * (Real.log L + primalTailConstant) := by
  have hτ : 0 < L⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hL)
  have hi := weight_integrable hτ
  calc
    _ ≤ ∫ r, primalWeight L⁻¹ r + primalWeight L⁻¹ (-r) :=
      integral_mono (primalKernel_integrable s hτ).norm (hi.add hi.comp_neg)
        (primalKernel_norm_le hτ s)
    _ ≤ _ := by
      rw [integral_add hi hi.comp_neg, weight_reflection_integral, ← two_mul]
      exact mul_le_mul_of_nonneg_left (primalWeight_mass hL) (by norm_num)

/-- A uniform error on the central time interval and the bound two outside it
give the indicated whole-time primal column budget, uniformly in the phase. -/
theorem primalKernel_error_le {L T η : ℝ} (hL : 1 ≤ L) (hT : 1 ≤ T) (hη : 0 ≤ η)
    (s : ℝ) (d : ℝ → ℝ) (hd : AEStronglyMeasurable d volume)
    (hunit : ∀ r, 0 ≤ d r ∧ d r ≤ 2) (hlocal : ∀ r, |r| ≤ T → d r ≤ η) :
    (∫ r, ‖primalKernel s L⁻¹ r‖ * d r) ≤
      2 * η * (Real.log L + primalTailConstant) +
        4 * primalTailConstant * Real.exp (-(Real.pi * T)) := by
  have hτ : 0 < L⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hL)
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hτT : L⁻¹ ≤ T := (inv_le_one_of_one_le₀ hL).trans hT
  let p := primalWeight L⁻¹
  let q := primalWeight T
  have hp (r : ℝ) : 0 ≤ p r := primalWeight_nonneg hτ.le r
  have hq (r : ℝ) : 0 ≤ q r := primalWeight_nonneg hT₀.le r
  have hb (r z : ℝ) (hz : |z| = |r|) : p z * d r ≤ η * p z + 2 * q z := by
    by_cases hr : |r| ≤ T
    · exact (mul_le_mul_of_nonneg_left (hlocal r hr) (hp z)).trans
        (by rw [mul_comm]; exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (hq z)))
    · have hzT : T < |z| := hz.symm ▸ lt_of_not_ge hr
      by_cases hpos : z ∈ Ioi L⁻¹
      · have hz₀ : 0 < z := hτ.trans hpos
        have hzT' : z ∈ Ioi T := by rwa [abs_of_pos hz₀] at hzT
        have he : p z = q z := by
          simp only [p, q, primalWeight, indicator_of_mem hpos, indicator_of_mem hzT']
        exact (mul_le_mul_of_nonneg_left (hunit r).2 (hp z)).trans
          (by rw [he, mul_comm _ (2 : ℝ)]; exact le_add_of_nonneg_left (mul_nonneg hη (hq z)))
      · have he : p z = 0 := indicator_of_notMem hpos _
        rw [he, zero_mul, mul_zero, zero_add]
        exact mul_nonneg (by norm_num) (hq z)
  have hInt : Integrable (fun r => ‖primalKernel s L⁻¹ r‖ * d r) :=
    (primalKernel_integrable s hτ).norm.mul_bdd hd
      (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hunit r).1]; exact (hunit r).2)
  have hpi : Integrable p := weight_integrable hτ
  have hqi : Integrable q := weight_integrable hT₀
  let F (r : ℝ) := η * (p r + p (-r)) + 2 * (q r + q (-r))
  have hF : Integrable F := ((hpi.add hpi.comp_neg).const_mul η).add
    ((hqi.add hqi.comp_neg).const_mul 2)
  calc
    _ ≤ ∫ r, F r := by
      refine integral_mono hInt hF fun r => ?_
      have h₁ := hb r r rfl
      have h₂ := hb r (-r) (abs_neg _)
      exact (mul_le_mul_of_nonneg_right (primalKernel_norm_le hτ s r) (hunit r).1).trans
        (by dsimp only [F]; linarith)
    _ = 2 * η * (∫ r, p r) + 4 * (∫ r, q r) := by
      have h := integral_add ((hpi.add hpi.comp_neg).const_mul η) ((hqi.add hqi.comp_neg).const_mul 2)
      simp only [Pi.add_apply] at h
      dsimp only [F]
      rw [h, integral_const_mul, integral_const_mul, integral_add hpi hpi.comp_neg,
        integral_add hqi hqi.comp_neg]
      unfold p q
      rw [weight_reflection_integral, weight_reflection_integral]
      ring
    _ ≤ _ := (add_le_add
      (mul_le_mul_of_nonneg_left (primalWeight_mass hL) (by positivity))
      (mul_le_mul_of_nonneg_left (primalWeight_tail hT) (by norm_num))).trans_eq (by ring)

end QG.Scalar.Measurements.Area.Resolvent
