import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativePrimalClosure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The large-resolvent cost of a column with controlled commutant
approximants, in the original reciprocal cutoff coordinate. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Recognition
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private areaTrial_nonempty from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativePrimalClosure
open private areaTrial_bddAbove from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativePrimalClosure
open private primal_ofReal_eq_iSup areaCutoffTrial_continuous_cutoff from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativePrimalClosure

variable {K : Hilbert}

theorem areaPrimalColumn_add_le {M : Algebra K} (hZero : 0 ∈ M)
    (hHalf : ∀ X ∈ M, (1 / 2 : ℂ) • X ∈ M)
    {s : ℝ} (hs : 0 ≤ s) (b d v o : K.E) :
    areaPrimalColumn M s (b + d) v o ≤
      2 * (areaPrimalColumn M s b v o + areaPrimalColumn M s d v o) := by
  apply csSup_le (areaTrial_nonempty hZero s (b+d) v o)
  rintro _ ⟨X,hX,rfl⟩
  let Y := (1 / 2 : ℂ) • X
  have hAdj : Y.adjoint = (1 / 2 : ℂ) • X.adjoint := by
    change star ((1 / 2 : ℂ) • X) = (1 / 2 : ℂ) • star X
    simp
  have hY : Y.adjoint ∈ M := hAdj ▸ hHalf X.adjoint hX
  have h (a : K.E) : areaColumnTrial s a v o Y ≤ areaPrimalColumn M s a v o :=
    le_csSup (areaTrial_bddAbove M hs a v o) ⟨Y,hY,rfl⟩
  calc
    _ = 2 * (areaColumnTrial s b v o Y + areaColumnTrial s d v o Y) := by
      unfold areaColumnTrial
      rw [hAdj]
      simp [Y,norm_smul]
      ring
    _ ≤ _ := by linarith [h b,h d]

/-- The pointwise bound uses a commutant operator on the same
observation algebra as the primal cost. -/
theorem areaPrimalColumn_le_of_approximation {M : Algebra K} (hZero : 0 ∈ M)
    {s : ℝ} (hs : 0 < s) (b v o : K.E) (Y : Op K)
    (hComm : ∀ X : Op K, X.adjoint ∈ M → Commute Y.adjoint X) :
    areaPrimalColumn M s b v o ≤ ‖b - Y o‖ ^ 2 + s⁻¹ * (‖Y‖ * ‖v‖) ^ 2 := by
  apply csSup_le (areaTrial_nonempty hZero s b v o)
  rintro _ ⟨X,hX,rfl⟩
  have hYn : ‖Y.adjoint v‖ ≤ ‖Y‖ * ‖v‖ := by
    simpa using Y.adjoint.le_opNorm v
  refine (areaColumnTrial_dual_le hs b v o X Y (hComm X hX)).trans ?_
  gcongr

private theorem image_exp_neg_Ioi (a : ℝ) :
    (fun t : ℝ => Real.exp (-t)) '' Ioi a = Ioo (0 : ℝ) (Real.exp (-a)) := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_lt_neg ht)⟩
  · rintro ⟨hu₀,hu₁⟩
    refine ⟨-Real.log u, ?_, by simp [Real.exp_log hu₀]⟩
    have h : Real.exp (Real.log u) < Real.exp (-a) := by rwa [Real.exp_log hu₀]
    simpa only [mem_Ioi, lt_neg] using (Real.exp_lt_exp.mp h)

private theorem lintegral_cutoff_log (a : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-a)), f u) =
      ∫⁻ t in Ioi a, ENNReal.ofReal (Real.exp (-t)) * f (Real.exp (-t)) := by
  rw [← image_exp_neg_Ioi a]
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
    by simpa [mul_comm] using (hasDerivAt_neg t).exp
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun t _ => (h t).hasDerivWithinAt)
    (fun t _ u _ htu => neg_inj.mp (Real.exp_injective htu))]
  simp [abs_of_pos (Real.exp_pos _)]

private theorem lintegral_Ioi_power_exp {a m C V : ℝ} (ha : 0 < a) (hm : 1 < m)
    (hC : 0 ≤ C) (hV : 0 ≤ V) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (C * t ^ (-m) + V * Real.exp (-(t / 2)))) =
      ENNReal.ofReal (C * (a ^ (1-m) / (m-1)) + 2 * V * Real.exp (-(a / 2))) := by
  have hm' : -m < -1 := by linarith
  have hφ : IntegrableOn (fun t : ℝ => t ^ (-m)) (Ioi a) := integrableOn_Ioi_rpow_of_lt hm' ha
  have he : (fun t : ℝ => Real.exp (-(t/2))) = fun t => Real.exp (-(1/2:ℝ)*t) := by
    funext t
    congr 1
    ring
  have hψ : IntegrableOn (fun t : ℝ => Real.exp (-(t / 2))) (Ioi a) := by
    rw [he]
    exact integrableOn_exp_mul_Ioi (by norm_num) a
  have hsum : IntegrableOn (fun t : ℝ => C * t ^ (-m) + V * Real.exp (-(t / 2))) (Ioi a) :=
    (hφ.const_mul C).add (hψ.const_mul V)
  rw [← ofReal_integral_eq_lintegral_ofReal hsum]
  · rw [integral_add (hφ.const_mul C) (hψ.const_mul V), integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt hm' ha]
    have hp : -m+1 = 1-m := by ring
    have hq : -m+1 = -(m-1) := by ring
    conv_lhs => enter [1, 1, 2, 2]; rw [hq]
    rw [neg_div_neg_eq, hp]
    congr 1
    have h := integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) a
    rw [he, h]
    ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ha.trans ht
    positivity

/-- The squared column approximation error has power `m` in `log s`.
The norm budget `exp((log s)/4)` leaves an exponentially integrable
term. The measure is Lebesgue measure in `u = 1/s` with weight `u⁻¹`,
as in the physical rough-cost estimate. -/
theorem areaPrimalColumn_farTail_of_commutant {M : Algebra K} (hZero : 0 ∈ M)
    (b v o : K.E) {a m C : ℝ} (ha : 0 < a) (hm : 1 < m) (hC : 0 ≤ C)
    (hApprox : ∀ t > a, ∃ Y : Op K,
      (∀ X : Op K, X.adjoint ∈ M → Commute Y.adjoint X) ∧
      ‖b - Y o‖ ^ 2 ≤ C * t ^ (-m) ∧ ‖Y‖ ≤ Real.exp (t / 4)) :
    (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-a)), ENNReal.ofReal
      (u⁻¹ * areaPrimalColumn M u⁻¹ b v o)) ≤
      ENNReal.ofReal (C * (a ^ (1-m) / (m-1)) + 2 * ‖v‖ ^ 2 * Real.exp (-(a / 2))) := by
  rw [lintegral_cutoff_log, ← lintegral_Ioi_power_exp ha hm hC (sq_nonneg ‖v‖)]
  refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
  obtain ⟨Y,hComm,hErr,hY⟩ := hApprox t ht
  have hp := Real.exp_pos (-t)
  rw [← ENNReal.ofReal_mul hp.le, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  apply ENNReal.ofReal_le_ofReal
  refine (areaPrimalColumn_le_of_approximation hZero (inv_pos.mpr hp) b v o Y hComm).trans ?_
  rw [inv_inv]
  refine add_le_add hErr ?_
  calc
    _ ≤ Real.exp (-t) * (Real.exp (t/4) * ‖v‖)^2 := by gcongr
    _ = ‖v‖ ^ 2 * Real.exp (-(t/2)) := by
      rw [mul_pow, pow_two (Real.exp (t/4)), ← Real.exp_add, ← mul_assoc, ← Real.exp_add, mul_comm]
      congr 2
      ring

/-- The physical column can use a representative that agrees on the
observed state. Split its vacuum column into the ordinary coherent
column `b` and the physical difference `d`. The comparison vector `v`
is held fixed in both costs. This combines the full rough cost of `d`
and the far-tail cost on `b` with their original reciprocal measure. -/
theorem areaPrimalColumn_farTail_split {M : Algebra K} (hZero : 0 ∈ M)
    (hHalf : ∀ X ∈ M, (1 / 2 : ℂ) • X ∈ M)
    (b d v o : K.E) {a m C : ℝ} (ha : 0 < a) (hm : 1 < m) (hC : 0 ≤ C)
    (hApprox : ∀ t > a, ∃ Y : Op K,
      (∀ X : Op K, X.adjoint ∈ M → Commute Y.adjoint X) ∧
      ‖b - Y o‖ ^ 2 ≤ C * t ^ (-m) ∧ ‖Y‖ ≤ Real.exp (t / 4))
    (E : ℝ≥0∞) (hRough :
      (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u⁻¹ * areaPrimalColumn M u⁻¹ d v o)) ≤ E) :
    (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-a)), ENNReal.ofReal
      (u⁻¹ * areaPrimalColumn M u⁻¹ (b+d) v o)) ≤
      2 * (ENNReal.ofReal (C * (a ^ (1-m) / (m-1)) + 2 * ‖v‖ ^ 2 * Real.exp (-(a / 2))) + E) := by
  let I := Ioo (0 : ℝ) (Real.exp (-a))
  let f (w : K.E) (u : ℝ) := ENNReal.ofReal (u⁻¹ * areaPrimalColumn M u⁻¹ w v o)
  have hSub : I ⊆ Ioc (0 : ℝ) 1 := fun u hu =>
    ⟨hu.1,hu.2.le.trans ((Real.exp_le_one_iff).2 (neg_nonpos.mpr ha.le))⟩
  have hPoint (u : ℝ) (hu : u ∈ I) : f (b+d) u ≤ 2 * (f b u + f d u) := by
    have hi := inv_nonneg.mpr hu.1.le
    have ht (w : K.E) : 0 ≤ areaPrimalColumn M u⁻¹ w v o := by
      have h := le_csSup (areaTrial_bddAbove M hi w v o)
        (show areaColumnTrial u⁻¹ w v o 0 ∈ _ from
          ⟨0, by simpa only [Set.mem_ofPred_eq, map_zero] using hZero, rfl⟩)
      change areaColumnTrial u⁻¹ w v o 0 ≤ areaPrimalColumn M u⁻¹ w v o at h
      have hz : areaColumnTrial u⁻¹ w v o 0 = 0 := by simp [areaColumnTrial]
      rwa [hz] at h
    have h := mul_le_mul_of_nonneg_left (areaPrimalColumn_add_le hZero hHalf hi b d v o) hi
    rw [show u⁻¹ * (2 * (areaPrimalColumn M u⁻¹ b v o + areaPrimalColumn M u⁻¹ d v o)) =
        2 * (u⁻¹ * areaPrimalColumn M u⁻¹ b v o + u⁻¹ * areaPrimalColumn M u⁻¹ d v o) by ring] at h
    simpa only [f, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (mul_nonneg hi (ht b)) (mul_nonneg hi (ht d))] using
      ENNReal.ofReal_le_ofReal h
  have hf (w : K.E) : AEMeasurable (f w) (volume.restrict I) := by
    let g (u : ℝ) := ⨆ X : {X : Op K | X.adjoint ∈ M}, ENNReal.ofReal
      (u⁻¹ * areaColumnTrial u⁻¹ w v o X.1)
    -- On positive reciprocals the supremum is lower semicontinuous.
    let J := Ioc (0 : ℝ) 1
    have hOn : Measurable (fun u : J => g u.1) := by
      exact (lowerSemicontinuous_iSup fun X : {X : Op K | X.adjoint ∈ M} =>
        (areaCutoffTrial_continuous_cutoff w v o X.1).lowerSemicontinuous).measurable
    obtain ⟨g',hg',hExt⟩ := (MeasurableEmbedding.subtype_coe measurableSet_Ioc).exists_measurable_extend
      hOn (fun _ => inferInstance)
    apply hg'.aemeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (congrFun hExt (⟨u,hSub hu⟩ : J)).trans
      (primal_ofReal_eq_iSup hZero (inv_pos.mpr hu.1) w v o).symm
  change (∫⁻ u in I, f (b+d) u) ≤ _
  calc
    _ ≤ ∫⁻ u in I, 2 * (f b u + f d u) :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hPoint)
    _ = 2 * ((∫⁻ u in I, f b u) + ∫⁻ u in I, f d u) := by
      have hSum : AEMeasurable (fun u => f b u + f d u) (volume.restrict I) := (hf b).add (hf d)
      rw [lintegral_const_mul'' _ hSum, lintegral_add_left' (hf b)]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add
      (areaPrimalColumn_farTail_of_commutant hZero b v o ha hm hC hApprox)
      ((lintegral_mono_set hSub).trans hRough))

/-- The commutant approximation may be given in the occupation and
frequency cutoff `T` of Volume III `sp:III:polynomial-cost`. At each
logarithmic date `t > 4 * Λ^D`, use `T = (t/4)^(1/D)` on the same
column. This gives the polynomial logarithmic tail with an explicit
constant, including the rough cost on the difference column. -/
theorem areaPrimalColumn_farTail_of_polynomial_budget {M : Algebra K} (hZero : 0 ∈ M)
    (hHalf : ∀ X ∈ M, (1 / 2 : ℂ) • X ∈ M)
    (b d v o : K.E) {Λ D m C : ℝ} (hΛ : 0 < Λ) (hD : 0 < D) (hm : 1 < m) (hC : 0 ≤ C)
    (hApprox : ∀ T ≥ Λ, ∃ Y : Op K,
      (∀ X : Op K, X.adjoint ∈ M → Commute Y.adjoint X) ∧
      ‖b - Y o‖ ^ 2 ≤ C * T ^ (D * (-m)) ∧ Real.log (1 + ‖Y‖) ≤ T ^ D)
    (E : ℝ≥0∞) (hRough :
      (∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u⁻¹ * areaPrimalColumn M u⁻¹ d v o)) ≤ E) :
    let a := 4 * Λ ^ D
    (∫⁻ u in Ioo (0 : ℝ) (Real.exp (-a)), ENNReal.ofReal
      (u⁻¹ * areaPrimalColumn M u⁻¹ (b+d) v o)) ≤
      2 * (ENNReal.ofReal ((C * 4 ^ m) * (a ^ (1-m) / (m-1)) +
        2 * ‖v‖ ^ 2 * Real.exp (-(a / 2))) + E) := by
  intro a
  have ha : 0 < a := mul_pos (by norm_num) (Real.rpow_pos_of_pos hΛ _)
  refine areaPrimalColumn_farTail_split hZero hHalf b d v o ha hm
    (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)) ?_ E hRough
  intro t ht
  have ht₀ : 0 < t := ha.trans ht
  let T := (t / 4) ^ D⁻¹
  have hT : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  have hTD : T ^ D = t/4 := by
    dsimp only [T]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hD.ne', Real.rpow_one]
  have hTΛ : Λ ≤ T := by
    by_contra! h
    have hl := Real.rpow_lt_rpow hT h hD
    rw [hTD] at hl
    dsimp [a] at ht
    linarith
  obtain ⟨Y,hComm,hErr,hSize⟩ := hApprox T hTΛ
  refine ⟨Y,hComm,hErr.trans_eq ?_,?_⟩
  · rw [Real.rpow_mul hT, hTD, Real.div_rpow ht₀.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
    ring
  · have hPos : 0 < 1 + ‖Y‖ := by positivity
    have hExp := Real.exp_le_exp.mpr hSize
    rw [Real.exp_log hPos,hTD] at hExp
    linarith

end QG.Scalar.Laboratory.Enlargement
