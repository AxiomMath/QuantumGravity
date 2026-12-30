import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedBandRows
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-! Small-mass squared rows of the full physical two-to-three marked kernel. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private tendsto_rpow_log_pow from QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

private theorem markedRow_denominator_le {P : Four} (hP : 0 ≤ P.1)
    {p : Shell 2} {q : Shell 3} (hp : total p = P) (hq : total q = P) (a : Fin 3) :
    addedMarkEnergyDenominator p q a ≤ P.1 ^ 2 := by
  have hpair {n : ℕ} (v : Shell n) (hv : total v = P) (i j : Fin n) :
      Real.sqrt (hardEnergyProduct v i j) ≤ P.1 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨hP, ?_⟩
    unfold hardEnergyProduct
    rw [pow_two]
    exact mul_le_mul (by simpa only [hv] using shell_leg_norm_le_total v i)
      (by simpa only [hv] using shell_leg_norm_le_total v j) (norm_nonneg _) hP
  unfold addedMarkEnergyDenominator
  rw [pow_two]
  exact mul_le_mul (hpair p hp _ _) (hpair q hq _ _) (Real.sqrt_nonneg _) hP

private theorem markedRow_remove_normalization {P : Four} (hP : 0 ≤ P.1)
    {p : Shell 2} (hp : total p = P) (a : Fin 3) {K f : Shell 3 → ℂ}
    (hK : Measurable K)
    (hf : ∀ q, total q = P → f q = K q * (addedMarkEnergyDenominator p q a : ℂ))
    {C : ℝ} (hr : (∫⁻ q, ‖K q‖ₑ ^ 2 ∂occupationFibreMeasure 1 P) ≤ ENNReal.ofReal C) :
    (∫⁻ q, ‖f q‖ₑ ^ 2 ∂occupationFibreMeasure 1 P) ≤
      ENNReal.ofReal ((P.1 ^ 2)^2) * ENNReal.ofReal C := by
  have hden (q : Shell 3) : 0 ≤ addedMarkEnergyDenominator p q a := by
    unfold addedMarkEnergyDenominator
    positivity
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal ((P.1 ^ 2)^2) * ‖K q‖ₑ ^ 2 ∂occupationFibreMeasure 1 P := by
      apply lintegral_mono_ae
      filter_upwards [ae_occupationFibreMeasure_total 1 P] with q hq
      have h : ‖f q‖ ≤ (P.1 ^ 2) * ‖K q‖ := by
        rw [hf q hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hden q), mul_comm]
        exact mul_le_mul_of_nonneg_right (markedRow_denominator_le hP hp hq a) (norm_nonneg _)
      have h' := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ofReal_norm, ofReal_norm] at h'
      exact h'
    _ ≤ _ := by
      rw [lintegral_const_mul _ (hK.enorm.pow_const 2)]
      exact mul_le_mul' le_rfl hr

private theorem markedRow_tendsto (b : ℕ) :
    Tendsto (fun E : ℝ => E^2 * (1 + |Real.log E|)^b) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun E : ℝ => E ^ (7/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (7/4 : ℝ) (.inr (by norm_num))).continuousWithinAt
      (s := Ioi 0)
    simpa only [ContinuousWithinAt, Real.zero_rpow (by norm_num : (7/4 : ℝ) ≠ 0)] using h
  have h := hpow.mul (tendsto_rpow_log_pow b)
  rw [mul_zero] at h
  refine h.congr' ?_
  have hE : ∀ᶠ E : ℝ in 𝓝[>] 0, E ∈ Ioo (0 : ℝ) 1 :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1, (show (1 : ℝ) ∈ Ioi 0 by norm_num), Subset.rfl⟩
  filter_upwards [hE] with E hE
  have hlog : Real.log E ≤ 0 := Real.log_nonpos hE.1.le hE.2.le
  rw [Real.log_div one_ne_zero hE.1.ne', Real.log_one, zero_sub, abs_of_nonpos hlog,
    ← mul_assoc, ← Real.rpow_add hE.1, show (7/4 : ℝ)+(1/4) = 2 by norm_num, Real.rpow_two]

private theorem markedRow_tendsto_piece {E : ℝ → ℝ} (hE : Tendsto E (𝓝[>] 0) (𝓝[>] 0))
    {δ : ℝ} (hδ : 0 < δ) (C C' : ℝ) (b : ℕ) :
    Tendsto (fun ξ => if E ξ ≤ δ then C * (E ξ ^ 2 * (1 + |Real.log (E ξ)|)^b) else C')
      (𝓝[>] 0) (𝓝 0) := by
  have ht := ((markedRow_tendsto b).comp hE).const_mul C
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(hE.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hδ)] with ξ hξ
  exact (ite_eq_left (show E ξ ≤ δ from hξ.le)).symm

private theorem markedRow_enorm_sq_add (x : ℂ) (y : Fin 3 → ℂ) :
    ‖x + ∑ a, y a‖ₑ ^ 2 ≤ 4 * (‖x‖ₑ ^ 2 + ∑ a, ‖y a‖ₑ ^ 2) := by
  have htri := norm_add_le x (∑ a, y a)
  have hsum := norm_sum_le Finset.univ y
  have hle : ‖x + ∑ a, y a‖ ≤ ‖x‖ + ‖y 0‖ + ‖y 1‖ + ‖y 2‖ := by
    simp only [Fin.sum_univ_three] at htri hsum ⊢
    linarith only [htri, hsum]
  have hsq : (‖x‖ + ‖y 0‖ + ‖y 1‖ + ‖y 2‖)^2 ≤
      4 * (‖x‖^2 + (‖y 0‖^2 + ‖y 1‖^2 + ‖y 2‖^2)) := by
    nlinarith only [sq_nonneg (‖x‖ - ‖y 0‖), sq_nonneg (‖x‖ - ‖y 1‖),
      sq_nonneg (‖x‖ - ‖y 2‖), sq_nonneg (‖y 0‖ - ‖y 1‖),
      sq_nonneg (‖y 0‖ - ‖y 2‖), sq_nonneg (‖y 1‖ - ‖y 2‖)]
  have h := ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans hsq)
  simpa only [Fin.sum_univ_three, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num),
    ENNReal.ofReal_add (by positivity : 0 ≤ ‖x‖^2)
      (by positivity : 0 ≤ ‖y 0‖^2 + ‖y 1‖^2 + ‖y 2‖^2),
    ENNReal.ofReal_add (by positivity : 0 ≤ ‖y 0‖^2 + ‖y 1‖^2) (sq_nonneg ‖y 2‖),
    ENNReal.ofReal_add (sq_nonneg ‖y 0‖) (sq_nonneg ‖y 1‖),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_ofNat] using h

/-- The physical full marked row has squared norm bounded by a square
of the mass parameter times a vanishing envelope. -/
theorem exists_subleadingMarkedRows (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) (hs : A.Rs ≤ 1/2) :
    ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ξ : ℝ) (hξ : 0 < ξ), let P := physicalRestCentre c ⟨ξ,hξ⟩
        ∀ (i : Spins 2) (j : Spins 3), ∀ᵐ p ∂occupationFibreMeasure 0 P,
          (∫⁻ q, ‖marked A c true p q i j‖ₑ ^ 2 ∂occupationFibreMeasure 1 P) ≤
            ENNReal.ofReal ((ξ * L ξ)^2) := by
  obtain ⟨δo,hδo,Co,hCo,hOrigSmall⟩ := exists_fixedTotalOriginalMark_small_square_row A c hA
  obtain ⟨δa,hδa,Ca,hCa,b,hAddedSmall⟩ := exists_fixedTotalAddedMark_small_square_row A c hs
  obtain ⟨Uo,hUo,hOrigAll⟩ := exists_fixedTotalOriginalMark_square_row A c hA
  obtain ⟨Ua,hUa,hAddedAll⟩ := exists_fixedTotalAddedMark_square_row A c hs
  let E (ξ : ℝ) := c.mass * Real.sqrt ξ
  let O (ξ : ℝ) := if E ξ ≤ δo then Co.toReal * (E ξ ^ 2 * (1 + |Real.log (E ξ)|)^6) else Uo.toReal
  let V (ξ : ℝ) := if E ξ ≤ δa then Ca.toReal * (E ξ ^ 2 * (1 + |Real.log (E ξ)|)^(2*b)) else Ua.toReal
  let L (ξ : ℝ) := 2 * c.mass^2 * Real.sqrt (O ξ + 3 * V ξ)
  have hE : Tendsto E (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [E, Function.comp_def, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp ht).const_mul c.mass
    · exact eventually_mem_nhdsWithin.mono fun ξ hξ =>
        mul_pos (planck_pos c) (Real.sqrt_pos.mpr (show 0 < ξ from hξ))
  have hO : Tendsto O (𝓝[>] 0) (𝓝 0) := markedRow_tendsto_piece hE hδo _ _ 6
  have hV : Tendsto V (𝓝[>] 0) (𝓝 0) := markedRow_tendsto_piece hE hδa _ _ (2*b)
  have hL : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ξ => O ξ + 3 * V ξ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hO.add (hV.const_mul 3)
    simpa only [L, Function.comp_def, mul_zero, add_zero, Real.sqrt_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp h).const_mul (2 * c.mass^2)
  refine ⟨L, fun ξ _ => by unfold L; positivity, hL, ?_⟩
  intro ξ hξ P i j
  have hP : 0 < E ξ := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have ho : 0 ≤ O ξ := by unfold O; split <;> positivity
  have hv : 0 ≤ V ξ := by unfold V; split <;> positivity
  have hOrig (a : Fin 3) (u v : Axis) :
      FixedTotalMarkedSquareRow (fixedTotalOriginalMarkNormalized A c a u v) (E ξ)
        (ENNReal.ofReal (O ξ)) := by
    unfold O
    split_ifs with h
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCo]
      exact hOrigSmall (E ξ) ⟨hP,h⟩ a u v
    · rw [ENNReal.ofReal_toReal hUo]
      exact hOrigAll (E ξ) a u v
  have hAdded (a : Fin 3) :
      FixedTotalMarkedSquareRow (fun z => energyNormalizedAddedMark A c z.1 z.2 a i j) (E ξ)
        (ENNReal.ofReal (V ξ)) := by
    unfold V
    split_ifs with h
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCa]
      exact hAddedSmall (E ξ) ⟨hP,h⟩ a i j
    · rw [ENNReal.ofReal_toReal hUa]
      exact hAddedAll (E ξ) a i j
  let f (p : Shell 2) (q : Shell 3) := marked A c false p q i j
  let g (a : Fin 3) (p : Shell 2) (q : Shell 3) := addedMarkSlot A c p q a i j
  let B := ENNReal.ofReal ((E ξ ^ 2)^2)
  have hF : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      (∫⁻ q, ‖f p q‖ₑ ^ 2 ∂occupationFibreMeasure 1 P) ≤ B * ENNReal.ofReal (O ξ) := by
    rcases marked_false_eq_zero_or_originalMark A c i j with hz | ⟨a,u,v,hf⟩
    · exact ae_of_all _ fun p => by simpa only [f, hz, enorm_zero, zero_pow (by decide : 2 ≠ 0),
        lintegral_zero] using (show 0 ≤ B * ENNReal.ofReal (O ξ) from zero_le)
    · filter_upwards [ae_occupationFibreMeasure_total 0 P, hOrig a u v P le_rfl] with p hp hk
      refine markedRow_remove_normalization hP.le hp a
        ((measurable_fixedTotalOriginalMarkNormalized A c a u v).comp measurable_prodMk_left)
        (fun q hq => ?_) hk
      have hP' : ‖(total p).2‖ < (total p).1 := by rw [hp]; exact P.property
      have hcon : total p = total (q ∘ markedOutputPermutation a) := by
        rwa [total_perm, hq]
      change marked A c false p q i j = _
      rw [hf, ← originalMark_cyclic_slot,
        originalMark_eq_energyNormalized_mul A c hP' hcon, Complex.ofReal_mul]
      rfl
  have hG (a : Fin 3) : ∀ᵐ p ∂occupationFibreMeasure 0 P,
      (∫⁻ q, ‖g a p q‖ₑ ^ 2 ∂occupationFibreMeasure 1 P) ≤ B * ENNReal.ofReal (V ξ) := by
    filter_upwards [ae_occupationFibreMeasure_total 0 P, hAdded a P le_rfl] with p hp hk
    refine markedRow_remove_normalization hP.le hp a
      ((measurable_energyNormalizedAddedMark A c a i j).comp measurable_prodMk_left)
      (fun q hq => ?_) hk
    exact addedMarkSlot_eq_energyNormalized_mul A c hs a i j
      (by rw [hp]; exact P.property) (hp.trans hq.symm)
  filter_upwards [hF, ae_all_iff.mpr hG] with p hf hg
  have hfm : Measurable (fun q => ‖f p q‖ₑ ^ 2) :=
    ((measurable_marked A c false i j).comp (measurable_prodMk_left (x := p))).enorm.pow_const 2
  have hgm (a : Fin 3) : Measurable (fun q => ‖g a p q‖ₑ ^ 2) :=
    ((measurable_addedMarkSlot A c a i j).comp
      (measurable_prodMk_left (x := p))).enorm.pow_const 2
  calc
    _ ≤ ∫⁻ q, 4 * (‖f p q‖ₑ ^ 2 + ∑ a, ‖g a p q‖ₑ ^ 2) ∂occupationFibreMeasure 1 P := by
      apply lintegral_mono
      intro q
      have he : marked A c true p q i j = f p q + ∑ a, g a p q := by
        rw [← sub_eq_iff_eq_add', marked_true_sub_false_eq_sum_addedMarkSlot]
      change ‖marked A c true p q i j‖ₑ ^ 2 ≤ _
      rw [he]
      exact markedRow_enorm_sq_add _ _
    _ ≤ 4 * (B * ENNReal.ofReal (O ξ) + ∑ _a : Fin 3, B * ENNReal.ofReal (V ξ)) := by
      have hm : Measurable (fun q => ‖f p q‖ₑ ^ 2 + ∑ a, ‖g a p q‖ₑ ^ 2) :=
        hfm.add (Finset.measurable_sum _ (fun a _ => hgm a))
      rw [lintegral_const_mul _ hm, lintegral_add_left hfm,
        lintegral_finsetSum _ (fun a _ => hgm a)]
      exact mul_le_mul' le_rfl (add_le_add hf (Finset.sum_le_sum fun a _ => hg a))
    _ = _ := by
      rw [Fin.sum_univ_three]
      have hR : 0 ≤ O ξ + 3 * V ξ := by positivity
      have hEsq : E ξ ^ 2 = c.mass ^ 2 * ξ := by
        unfold E
        rw [mul_pow, Real.sq_sqrt hξ.le]
      have he : (ξ * L ξ)^2 = 4 * ((E ξ ^ 2)^2 * O ξ +
          (((E ξ ^ 2)^2 * V ξ + (E ξ ^ 2)^2 * V ξ) + (E ξ ^ 2)^2 * V ξ)) := by
        unfold L
        rw [mul_pow, mul_pow, Real.sq_sqrt hR, hEsq]
        ring
      rw [he, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [ENNReal.ofReal_mul (sq_nonneg (E ξ ^ 2)), B, ENNReal.ofReal_ofNat]

end QG.Scalar.Scattering
