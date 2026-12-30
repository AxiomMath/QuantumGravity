import QG.Scalar.Fields.Transfers.MovingOrderedWaitPrincipalMatterFourier

/-! The two assignments with a high tensor leg in the differentiated
tensor–scalar–scalar cubic. The output multiplier stays in its original slot. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson
open private matterSymbol matterSymbol_apply matterCoefficient radiusProduct symbolPrefactor
  from QG.Boson.Symbol
open private principalFourier_weighted_norm from QG.Scalar.Fields.Transfers.MovingOrderedWaitPrincipalMatterFourier
open private momentumDecay momentumDecay_memLp from QG.Scalar.Geometry.Dirichlet.Fourier

private theorem matterFourier_contraction_ab (T : Matrix Axis Axis ℂ) (a b : Space3) :
    ‖movingOrderedWaitMatterContraction T a b‖ ≤
      ‖a‖ * ‖b‖ * ∑ i, ∑ j, ‖T i j‖ := by
  simp only [movingOrderedWaitMatterContraction, Finset.sum_mul, Finset.mul_sum]
  calc
    _ ≤ ∑ j, ∑ i, (‖a‖ * ‖b‖) * ‖T i j‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      calc
        ‖a i‖ * ‖T i j‖ * ‖b j‖ ≤ ‖a‖ * ‖T i j‖ * ‖b‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le a i) (norm_nonneg _))
            (PiLp.norm_apply_le b j) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := Finset.sum_comm

/-- Rotate the tensor slot to the front of the original matter summand.
The high output is always slot two in the physical conserving triad. -/
def movingOrderedWaitMatterFourierAt (t : Fin 3) (q ν : Space3) (m : ℝ)
    (f : Fin 3 → Fibre) : ℂ :=
  let k : Shell 3 := ![q, m • ν, -(q + m • ν)]
  let σ := Equiv.addRight t
  let a := k (σ 1)
  let b := k (σ 2)
  (‖k 2‖ : ℂ) * movingOrderedWaitMatterContraction (tensorEntries (f t)) a b /
    (2 * (momentumRadius k : ℂ) * (radiusProduct k : ℂ)) * f (σ 1) sc * f (σ 2) sc

private theorem matterFourier_permuted (c : Constants) (k : Shell 3)
    (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → Fibre) :
    (‖k 2‖ : ℂ) * symbolPrefactor c *
      ((momentumRadius (k ∘ σ) / radiusProduct (k ∘ σ) : ℝ) : ℂ) *
      matterSymbol (k ∘ σ) (f ∘ σ) =
    symbolPrefactor c *
      ((‖k 2‖ : ℂ) * movingOrderedWaitMatterContraction (tensorEntries (f (σ 0)))
        (k (σ 1)) (k (σ 2)) / (2 * (momentumRadius k : ℂ) * (radiusProduct k : ℂ)) *
        f (σ 1) sc * f (σ 2) sc) := by
  have hr : momentumRadius (k ∘ σ) = momentumRadius k := Equiv.sum_comp σ (fun j => ‖k j‖)
  have hd : radiusProduct (k ∘ σ) = radiusProduct k := Equiv.prod_comp σ (fun j => ‖k j‖)
  rw [hd, matterSymbol_apply]
  simp only [matterCoefficient, hr, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_div]
  let s := (momentumRadius k : ℂ)
  let d := (radiusProduct k : ℂ)
  by_cases hd₀ : d = 0
  · change (radiusProduct k : ℂ) = 0 at hd₀
    simp [hd₀]
  have hs₀ : s ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr (momentumRadius_pos _).ne'
    intro j hj
    apply hd₀
    dsimp only [d, radiusProduct]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), Complex.ofReal_zero]
  unfold movingOrderedWaitMatterContraction tensorEntries
  change (‖k 2‖ : ℂ) * symbolPrefactor c * (s / d) *
    (1 / 2 * ∑ i, ∑ j, (((k (σ 1) i : ℂ) / s) * ((k (σ 2) j : ℂ) / s)) *
      (f (σ 0) (tt i j) * f (σ 1) sc * f (σ 2) sc)) =
    symbolPrefactor c *
      ((‖k 2‖ : ℂ) * (∑ j, (∑ i, (k (σ 1) i : ℂ) * f (σ 0) (tt i j)) * (k (σ 2) j : ℂ)) /
        (2 * s * d) * f (σ 1) sc * f (σ 2) sc)
  simp only [Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
    field_simp [hs₀, hd₀]

/-- Each rotated assignment is the literal matter term of the cubic in
that ordering, with the common Fourier prefactor kept explicit. -/
theorem movingOrderedWait_matterFourierAt_original (c : Constants) (t : Fin 3)
    (q ν : Space3) (m : ℝ) (f : Fin 3 → Fibre) :
    let k : Shell 3 := ![q, m • ν, -(q + m • ν)]
    let σ := Equiv.addRight t
    (‖k 2‖ : ℂ) * symbolPrefactor c *
      ((momentumRadius (k ∘ σ) / radiusProduct (k ∘ σ) : ℝ) : ℂ) *
      matterSymbol (k ∘ σ) (f ∘ σ) =
        symbolPrefactor c * movingOrderedWaitMatterFourierAt t q ν m f := by
  intro k σ
  have hσ : σ 0 = t := zero_add t
  simpa only [hσ, movingOrderedWaitMatterFourierAt] using matterFourier_permuted c k σ f

/-- For a high tensor slot the differentiated matter coefficient is
uniformly small. Scalar radii cancel in the cubic, and the output radius
cancels the tensor denominator when the second high leg is tensorial. -/
theorem movingOrderedWait_matterFourier_highTensor (q ν : Space3) (f : Fin 3 → Fibre)
    {m : ℝ} (hν : ‖ν‖ = 1) (hm : 0 < m) (t : Fin 3) (ht : t ≠ 0) :
    ‖movingOrderedWaitMatterFourierAt t q ν m f‖ ≤ 9 * (∏ j, ‖f j‖) / (2*m) := by
  let k : Shell 3 := ![q, m • ν, -(q + m • ν)]
  let σ := Equiv.addRight t
  let a := k (σ 1)
  let b := k (σ 2)
  let r := momentumRadius k
  let d := radiusProduct k
  have hσ : σ 0 = t := zero_add t
  have hprod : ‖k t‖ * ‖a‖ * ‖b‖ = d := by
    calc
      _ = ∏ j : Fin 3, ‖k (σ j)‖ := by rw [Fin.prod_univ_three, hσ]
      _ = _ := Equiv.prod_comp σ (fun j => ‖k j‖)
  have hscale : ‖k 1‖ = m := by simp [k, norm_smul, abs_of_pos hm, hν]
  have hr : m ≤ r := by
    rw [← hscale]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ 1)
  have hOut : ‖k 2‖ ≤ r :=
    Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ 2)
  have hRat : ‖k 2‖ * m ≤ r * ‖k t‖ := by
    fin_cases t
    · exact (ht rfl).elim
    · change ‖k 2‖ * m ≤ r * ‖k 1‖
      rw [hscale]; exact mul_le_mul_of_nonneg_right hOut hm.le
    · rw [mul_comm ‖k 2‖ m]; exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have hFs : ‖f t‖ * ‖f (σ 1)‖ * ‖f (σ 2)‖ = ∏ j, ‖f j‖ := by
    calc
      _ = ∏ j : Fin 3, ‖f (σ j)‖ := by rw [Fin.prod_univ_three, hσ]
      _ = _ := Equiv.prod_comp σ (fun j => ‖f j‖)
  have hT : (∑ i, ∑ j, ‖tensorEntries (f t) i j‖) ≤ 9 * ‖f t‖ := by
    calc
      _ ≤ ∑ _i : Axis, ∑ _j : Axis, ‖f t‖ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_le_pi_norm (f t) (tt i j)
      _ = _ := by simp [Axis]; ring
  have hD₀ : 0 ≤ d := Finset.prod_nonneg fun j _ => norm_nonneg (k j)
  have hR₀ : 0 ≤ r := hm.le.trans hr
  change ‖(‖k 2‖ : ℂ) * movingOrderedWaitMatterContraction (tensorEntries (f t)) a b /
    (2 * (r : ℂ) * (d : ℂ)) * f (σ 1) sc * f (σ 2) sc‖ ≤ _
  by_cases hd : d = 0
  · simp [hd]
    positivity
  have hr' : 0 < r := hm.trans_le hr
  have hDen : 0 < 2 * r * d := mul_pos (mul_pos (by norm_num) hr') (lt_of_le_of_ne hD₀ (Ne.symm hd))
  have hC := (matterFourier_contraction_ab (tensorEntries (f t)) a b).trans
    (mul_le_mul_of_nonneg_left hT (by positivity))
  simp only [norm_mul, norm_div, Complex.norm_real, norm_norm,
    Real.norm_of_nonneg hR₀, Real.norm_of_nonneg hD₀, Complex.norm_ofNat]
  calc
    _ ≤ ‖k 2‖ * (‖a‖ * ‖b‖ * (9 * ‖f t‖)) / (2*r*d) * ‖f (σ 1)‖ * ‖f (σ 2)‖ := by
      exact mul_le_mul
        (mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC (norm_nonneg _)) hDen.le)
          (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity))
        (norm_le_pi_norm _ _) (norm_nonneg _) (by positivity)
    _ = (‖k 2‖ / (2*r*‖k t‖)) * (9 * ∏ j, ‖f j‖) := by
      rw [← hFs, ← hprod]
      have ht0 : ‖k t‖ ≠ 0 := fun h => hd (by rw [← hprod, h, zero_mul, zero_mul])
      have ha0 : ‖a‖ ≠ 0 := fun h => hd (by rw [← hprod, h, mul_zero, zero_mul])
      have hb0 : ‖b‖ ≠ 0 := fun h => hd (by rw [← hprod, h, mul_zero])
      field_simp [ht0, ha0, hb0, (hm.trans_le hr).ne']
    _ ≤ _ := by
      have ht0 : 0 < ‖k t‖ := by
        by_contra! ht0
        exact hd (by rw [← hprod, le_antisymm ht0 (norm_nonneg _), zero_mul, zero_mul])
      have hR : ‖k 2‖ / (2*r*‖k t‖) ≤ 1 / (2*m) := by
        apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) hr') ht0) (mul_pos (by norm_num) hm)).2
        nlinarith only [hRat]
      calc
        _ ≤ (1 / (2*m)) * (9 * ∏ j, ‖f j‖) :=
          mul_le_mul_of_nonneg_right hR (by positivity)
        _ = _ := by ring

/-- The tensor in the background is the unique surviving matter
assignment. Its two scalar fibre coordinates remain in the readback. -/
theorem movingOrderedWait_matterFourierAt_zero (q ν : Space3) (m : ℝ) (f : Fin 3 → Fibre) :
    movingOrderedWaitMatterFourierAt 0 q ν m f =
      movingOrderedWaitLowTensorFourier (tensorEntries (f 0)) q ν m * f 1 sc * f 2 sc := by
  have h (i : Fin 3) : Equiv.addRight (0 : Fin 3) i = i := add_zero _
  simp only [movingOrderedWaitMatterFourierAt, movingOrderedWaitLowTensorFourier,
    h, radiusProduct, momentumRadius, Fin.sum_univ_three, Fin.prod_univ_three,
    Complex.ofReal_add, Complex.ofReal_mul]
  rfl

private theorem matterFourierAt_aemeasurable (y : Amp) (hy : Amplitude y)
    (t : Fin 3) (ν : Space3) (U V : Fibre) (m : ℝ) :
    AEMeasurable (fun q : Space3 => movingOrderedWaitMatterFourierAt t q ν m ![y q, U, V]) volume := by
  let k (q : Space3) : Shell 3 := ![q, m • ν, -(q + m • ν)]
  let f (q : Space3) : Fin 3 → Fibre := ![y q, U, V]
  let σ := Equiv.addRight t
  have hf (j : Fin 3) (i : Component) : AEMeasurable (fun q => f q j i) volume := by
    fin_cases j
    · exact (hy.1 i).aemeasurable
    · exact aemeasurable_const
    · exact aemeasurable_const
  have hk (j : Fin 3) : AEMeasurable (fun q => k q j) volume := by
    fin_cases j
    · exact aemeasurable_id
    · exact aemeasurable_const
    · exact ((measurable_id.add_const (m • ν)).neg).aemeasurable
  have hK (j : Fin 3) (i : Axis) : AEMeasurable (fun q => (k q j i : ℂ)) volume :=
    (measurable_spatial_component i |>.comp_aemeasurable (hk j)).complex_ofReal
  have hR : AEMeasurable (fun q => (momentumRadius (k q) : ℂ)) volume :=
    (measurable_momentumRadius.comp_aemeasurable (AEMeasurable.of_eval hk)).complex_ofReal
  have hD : AEMeasurable (fun q => (radiusProduct (k q) : ℂ)) volume := by
    unfold radiusProduct
    exact (Finset.aemeasurable_fun_prod _ fun j _ => (hk j).norm).complex_ofReal
  have hC : AEMeasurable (fun q => movingOrderedWaitMatterContraction (tensorEntries (f q t))
      (k q (σ 1)) (k q (σ 2))) volume := by
    unfold movingOrderedWaitMatterContraction
    exact Finset.aemeasurable_fun_sum _ fun j _ =>
      (Finset.aemeasurable_fun_sum _ fun i _ => (hK (σ 1) i).mul (hf t (tt i j))).mul (hK (σ 2) j)
  have h₂ : AEMeasurable (fun _ : Space3 => (2 : ℂ)) volume := aemeasurable_const
  exact (((hk 2).norm.complex_ofReal.mul hC).div ((h₂.mul hR).mul hD)
    |>.mul (hf (σ 1) sc)).mul (hf (σ 2) sc)

/-- Both discarded high-tensor assignments remain inverse-frequency
errors in the full Fourier integral at every spatial point. -/
theorem movingOrderedWait_matterFourier_highTensor_integral :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Amp) (_hy : SmoothEnergy y)
      (ν x : Space3) (U V : Fibre) {m : ℝ} (_hν : ‖ν‖ = 1) (_hm : 0 < m)
      (t : Fin 3) (_ht : t ≠ 0),
      let A (q : Space3) := cis ⟪q,x⟫_ℝ * movingOrderedWaitMatterFourierAt t q ν m ![y q, U, V]
      Integrable A volume ∧ ‖∫ q, A q‖ ≤ C * xNorm 2 y * ‖U‖ * ‖V‖ / m := by
  let C := (9/2 : ℝ) * Fintype.card Component * Real.sqrt (∫ q : Space3, (momentumDecay q)^2)
  refine ⟨C, by positivity, ?_⟩
  intro y hy ν x U V m hν hm t ht A
  have hz : xWeight 0 y = y := by funext q; simp [xWeight, weightedAmp]
  have hY : Amplitude y := by simpa only [X, hz] using hy 0
  have hPhase : Continuous (fun q : Space3 => cis ⟪q,x⟫_ℝ) := by unfold cis; fun_prop
  have hA : AEStronglyMeasurable A volume :=
    (hPhase.measurable.aemeasurable.mul (matterFourierAt_aemeasurable y hY t ν U V m)).aestronglyMeasurable
  let Y (q : Space3) := ∑ i : Component, ‖y q i‖
  have hnormY (q : Space3) : ‖y q‖ ≤ Y q :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      Finset.single_le_sum (fun j _ => norm_nonneg (y q j)) (Finset.mem_univ i)
  have hOne : MemLp (fun q : Space3 => (1 : ℝ) * momentumDecay q) 2 volume := by
    simpa only [one_mul] using momentumDecay_memLp
  obtain ⟨hYI, hYPrice⟩ := principalFourier_weighted_norm (hy 2) id hOne (fun _ => zero_le_one)
  simp only [id_eq, one_mul] at hYI hYPrice
  have hBoundq (q : Space3) : ‖A q‖ ≤ (9/2 : ℝ) * Y q * ‖U‖ * ‖V‖ / m := by
    unfold A
    have hcis : ‖cis ⟪q,x⟫_ℝ‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    rw [norm_mul, hcis, one_mul]
    refine (movingOrderedWait_matterFourier_highTensor q ν ![y q, U, V] hν hm t ht).trans ?_
    rw [Fin.prod_univ_three]
    change 9 * (‖y q‖ * ‖U‖ * ‖V‖) / (2*m) ≤ _
    calc
      _ ≤ 9 * (Y q * ‖U‖ * ‖V‖) / (2*m) := by gcongr; exact hnormY q
      _ = _ := by ring
  have hMajorant : Integrable (fun q => (9/2 : ℝ) * Y q * ‖U‖ * ‖V‖ / m) volume :=
    (((hYI.const_mul _).mul_const _).mul_const _).div_const _
  have hAi := hMajorant.mono' hA (ae_of_all _ hBoundq)
  refine ⟨hAi, (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono_ae hAi.norm hMajorant (ae_of_all _ hBoundq)).trans ?_
  rw [integral_div, integral_mul_const, integral_mul_const, integral_const_mul]
  dsimp only [C]
  calc
    _ ≤ (9/2 : ℝ) * (Fintype.card Component * Real.sqrt (∫ q : Space3, (momentumDecay q)^2) *
      xNorm 2 y) * ‖U‖ * ‖V‖ / m := by gcongr
    _ = _ := by ring

end QG.Scalar.Fields
