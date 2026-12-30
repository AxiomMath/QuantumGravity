import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyCoefficientBudget

/-! Uniform Fourier prices for finite families of Cauchy rates with
analytic coefficients in the initial values. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

set_option maxRecDepth 2048

private def initialCauchyValuePrice (c : Constants) (B L S : ℝ) : ℝ≥0∞ :=
  freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)

private theorem initialCauchyValuePrice_tendsto (c : Constants) (B L : ℝ) :
    Tendsto (initialCauchyValuePrice c B L) atTop (𝓝 0) := by
  have hlim (d : ℝ) : Tendsto (fun S => ENNReal.ofReal (d * weakScale S ^ 2)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((weakScale_tendsto_zero.pow 2).const_mul d)
    simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      ENNReal.ofReal_zero] using h
  change Tendsto (fun S => freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)) atTop (𝓝 0)
  simpa only [mul_zero, add_zero] using
    (ENNReal.Tendsto.const_mul (hlim B) (Or.inr (freeCarrierConstant_lt_top c).ne)).add
      (ENNReal.Tendsto.const_mul (hlim L) (Or.inr affineValueConstant_lt_top.ne))

/-- The variation of the analytic coefficient gains the full
configuration price in the first-rate estimate. -/
private theorem eventually_initialCarrier_cauchyRateCore {κ : Type*} [Fintype κ] [Nonempty κ]
    (g : κ → RateIndex → (ValueIndex → ℝ) → ℝ)
    (hg : ∀ k j, AnalyticAt ℝ (g k j) 0) (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ k, ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧
        (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 → modeSourceNorm 45 p v ≤ ((∑ j, ‖(g k j 0 : ℂ)‖ₑ) + C *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
            affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))) *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
            affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        MemLp (cylinderWeightedMode 22 v) 2 phaseFrequencyMeasure ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            evalMode Q v t x = ((∑ j, g k j (densityValueOffset (baseDensityValues c y a x)) *
              (baseDensityRates c y a x).entry j : ℝ) : ℂ) := by
  let G (p : κ × RateIndex) := g p.1 p.2
  obtain ⟨r, hr, K, hK, A, hA⟩ := finiteAnalyticMode_substitution 45 G (fun p => hg p.1 p.2)
  let b := initialCauchyValuePrice c B L
  have hb := initialCauchyValuePrice_tendsto c B L
  have hN : normalizedProductConstant 45 < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hEvalLim : Tendsto (fun S => ‖(auxFourierNormalization : ℂ)‖ₑ * b S) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb
      (Or.inr (show ‖(auxFourierNormalization : ℂ)‖ₑ < ∞ from enorm_lt_top).ne)
  have hTaylorLim : Tendsto (fun S => normalizedProductConstant 45 *
      ((Fintype.card ValueIndex : ℝ≥0∞) * b S)) atTop (𝓝 0) := by
    have hTop : normalizedProductConstant 45 * (Fintype.card ValueIndex : ℝ≥0∞) < ∞ :=
      ENNReal.mul_lt_top hN (by simp)
    simpa only [mul_zero, mul_assoc] using ENNReal.Tendsto.const_mul hb (Or.inr hTop.ne)
  let D := normalizedProductConstant 45 * K
  let C := (Fintype.card RateIndex : ℝ≥0∞) * D
  have hD : D < ∞ := ENNReal.mul_lt_top hN hK
  have hCfinite : C < ∞ := ENNReal.mul_lt_top (by simp) hD
  refine ⟨C, hCfinite, ?_⟩
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  filter_upwards [hEvalLim.eventually_lt_const hr', hTaylorLim.eventually_lt_const hr'] with S hE hT
  intro Q u hu z hz hprice k
  let F := affineCarrierValues 45 (carrierFreeValues c u) z
  let W := affineCarrierRates 45 (carrierFreeRates c Q u) z
  let M := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
    affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)
  have hM : M < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hbS : b S < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hF := affineCarrierValues_measurable (s := 45) (carrierFreeValues_measurable c u) z
  have hW := affineCarrierRates_measurable (s := 45) (carrierFreeRates_measurable c Q u) z
  have hzE : ‖z‖ₑ ≤ ENNReal.ofReal (L * weakScale S ^ 2) := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hprice
  obtain ⟨hFreeV, hFree₁, hFree₂⟩ := CarrierInput_freeBudgets (s := 45) le_rfl c hu
  have hV (i : ValueIndex) : modeSourceNorm 45 1 (F i) ≤ b S :=
    (affineCarrierValues_bound z i).trans (add_le_add (hFreeV i) (mul_le_mul_right hzE _))
  have hR (j : RateIndex) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : modeSourceNorm 45 p (W j) ≤ M := by
    refine (affineCarrierRates_bound z j hp).trans (add_le_add ?_ (mul_le_mul_right hzE _))
    rcases hp with rfl | rfl
    · exact hFree₁ j
    · exact hFree₂ j
  have hPart (j : RateIndex) :=
    analyticCauchyCoefficient_rate (hA (k, j)) hK hF (hW j) hV hbS
      hE.le hT.le ((hR j (Or.inl rfl)).trans_lt hM)
  choose v hv hNorm hread using hPart
  let d (j : RateIndex) := ‖(g k j 0 : ℂ)‖ₑ + D * b S
  have hd (j : RateIndex) : d j < ∞ :=
    ENNReal.add_lt_top.mpr ⟨enorm_lt_top, ENNReal.mul_lt_top hD hbS⟩
  have hCost (j : RateIndex) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
      modeSourceNorm 45 p (v j) ≤ d j * M := by
    have h := hNorm j p hp
    rw [← mul_assoc] at h
    exact h.trans (mul_le_mul_right (hR j hp) _)
  let V : ModeDensity := ∑ j, v j
  have hVmeas (l : ℤ) : Measurable (V l) := by
    have he : V l = fun x => ∑ j, v j l x := by
      funext x
      simp only [V, Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun j _ => hv j l
  have hVcost (p : ℝ≥0∞) (hp : p = 1 ∨ p = 2) : modeSourceNorm 45 p V ≤ (∑ j, d j) * M := by
    have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    refine (modeSourceNorm_sum_le Finset.univ 45 hp' _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hCost j hp
  have hdSum : (∑ j, d j) = (∑ j, ‖(g k j 0 : ℂ)‖ₑ) + C * b S := by
    simp only [d, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C, mul_assoc]
  refine ⟨V, hVmeas, fun p hp => (hVcost p hp).trans_eq (by rw [hdSum]; rfl),
    cylinderL2_of_modeSourceNorm_two 22 hVmeas
      ((modeSourceNorm_order_mono (by decide : 44 ≤ 45) 2 V).trans_lt
        ((hVcost 2 (Or.inr rfl)).trans_lt (ENNReal.mul_lt_top (ENNReal.sum_lt_top.mpr fun j _ => hd j) hM))), ?_⟩
  intro t y hy hyread x
  obtain ⟨htV, htW⟩ := evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t hy hyread x
  dsimp only
  rw [show V = _ from rfl, evalMode_sum v Q t x (fun j l => (hv j l).aestronglyMeasurable)
    (fun j => (hCost j (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top (hd j) hM))]
  simp only [G, hread _ Q t x _ htV, htW, Complex.ofReal_mul, Complex.ofReal_sum]

/-- Every output of a finite analytic coefficient family has a Fourier
density with the same order-45 rate price, up to a fixed constant. The
cylindrical measure is counting times Lebesgue and the even weight at 44
follows from this price. -/
theorem eventually_initialCarrier_cauchyRateFamily {κ : Type*} [Fintype κ] [Nonempty κ]
    (g : κ → RateIndex → (ValueIndex → ℝ) → ℝ)
    (hg : ∀ k j, AnalyticAt ℝ (g k j) 0) (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ k, ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧
        (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 → modeSourceNorm 45 p v ≤ C *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
            affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        MemLp (cylinderWeightedMode 22 v) 2 phaseFrequencyMeasure ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            evalMode Q v t x = ((∑ j, g k j (densityValueOffset (baseDensityValues c y a x)) *
              (baseDensityRates c y a x).entry j : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := eventually_initialCarrier_cauchyRateCore g hg c B L
  let D := ∑ k : κ, ∑ j, ‖(g k j 0 : ℂ)‖ₑ
  have hD : D < ∞ := ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top
  refine ⟨D + C, ENNReal.add_lt_top.mpr ⟨hD, hC⟩, ?_⟩
  filter_upwards [h, (initialCauchyValuePrice_tendsto c B L).eventually_lt_const
    (show (0 : ℝ≥0∞) < 1 by simp)] with S hS hb
  intro Q u hu z hz hPrice k
  obtain ⟨v, hm, hNorm, hSob, hRead⟩ := hS Q u hu z hz hPrice k
  refine ⟨v, hm, fun p hp => (hNorm p hp).trans ?_, hSob, hRead⟩
  have hd : (∑ j, ‖(g k j 0 : ℂ)‖ₑ) ≤ D :=
    Finset.single_le_sum (f := fun k : κ => ∑ j, ‖(g k j 0 : ℂ)‖ₑ)
      (fun _ _ => bot_le) (Finset.mem_univ k)
  have hb' : C * initialCauchyValuePrice c B L S ≤ C := mul_le_of_le_one_right' hb.le
  exact mul_le_mul_left (add_le_add hd hb') _

/-- An analytic coefficient that vanishes at the flat metric gains the
full configuration price in the first-rate estimate. The configuration
and rate densities are the same affine densities used in stationarity. -/
theorem eventually_initialCarrier_cauchyRateCorrection {κ : Type*} [Fintype κ] [Nonempty κ]
    (g : κ → RateIndex → (ValueIndex → ℝ) → ℝ)
    (hg : ∀ k j, AnalyticAt ℝ (g k j) 0) (hg₀ : ∀ k j, g k j 0 = 0) (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ k, ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧
        (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 → modeSourceNorm 45 p v ≤ C *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
            affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)) *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
            affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        MemLp (cylinderWeightedMode 22 v) 2 phaseFrequencyMeasure ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            evalMode Q v t x = ((∑ j, g k j (densityValueOffset (baseDensityValues c y a x)) *
              (baseDensityRates c y a x).entry j : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := eventually_initialCarrier_cauchyRateCore g hg c B L
  refine ⟨C, hC, h.mono fun S hS Q u hu z hz hzPrice k => ?_⟩
  obtain ⟨v, hm, hNorm, hSob, hRead⟩ := hS Q u hu z hz hzPrice k
  refine ⟨v, hm, fun p hp => ?_, hSob, hRead⟩
  simpa only [hg₀, Complex.ofReal_zero, enorm_zero, Finset.sum_const_zero, zero_add] using hNorm p hp

end QG.Scalar.Geometry.AuxiliaryPrice
