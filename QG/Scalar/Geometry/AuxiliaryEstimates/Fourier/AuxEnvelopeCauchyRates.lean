import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxEnvelopeAnalyticRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationarySeed
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialRates

/-! Fixed-scale all-order envelope norms for the original analytic Cauchy rates. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal NNReal ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private analyticMode_retains_series from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialStationarySeed
open private initialCauchyValuePrice initialCauchyValuePrice_tendsto from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyRateFamily
open private coefficientTimesRate coefficientTimesRate_measurable coefficientTimesRate_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyCoefficientBudget

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

private theorem finiteAnalyticMode_retains_series {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Nonempty σ]
    (s : ℕ) (g : σ → (ι → ℝ) → ℝ) (h : ∀ j, AnalyticAt ℝ (g j) 0) :
    ∃ P : σ → FormalMultilinearSeries ℝ (ι → ℝ) ℝ, ∃ r : ℝ≥0, 0 < r ∧
      (∀ j, (r : ℝ≥0∞) < (P j).radius) ∧ ∃ K : ℝ≥0∞, K < ⊤ ∧
      ∀ j, ModeSubstitutionAt s (g j) r K (coordinateTaylorCoefficient (P j)) := by
  classical
  choose P r hr hR K hK ha using fun j => analyticMode_retains_series s (h j)
  let u : Finset σ := Finset.univ
  have hu : u.Nonempty := Finset.univ_nonempty
  let r' := u.inf' hu r
  let K' := u.sup' hu K
  refine ⟨P, r', (Finset.lt_inf'_iff _).2 (fun j _ => hr j), ?_, K',
    (Finset.sup'_lt_iff _).2 (fun j _ => hK j), ?_⟩
  · intro j
    exact (ENNReal.coe_le_coe.mpr (Finset.inf'_le r (Finset.mem_univ j))).trans_lt (hR j)
  · intro j
    exact modeSubstitution_mono (ha j) (Finset.inf'_le _ (Finset.mem_univ j))
      (Finset.le_sup' _ (Finset.mem_univ j))

private theorem analyticCauchyCoefficient_rate_explicit {s : ℕ} {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → ℝ} {r : ℝ≥0} {K a} (h : ModeSubstitutionAt s g r K a)
    (hK : K < ⊤) {F : ι → ModeDensity} {w : ModeDensity} {b : ℝ≥0∞}
    (hF : ∀ i l, Measurable (F i l)) (hW : ∀ l, Measurable (w l))
    (hV : ∀ i, modeSourceNorm s 1 (F i) ≤ b) (hb : b < ⊤)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * b ≤ (r : ℝ≥0∞))
    (hTaylor : normalizedProductConstant s * ((Fintype.card ι : ℝ≥0∞) * b) ≤ (r : ℝ≥0∞))
    (hW₁ : modeSourceNorm s 1 w < ⊤) :
    let v := coefficientTimesRate (g 0) (modeTaylorSeries a F) w
    (∀ l, Measurable (v l)) ∧
      (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 →
        modeSourceNorm s p v ≤
          (‖(g 0 : ℂ)‖ₑ + normalizedProductConstant s * (K * b)) * modeSourceNorm s p w) ∧
      ∀ (Q t : ℝ) (x : Space3) (z : ι → ℝ), (∀ i, evalMode Q (F i) t x = (z i : ℂ)) →
        evalMode Q v t x = (g z : ℂ) * evalMode Q w t x := by
  obtain ⟨hf, hfn, ht⟩ := h.1 F b hF hV hb hEval hTaylor
  let f := modeTaylorSeries a F
  have hff : modeSourceNorm s 1 f < ⊤ := hfn.trans_lt (ENNReal.mul_lt_top hK hb)
  let v := coefficientTimesRate (g 0) f w
  refine ⟨coefficientTimesRate_measurable _ hf hW, fun p hp => ?_, ?_⟩
  · refine (coefficientTimesRate_bound (g 0) hf hW hp).trans ?_
    gcongr
  · intro Q t x z hz
    let L : ModeDensity := fun l x => (g 0 : ℂ) * w l x
    let R := normalizedModeProduct f w
    have hL (l : ℤ) : Measurable (L l) := measurable_const.mul (hW l)
    have hLf : modeSourceNorm s 1 L < ⊤ := by
      rw [show L = _ from rfl, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top hW₁
    have hR := normalizedModeProduct_measurable hf hW
    have hRf : modeSourceNorm s 1 R < ⊤ :=
      (normalizedModeProduct_L1 hf hW).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
          (ENNReal.mul_lt_top hff hW₁))
    have hAdd : evalMode Q v t x = evalMode Q L t x + evalMode Q R t x := by
      let F' : Fin 2 → ModeDensity := ![L, R]
      have hm (i : Fin 2) (l : ℤ) : AEStronglyMeasurable (F' i l) volume := by
        fin_cases i
        · exact (hL l).aestronglyMeasurable
        · exact (hR l).aestronglyMeasurable
      have hcost (i : Fin 2) : modeSourceNorm s 1 (F' i) < ⊤ := by
        fin_cases i
        · exact hLf
        · exact hRf
      simpa only [F', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v,
        coefficientTimesRate, L, R] using evalMode_sum F' Q t x hm hcost
    rw [hAdd, show L = _ from rfl, evalMode_const_mul,
      normalizedModeProduct_eval Q t x (fun l => (hf l).aestronglyMeasurable)
        (fun l => (hW l).aestronglyMeasurable) hff hW₁, ← add_mul, ht Q t x z hz]

theorem eventually_initialCarrier_envelopeRateFamily {κ : Type*} [Fintype κ] [Nonempty κ]
    (g : κ → RateIndex → (ValueIndex → ℝ) → ℝ)
    (hg : ∀ k j, AnalyticAt ℝ (g k j) 0) (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 45 x (z j)) →
      ∀ k, ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧
        (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 → modeSourceNorm 45 p v ≤ ((∑ j, ‖(g k j 0 : ℂ)‖ₑ) + C *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
            affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2))) *
          (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
            affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))) ∧
        (∀ m, modeSourceNorm m 2 v < ⊤) ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            evalMode Q v t x = ((∑ j, g k j (densityValueOffset (baseDensityValues c y a x)) *
              (baseDensityRates c y a x).entry j : ℝ) : ℂ) := by
  let G (p : κ × RateIndex) := g p.1 p.2
  obtain ⟨P, r, hr, hRad, K, hK, hA⟩ := finiteAnalyticMode_retains_series (ι := ValueIndex) (σ := κ × RateIndex) 45 G
    (fun p => hg p.1 p.2)
  let b := initialCauchyValuePrice c B L
  have hb := initialCauchyValuePrice_tendsto c B L
  have hN : normalizedProductConstant 45 < ⊤ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  have hEvalLim : Tendsto (fun S => ‖(auxFourierNormalization : ℂ)‖ₑ * b S) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb
      (Or.inr (show ‖(auxFourierNormalization : ℂ)‖ₑ < ⊤ from enorm_lt_top).ne)
  have hTaylorLim : Tendsto (fun S => normalizedProductConstant 45 *
      ((Fintype.card ValueIndex : ℝ≥0∞) * b S)) atTop (𝓝 0) := by
    have hTop : normalizedProductConstant 45 * (Fintype.card ValueIndex : ℝ≥0∞) < ⊤ :=
      ENNReal.mul_lt_top hN (by simp)
    simpa only [mul_zero, mul_assoc] using ENNReal.Tendsto.const_mul hb (Or.inr hTop.ne)
  let D := normalizedProductConstant 45 * K
  let C := (Fintype.card RateIndex : ℝ≥0∞) * D
  have hD : D < ⊤ := ENNReal.mul_lt_top hN hK
  have hCfinite : C < ⊤ := ENNReal.mul_lt_top (by simp) hD
  refine ⟨C, hCfinite, ?_⟩
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  filter_upwards [hEvalLim.eventually_lt_const hr', hTaylorLim.eventually_lt_const hr'] with S hE hT
  intro Q u hu z hz hprice hOrbit k
  let F := affineCarrierValues 45 (carrierFreeValues c u) z
  let W := affineCarrierRates 45 (carrierFreeRates c Q u) z
  let M := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
    affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)
  have hM : M < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hbS : b S < ⊤ := ENNReal.add_lt_top.mpr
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
  obtain ⟨hmH,hmW₁,hmW₂⟩ := carrierFree_sourceMoments c hu.2 Q 45
  have hFreeValue (i : ValueIndex) : HasSmoothEnvelopeOrbit 45 1 (carrierFreeValues c u i) :=
    sourceEnvelopeTranslation_exists (carrierFreeValues_measurable c u i)
      ((hFreeV i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top)) (hmH i)
  have hFreeRate (i : RateIndex) : HasSmoothRateEnvelopeOrbit 45 (carrierFreeRates c Q u i) :=
    contDiff_rateEnvelopeTranslation (carrierFreeRates_measurable c Q u i)
      ((hFree₁ i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top))
      ((hFree₂ i).trans_lt (ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top)) (hmW₁ i) (hmW₂ i)
  obtain ⟨hFO,hWO⟩ := affineSources_haveSmoothEnvelopeOrbits hFreeValue hFreeRate hOrbit
  let v (j : RateIndex) := coefficientTimesRate (G (k,j) 0)
    (modeTaylorSeries (coordinateTaylorCoefficient (P (k,j))) F) (W j)
  have hPart (j : RateIndex) := analyticCauchyCoefficient_rate_explicit (hA (k,j)) hK hF (hW j)
    hV hbS hE.le hT.le ((hR j (Or.inl rfl)).trans_lt hM)
  have hv (j : RateIndex) (l : ℤ) : Measurable (v j l) := (hPart j).1 l
  have hNorm (j : RateIndex) := (hPart j).2.1
  have hread (j : RateIndex) := (hPart j).2.2
  have hHigh (j : RateIndex) (m : ℕ) : modeSourceNorm m 2 (v j) < ⊤ :=
    modeSourceNorm_two_of_smoothRateEnvelopeOrbit (hv j)
      (coefficientTimesRate_hasSmoothEnvelopeOrbit _
        (modeTaylorSeries_hasSmoothEnvelopeOrbit (P (k,j)) hr (hRad (k,j)) hF hFO hbS hV hT)
        (hWO j)) m
  let d (j : RateIndex) := ‖(g k j 0 : ℂ)‖ₑ + D * b S
  have hd (j : RateIndex) : d j < ⊤ :=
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
    fun m => (modeSourceNorm_sum_le Finset.univ m (by norm_num) v).trans_lt
      (ENNReal.sum_lt_top.mpr fun j _ => hHigh j m), ?_⟩
  intro t y hy hyread x
  obtain ⟨htV, htW⟩ := evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t hy hyread x
  dsimp only
  rw [show V = _ from rfl, evalMode_sum v Q t x (fun j l => (hv j l).aestronglyMeasurable)
    (fun j => (hCost j (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top (hd j) hM))]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    evalMode Q (v j) t x = _ := hread j Q t x _ htV
    _ = _ := by rw [htW]

open private scalarTimeRateCoeff analyticAt_scalarTimeRateCoeff scalarTimeRateCoeff_sum from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderInitialRates

private theorem initialCauchyValuePrice_lt_top (c : Constants) (B L S : ℝ) :
    initialCauchyValuePrice c B L S < ⊤ :=
  ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩

/-- The time rates on the original graph inherit all ordinary Fourier L²
prices through uniqueness of their Fourier readout. -/
theorem eventually_carrierReducedVelocity_with_envelopeMoments (c : Constants) (B L : ℝ) :
    ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ContDiff ℝ (∞ : ℕ∞ω) (fun x j => envelopeTranslateModeGraph 45 x (z j)) →
      ∀ (G : ReducedRate → ModeDensity),
        (∀ j l, Measurable (G (0,j) l)) →
        (∀ j, modeSourceNorm 45 1 (G (0,j)) < ⊤) →
        (∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            let H := baseDensityValues c y a x
            let D := baseDensityRates c y a x
            (∀ i j, evalMode Q (G (0, .inl (i,j))) t x =
              (harmonicCauchyJet (liftMetric c y a x)⁻¹ (rawMetricCauchyJet c H D) 0 i j : ℂ)) ∧
            evalMode Q (G (0,.inr ())) t x = (scalarGradient c y a x 0 : ℂ)) →
        ∀ j m, modeSourceNorm m 2 (G (0,j)) < ⊤ := by
  let g (j : ReducedComponent) : RateIndex → (ValueIndex → ℝ) → ℝ :=
    j.elim (fun ij => metricCauchyCoefficient c (0,ij.1,ij.2)) (fun _ => scalarTimeRateCoeff)
  have hg (i : ReducedComponent) (j : RateIndex) : AnalyticAt ℝ (g i j) 0 := by
    rcases i with ⟨a,b⟩ | ⟨⟩
    · exact analyticAt_metricCauchyCoefficient c _ j
    · exact analyticAt_scalarTimeRateCoeff j
  obtain ⟨C, hC, h⟩ := eventually_initialCarrier_envelopeRateFamily g hg c B L
  refine h.mono fun S hS Q u hu z hz hzPrice hOrbit G hG hGN hGR j m => ?_
  obtain ⟨v, hm, hn, hM, hRead⟩ := hS Q u hu z hz hzPrice hOrbit j
  have hVfinite : modeSourceNorm 45 1 v < ⊤ :=
    (hn 1 (Or.inl rfl)).trans_lt (ENNReal.mul_lt_top
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.sum_lt_top.mpr (fun _ _ => enorm_lt_top),
          ENNReal.mul_lt_top hC (initialCauchyValuePrice_lt_top c B L S)⟩)
      (initialRateBudget_lt_top c B L S))
  have hEq : ∀ l, v l =ᵐ[volume] G (0,j) l := by
    apply evalMode_injective_ae Q hm (hG j) hVfinite (hGN j)
    intro t x
    obtain ⟨label, hy, ht⟩ := CarrierLabels.carrierEnergy c hu t
    have he := hRead t (energyData c label) hy ht x
    obtain ⟨hMetric, hScalar⟩ := hGR t (energyData c label) hy ht x
    rcases j with ⟨i,j⟩ | ⟨⟩
    · rw [hMetric i j, he]
      simp only [g, Sum.elim_inl, metricCauchyCoefficient_sum]
      rfl
    · rw [hScalar, he]
      simp only [g, Sum.elim_inr, scalarTimeRateCoeff_sum]
  exact (modeSourceNorm_congr_ae (s := m) (p := 2) hEq) ▸ hM m

end QG.Scalar.Geometry.AuxiliaryPrice
