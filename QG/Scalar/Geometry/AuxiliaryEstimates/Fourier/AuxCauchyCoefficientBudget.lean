import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFiniteSlabSourceBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualBounds
import QG.Canonical.Gradient
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialWeakFlux

/-! Fourier multiplication by analytic Cauchy coefficients, with the
flat constant kept outside the value density. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private def coefficientTimesRate (g₀ : ℝ) (f w : ModeDensity) : ModeDensity :=
  (fun l x => (g₀ : ℂ) * w l x) + normalizedModeProduct f w

private theorem coefficientTimesRate_measurable (g₀ : ℝ) {f w : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hw : ∀ l, Measurable (w l)) (l : ℤ) :
    Measurable (coefficientTimesRate g₀ f w l) :=
  (measurable_const.mul (hw l)).add (normalizedModeProduct_measurable hf hw l)

private theorem coefficientTimesRate_bound {s : ℕ} (g₀ : ℝ) {f w : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (hw : ∀ l, Measurable (w l))
    {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
    modeSourceNorm s p (coefficientTimesRate g₀ f w) ≤
      (‖(g₀ : ℂ)‖ₑ + normalizedProductConstant s * modeSourceNorm s 1 f) *
        modeSourceNorm s p w := by
  have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  refine (modeSourceNorm_add_le s hp' _ _).trans ?_
  rw [modeSourceNorm_const_mul, add_mul, mul_assoc]
  apply add_le_add_right
  rcases hp with rfl | rfl
  · exact normalizedModeProduct_L1 hf hw
  · exact normalizedModeYoung_L2 s hf hw

/-- A rate multiplied by an analytic value coefficient has a Fourier
density in the same two weighted norms. This expression includes the
constant-coefficient part without requiring a density for a constant field. -/
theorem analyticCauchyCoefficient_rate {s : ℕ} {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → ℝ} {r : ℝ≥0} {K a} (h : ModeSubstitutionAt s g r K a)
    (hK : K < ∞) {F : ι → ModeDensity} {w : ModeDensity} {b : ℝ≥0∞}
    (hF : ∀ i l, Measurable (F i l)) (hW : ∀ l, Measurable (w l))
    (hV : ∀ i, modeSourceNorm s 1 (F i) ≤ b) (hb : b < ∞)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * b ≤ (r : ℝ≥0∞))
    (hTaylor : normalizedProductConstant s * ((Fintype.card ι : ℝ≥0∞) * b) ≤ (r : ℝ≥0∞))
    (hW₁ : modeSourceNorm s 1 w < ∞) :
    ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧
      (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 →
        modeSourceNorm s p v ≤
          (‖(g 0 : ℂ)‖ₑ + normalizedProductConstant s * (K * b)) * modeSourceNorm s p w) ∧
      ∀ (Q t : ℝ) (x : Space3) (z : ι → ℝ), (∀ i, evalMode Q (F i) t x = (z i : ℂ)) →
        evalMode Q v t x = (g z : ℂ) * evalMode Q w t x := by
  obtain ⟨hf, hfn, ht⟩ := h.1 F b hF hV hb hEval hTaylor
  let f := modeTaylorSeries a F
  have hff : modeSourceNorm s 1 f < ∞ := hfn.trans_lt (ENNReal.mul_lt_top hK hb)
  let v := coefficientTimesRate (g 0) f w
  refine ⟨v, coefficientTimesRate_measurable _ hf hW, fun p hp => ?_, ?_⟩
  · refine (coefficientTimesRate_bound (g 0) hf hW hp).trans ?_
    gcongr
  · intro Q t x z hz
    let L : ModeDensity := fun l x => (g 0 : ℂ) * w l x
    let R := normalizedModeProduct f w
    have hL (l : ℤ) : Measurable (L l) := measurable_const.mul (hW l)
    have hLf : modeSourceNorm s 1 L < ∞ := by
      rw [show L = _ from rfl, modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top hW₁
    have hR := normalizedModeProduct_measurable hf hW
    have hRf : modeSourceNorm s 1 R < ∞ :=
      (normalizedModeProduct_L1 hf hW).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
          (ENNReal.mul_lt_top hff hW₁))
    have hAdd : evalMode Q v t x = evalMode Q L t x + evalMode Q R t x := by
      let F' : Fin 2 → ModeDensity := ![L, R]
      have hm (i : Fin 2) (l : ℤ) : AEStronglyMeasurable (F' i l) volume := by
        fin_cases i
        · exact (hL l).aestronglyMeasurable
        · exact (hR l).aestronglyMeasurable
      have hcost (i : Fin 2) : modeSourceNorm s 1 (F' i) < ∞ := by
        fin_cases i
        · exact hLf
        · exact hRf
      simpa only [F', Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, v,
        coefficientTimesRate, L, R] using evalMode_sum F' Q t x hm hcost
    rw [hAdd, show L = _ from rfl, evalMode_const_mul,
      normalizedModeProduct_eval Q t x (fun l => (hf l).aestronglyMeasurable)
        (fun l => (hW l).aestronglyMeasurable) hff hW₁, ← add_mul, ht Q t x z hz]

/-- The coefficients of the canonical scalar Cauchy velocity in the
scalar momentum and spatial gradient entries. -/
def scalarCauchyCoefficient (j : Option Axis) (z : ValueIndex → ℝ) : ℝ :=
  let H := perturbValues (valueCoordinateMap z)
  match j with
  | none => (1 + H.lapseCorrection) / Real.sqrt H.metric.det
  | some i => H.shift i

theorem analyticAt_scalarCauchyCoefficient (j : Option Axis) :
    AnalyticAt ℝ (scalarCauchyCoefficient j) 0 := by
  let H (z : ValueIndex → ℝ) := perturbValues (valueCoordinateMap z)
  have hEntry (i : ValueIndex) : AnalyticAt ℝ (fun z : ValueIndex → ℝ => z i) 0 :=
    (ContinuousLinearMap.proj i : (ValueIndex → ℝ) →L[ℝ] ℝ).analyticAt _
  cases j with
  | some i => exact hEntry (.inr (.inr i))
  | none =>
    have hdet : AnalyticAt ℝ (fun z => (H z).metric.det) 0 := by
      simp only [Matrix.det_apply']
      exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
        (Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.fun_add (hEntry (.inl (σ i, i))))
    have hd : 0 < (H 0).metric.det := by
      simp [H, flatValues]
    have hroot : AnalyticAt ℝ (fun z => Real.sqrt (H z).metric.det) 0 := by
      have hLog : AnalyticAt ℝ Real.log ((H 0).metric.det) :=
        (show AnalyticAt ℝ (fun t : ℝ => t) ((H 0).metric.det) from analyticAt_id).log hd
      have hLogDet : AnalyticAt ℝ (fun z : ValueIndex → ℝ => Real.log (H z).metric.det) 0 :=
        hLog.comp (f := fun z : ValueIndex → ℝ => (H z).metric.det) hdet
      have he : AnalyticAt ℝ (fun z => Real.exp (Real.log (H z).metric.det * (1 / 2))) 0 :=
        analyticAt_rexp.comp (hLogDet.fun_mul analyticAt_const)
      refine he.congr ?_
      filter_upwards [hdet.continuousAt.eventually (lt_mem_nhds hd)] with z hz
      exact ((Real.sqrt_eq_rpow _).trans (Real.rpow_def_of_pos hz _)).symm
    exact (analyticAt_const.fun_add (hEntry (.inr (.inl ())))).fun_mul
      (hroot.inv (Real.sqrt_pos.mpr hd).ne')

/-- Fourier substitution for the four coefficients of the scalar
velocity uses a single radius and finite constant at each priced order. -/
theorem scalarCauchyCoefficient_substitutions (s : ℕ) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ K : ℝ≥0∞, K < ∞ ∧
      ∃ a : Option Axis → TaylorWord ValueIndex → ℝ,
      ∀ j, ModeSubstitutionAt s (scalarCauchyCoefficient j) r K (a j) :=
  finiteAnalyticMode_substitution s _ analyticAt_scalarCauchyCoefficient

private def scalarRateSlot : Option Axis → RateIndex
  | none => .inr (.inr (.inl ()))
  | some i => .inr (.inr (.inr (.inl i)))

theorem scalarCauchyCoefficient_reads (c : Constants) (y : Amp) (a : Aux) (x : Space3) :
    let H := baseDensityValues c y a x
    let R := baseDensityRates c y a x
    let z := densityValueOffset H
    scalarCauchyCoefficient none z * R.entry (scalarRateSlot none) +
      ∑ i : Axis, scalarCauchyCoefficient (some i) z * R.entry (scalarRateSlot (some i)) =
      scalarGradient c y a x 0 := by
  simp only [scalarCauchyCoefficient, perturbValues_densityValueOffset]
  change (1 + a.2.1 x) / Real.sqrt (spatialMetric c y a x).det * velocity y sc x +
    ∑ i : Axis, a.2.2 i x * partialD (position y sc) i x =
    (1 + a.2.1 x) * velocity y sc x / Real.sqrt (spatialMetric c y a x).det +
    ∑ i : Axis, a.2.2 i x * partialD (position y sc) i x
  rw [div_mul_eq_mul_div]

/-- Use the same affine input densities as the priced graph to realize
the actual scalar Cauchy velocity, including the lapse and shift terms.
At graph order 45 the ordinary cylindrical Fourier norm is finite
through order 44. -/
theorem exists_scalarCauchyVelocity_cylinderL2 (c : Constants)
    {S Q B : ℝ} {u : CarrierData} (hu : CarrierInput S Q B u)
    {z : AuxiliaryModeGraph Q} (hz : z ∈ RealAuxiliaryModeGraph 45 Q)
    {r : ℝ≥0} {K : ℝ≥0∞} (hK : K < ∞)
    {A : Option Axis → TaylorWord ValueIndex → ℝ}
    (hA : ∀ j, ModeSubstitutionAt 45 (scalarCauchyCoefficient j) r K (A j))
    {b : ℝ≥0∞} (hb : b < ∞)
    (hV : ∀ i, modeSourceNorm 45 1 (affineCarrierValues 45 (carrierFreeValues c u) z i) ≤ b)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * b ≤ (r : ℝ≥0∞))
    (hTaylor : normalizedProductConstant 45 * ((Fintype.card ValueIndex : ℝ≥0∞) * b) ≤
      (r : ℝ≥0∞)) :
    ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧ modeSourceNorm 45 1 v < ∞ ∧
      MemLp (cylinderWeightedMode 22 v) 2 phaseFrequencyMeasure ∧
      ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
        (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
        ∀ x, evalMode Q v t x =
          (scalarGradient c y (reconstructedAux Q (fun j => graphDensity 45 (z j)) t) x 0 : ℂ) := by
  let F := affineCarrierValues 45 (carrierFreeValues c u) z
  let W := affineCarrierRates 45 (carrierFreeRates c Q u) z
  have hF := affineCarrierValues_measurable (s := 45) (carrierFreeValues_measurable c u) z
  have hW := affineCarrierRates_measurable (s := 45) (carrierFreeRates_measurable c Q u) z
  have hR (i : RateIndex) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : modeSourceNorm 45 p (W i) < ∞ := by
    have hFree : modeSourceNorm 45 p (carrierFreeRates c Q u i) <
        (∞ : ℝ≥0∞) := by
      obtain ⟨_, h₁, h₂⟩ := CarrierInput_freeBudgets (s := 45) le_rfl c hu
      have hf : freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) < ∞ :=
        ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top
      rcases hp with rfl | rfl
      · exact (h₁ i).trans_lt hf
      · exact (h₂ i).trans_lt hf
    exact (affineCarrierRates_bound z i hp).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hFree, ENNReal.mul_lt_top affineRateConstant_lt_top enorm_lt_top⟩)
  have hPart (j : Option Axis) :=
    analyticCauchyCoefficient_rate (hA j) hK hF (hW (scalarRateSlot j)) hV hb hEval hTaylor
      (hR _ (Or.inl rfl))
  choose v hv hprice hread using hPart
  have hCost (j : Option Axis) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) :
      modeSourceNorm 45 p (v j) < ∞ :=
    (hprice j p hp).trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨enorm_lt_top, ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
        (ENNReal.mul_lt_top hK hb)⟩) (hR _ hp))
  let V : ModeDensity := ∑ j, v j
  have hVmeas (l : ℤ) : Measurable (V l) := by
    have he : V l = fun x => ∑ j, v j l x := by
      funext x
      simp only [V, Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun j _ => hv j l
  have hVcost {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : modeSourceNorm 45 p V < ∞ := by
    have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    exact (modeSourceNorm_sum_le Finset.univ 45 hp' _).trans_lt
      (ENNReal.sum_lt_top.mpr fun j _ => hCost j hp)
  refine ⟨V, hVmeas, hVcost (Or.inl rfl), cylinderL2_of_modeSourceNorm_two 22 hVmeas
    ((modeSourceNorm_order_mono (by decide : 44 ≤ 45) 2 V).trans_lt (hVcost (Or.inr rfl))), ?_⟩
  intro t y hy hyread x
  let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
  obtain ⟨htV, htW⟩ := evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t hy hyread x
  change evalMode Q V t x = (scalarGradient c y a x 0 : ℂ)
  rw [show V = _ from rfl, evalMode_sum v Q t x (fun j l => (hv j l).aestronglyMeasurable)
    (fun j => hCost j (Or.inl rfl))]
  simp_rw [hread _ Q t x _ htV, htW, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  simpa only [Fintype.sum_option, add_comm] using scalarCauchyCoefficient_reads c y a x

/-- The original graph price eventually puts the scalar coefficients
inside their common radius, uniformly in the carrier and free profile. -/
theorem eventually_scalarCauchyVelocity_cylinderL2 (c : Constants) (B L : ℝ) :
    ∀ᶠ S in atTop, ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧ modeSourceNorm 45 1 v < ∞ ∧
        MemLp (cylinderWeightedMode 22 v) 2 phaseFrequencyMeasure ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, evalMode Q v t x =
            (scalarGradient c y (reconstructedAux Q (fun j => graphDensity 45 (z j)) t) x 0 : ℂ) := by
  obtain ⟨r, hr, K, hK, A, hA⟩ := scalarCauchyCoefficient_substitutions 45
  let b (S : ℝ) := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)
  have hlim (d : ℝ) : Tendsto (fun S => ENNReal.ofReal (d * weakScale S ^ 2)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((weakScale_tendsto_zero.pow 2).const_mul d)
    simpa only [Function.comp_def, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero,
      ENNReal.ofReal_zero] using h
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, mul_zero, add_zero] using
      (ENNReal.Tendsto.const_mul (hlim B) (Or.inr (freeCarrierConstant_lt_top c).ne)).add
        (ENNReal.Tendsto.const_mul (hlim L) (Or.inr affineValueConstant_lt_top.ne))
  have hF : ‖(auxFourierNormalization : ℂ)‖ₑ ≠ ∞ := enorm_lt_top.ne
  have hN : normalizedProductConstant 45 * (Fintype.card ValueIndex : ℝ≥0∞) ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top)
      (by simp)).ne
  have hr' : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := by exact_mod_cast hr
  have hEvalLim : Tendsto (fun S => ‖(auxFourierNormalization : ℂ)‖ₑ * b S) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hb (Or.inr hF)
  have hTaylorLim : Tendsto (fun S => normalizedProductConstant 45 *
      ((Fintype.card ValueIndex : ℝ≥0∞) * b S)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using ENNReal.Tendsto.const_mul hb (Or.inr hN)
  filter_upwards [hEvalLim.eventually_lt_const hr', hTaylorLim.eventually_lt_const hr'] with S hE hT
  intro Q u hu z hz hprice
  have hfin : b S < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hzE : ‖z‖ₑ ≤ ENNReal.ofReal (L * weakScale S ^ 2) := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hprice
  have hV (i : ValueIndex) :
      modeSourceNorm 45 1 (affineCarrierValues 45 (carrierFreeValues c u) z i) ≤ b S :=
    (affineCarrierValues_bound z i).trans
      (add_le_add ((CarrierInput_freeBudgets (s := 45) le_rfl c hu).1 i) (mul_le_mul_right hzE _))
  exact exists_scalarCauchyVelocity_cylinderL2 c hu hz hK hA hfin hV hE.le hT.le

end QG.Scalar.Geometry.AuxiliaryPrice
