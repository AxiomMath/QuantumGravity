import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierEntrance

/-! The exact reduced first-jet change in a weighted L¹ Fourier norm. -/

noncomputable section
open Filter Matrix MeasureTheory QG.ScalarModel QG.Canonical QG.Geometry
open scoped ENNReal NNReal

open private densityJetCoefficient from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierChart in
private abbrev physicalRateCoefficient := densityJetCoefficient

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private analyticAt_densityJetCoefficient densityJetCoefficient_sum from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedFourierChart
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes
open private modeNorm_sub_le from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReopenSolve

set_option maxRecDepth 5500
set_option maxHeartbeats 7500000

private def physicalRateJet (c : Constants) (H : DensityValues) (D : DensityRates)
    (k : ReducedRate) : ℝ :=
  k.2.elim (fun ij => densityCauchyMetricJet c H D k.1 ij.1 ij.2)
    (fun _ => densityCauchyScalarJet H D k.1)

private def linearJetMode (c : Constants) (W : RateIndex → ModeDensity) (k : ReducedRate) : ModeDensity :=
  ∑ i, fun l x => (physicalRateCoefficient c k i 0 : ℂ) * W i l x

private def flatRateConstant (c : Constants) : ℝ≥0∞ :=
  ∑ (k : ReducedRate), ∑ (i : RateIndex), ‖(physicalRateCoefficient c k i 0 : ℂ)‖ₑ

private theorem flatRateConstant_lt_top (c : Constants) : flatRateConstant c < ∞ :=
  ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.sum_lt_top.mpr fun _ _ => enorm_lt_top

private theorem linearJetMode_measurable (c : Constants) {W : RateIndex → ModeDensity}
    (hW : ∀ i l, Measurable (W i l)) (k : ReducedRate) (l : ℤ) :
    Measurable (linearJetMode c W k l) := by
  have he : linearJetMode c W k l = fun x => ∑ i, (physicalRateCoefficient c k i 0 : ℂ) * W i l x := by
    funext x
    simp only [linearJetMode,Finset.sum_apply]
  rw [he]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hW i l)

private theorem linearJetMode_bound (c : Constants) {s : ℕ} {W : RateIndex → ModeDensity}
    {w : ℝ≥0∞} (hW : ∀ i, modeSourceNorm s 1 (W i) ≤ w) (k : ReducedRate) :
    modeSourceNorm s 1 (linearJetMode c W k) ≤ flatRateConstant c * w := by
  refine (modeSourceNorm_sum_le Finset.univ s le_rfl _).trans ?_
  calc
    _ ≤ ∑ i : RateIndex, ‖(physicalRateCoefficient c k i 0 : ℂ)‖ₑ * w := by
      apply Finset.sum_le_sum
      intro i _
      rw [modeSourceNorm_const_mul]
      exact mul_le_mul_right (hW i) _
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul' (Finset.single_le_sum (f := fun k : ReducedRate =>
        ∑ i : RateIndex, ‖(physicalRateCoefficient c k i 0 : ℂ)‖ₑ)
        (fun _ _ => bot_le) (Finset.mem_univ k)) le_rfl

private theorem linearJetMode_read (c : Constants) {s : ℕ} {W : RateIndex → ModeDensity}
    (hW : ∀ i l, Measurable (W i l)) (hW₁ : ∀ i, modeSourceNorm s 1 (W i) < ∞)
    (Q θ : ℝ) (x : Space3) (k : ReducedRate) :
    evalMode Q (linearJetMode c W k) θ x =
      ∑ i, (physicalRateCoefficient c k i 0 : ℂ) * evalMode Q (W i) θ x := by
  unfold linearJetMode
  rw [evalMode_sum (s := s) (fun i : RateIndex => fun l x => (physicalRateCoefficient c k i 0 : ℂ) * W i l x) Q θ x
    (fun i l => (measurable_const.mul (hW i l)).aestronglyMeasurable)
    (fun i => by rw [modeSourceNorm_const_mul]; exact ENNReal.mul_lt_top enorm_lt_top (hW₁ i))]
  simp_rw [evalMode_const_mul]

/-- The nonlinear terms in the exact reduced first jet carry one full
value factor, while its flat linear part is the same on both slices. -/
private theorem exists_densityCauchy_nonlinear_modes (c : Constants) (s : ℕ) :
    ∃ ε C : ℝ≥0∞, 0 < ε ∧ C < ∞ ∧
      ∀ {Q : ℝ} {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
      {h w : ℝ≥0∞} {V : ℝ → Space3 → DensityValues} {D : ℝ → Space3 → DensityRates},
      h ≤ ε → w < ∞ →
      (∀ i l, Measurable (H i l)) → (∀ i l, Measurable (W i l)) →
      (∀ i, modeSourceNorm s 1 (H i) ≤ h) → (∀ i, modeSourceNorm s 1 (W i) ≤ w) →
      (∀ θ x i, evalMode Q (H i) θ x = (densityValueOffset (V θ x) i : ℂ)) →
      (∀ θ x i, evalMode Q (W i) θ x = ((D θ x).entry i : ℂ)) →
      ∀ k : ReducedRate, ∃ R : ModeDensity, (∀ l, Measurable (R l)) ∧
        modeSourceNorm s 1 R ≤ C * h * w ∧
        ∀ θ x, evalMode Q (linearJetMode c W k + R) θ x = (physicalRateJet c (V θ x) (D θ x) k : ℂ) := by
  let g (i : ReducedRate × RateIndex) (z : ValueIndex → ℝ) :=
    physicalRateCoefficient c i.1 i.2 z - physicalRateCoefficient c i.1 i.2 0
  obtain ⟨r,hr,K,hK,a,hA⟩ := finiteAnalyticMode_substitution s g
    (fun i => (analyticAt_densityJetCoefficient c i.1 i.2).sub analyticAt_const)
  let P := normalizedProductConstant s
  have hP : P < ∞ := ENNReal.mul_lt_top enorm_lt_top ENNReal.ofReal_lt_top
  let J := max 1 (max ‖(auxFourierNormalization : ℂ)‖ₑ (P * (Fintype.card ValueIndex : ℝ≥0∞)))
  have hJ : J < ∞ := max_lt ENNReal.one_lt_top (max_lt enorm_lt_top (ENNReal.mul_lt_top hP (by simp)))
  have hJ₀ : J ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  let ε := min 1 ((r : ℝ≥0∞) / J)
  have hε : 0 < ε := lt_min zero_lt_one (ENNReal.div_pos (by exact_mod_cast hr.ne') hJ.ne)
  let C := (Fintype.card RateIndex : ℝ≥0∞) * (P * K)
  have hC : C < ∞ := ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hP hK)
  refine ⟨ε,C,hε,hC,?_⟩
  intro Q H W h w V D hh hw hHm hWm hHn hWn hHr hWr k
  have hhf : h < ∞ := (hh.trans (min_le_left _ _)).trans_lt ENNReal.one_lt_top
  have hJH : J * h ≤ (r : ℝ≥0∞) := by
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hJ₀) (Or.inl hJ.ne)]
    exact hh.trans (min_le_right _ _)
  have hE : ‖(auxFourierNormalization : ℂ)‖ₑ * h ≤ (r : ℝ≥0∞) :=
    (mul_le_mul' ((le_max_left _ _).trans (le_max_right 1 _)) le_rfl).trans hJH
  have hT : P * ((Fintype.card ValueIndex : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞) := by
    rw [← mul_assoc]
    exact (mul_le_mul' ((le_max_right _ _).trans (le_max_right 1 _)) le_rfl).trans hJH
  have hWf i := (hWn i).trans_lt hw
  choose F hFm hFb hFr using fun i : RateIndex =>
    analyticCauchyCoefficient_rate (hA (k,i)) hK hHm (hWm i) hHn hhf hE hT (hWf i)
  have hFb' (i : RateIndex) : modeSourceNorm s 1 (F i) ≤ P * K * h * w := by
    have hb := hFb i 1 (Or.inl rfl)
    have he : g (k,i) 0 = 0 := sub_self _
    rw [he,Complex.ofReal_zero,enorm_zero,zero_add] at hb
    change modeSourceNorm s 1 (F i) ≤ P * (K * h) * _ at hb
    exact (hb.trans (mul_le_mul' le_rfl (hWn i))).trans_eq (by rw [mul_assoc P K h])
  have hFf i := (hFb' i).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hP hK) hhf) hw)
  let R : ModeDensity := ∑ i, F i
  have hRm l : Measurable (R l) := by
    have he : R l = fun x => ∑ i, F i l x := by
      funext x
      simp only [R,Finset.sum_apply]
    rw [he]
    exact Finset.measurable_sum _ fun i _ => hFm i l
  have hRn : modeSourceNorm s 1 R ≤ C * h * w := by
    calc
      _ ≤ ∑ i, modeSourceNorm s 1 (F i) := modeSourceNorm_sum_le Finset.univ s le_rfl _
      _ ≤ ∑ _ : RateIndex, P * K * h * w := Finset.sum_le_sum fun i _ => hFb' i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [C,mul_assoc]
  refine ⟨R,hRm,hRn,fun θ x => ?_⟩
  have hLf := (linearJetMode_bound c hWn k).trans_lt (ENNReal.mul_lt_top (flatRateConstant_lt_top c) hw)
  have hRf := hRn.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hhf) hw)
  rw [evalMode_add Q θ x
    (fun l => (linearJetMode_measurable c hWm k l).aestronglyMeasurable)
    (fun l => (hRm l).aestronglyMeasurable) hLf hRf, linearJetMode_read c hWm hWf,
    show R = ∑ i, F i from rfl, evalMode_sum (s := s) _ Q θ x
      (fun i l => (hFm i l).aestronglyMeasurable) hFf, ← Finset.sum_add_distrib,
    physicalRateJet, ← densityJetCoefficient_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hFr i Q θ x (densityValueOffset (V θ x)) (hHr θ x), hWr, Complex.ofReal_mul]
  simp only [g,Complex.ofReal_sub]
  ring

/-- For the literal reduced rates read from two nearby ADM slices, the
difference pays the ADM rate increment and the small nonlinear remainders
of the two charts. No smallness of the old reduced Fourier rate is used
as the price of the linear difference. -/
theorem exists_densityCauchy_rate_difference (c : Constants) (s : ℕ) :
    ∃ ε C J : ℝ≥0∞, 0 < ε ∧ C < ∞ ∧ J < ∞ ∧
      ∀ {Q : ℝ} {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity}
      {h w d : ℝ≥0∞} {V V' : ℝ → Space3 → DensityValues} {D D' : ℝ → Space3 → DensityRates}
      {R R' : ReducedRate → ModeDensity},
      h ≤ ε → w < ∞ →
      (∀ i l, Measurable (H i l)) → (∀ i l, Measurable (H' i l)) →
      (∀ i l, Measurable (W i l)) → (∀ i l, Measurable (W' i l)) →
      (∀ i, modeSourceNorm s 1 (H i) ≤ h) → (∀ i, modeSourceNorm s 1 (H' i) ≤ h) →
      (∀ i, modeSourceNorm s 1 (W i) ≤ w) → (∀ i, modeSourceNorm s 1 (W' i) ≤ w) →
      (∀ i, modeSourceNorm s 1 (W' i - W i) ≤ d) →
      (∀ θ x i, evalMode Q (H i) θ x = (densityValueOffset (V θ x) i : ℂ)) →
      (∀ θ x i, evalMode Q (H' i) θ x = (densityValueOffset (V' θ x) i : ℂ)) →
      (∀ θ x i, evalMode Q (W i) θ x = ((D θ x).entry i : ℂ)) →
      (∀ θ x i, evalMode Q (W' i) θ x = ((D' θ x).entry i : ℂ)) →
      ∀ k : ReducedRate,
      (∀ l, Measurable (R k l)) → (∀ l, Measurable (R' k l)) →
      modeSourceNorm s 1 (R k) < ∞ → modeSourceNorm s 1 (R' k) < ∞ →
      (∀ θ x, evalMode Q (R k) θ x = (physicalRateJet c (V θ x) (D θ x) k : ℂ)) →
      (∀ θ x, evalMode Q (R' k) θ x = (physicalRateJet c (V' θ x) (D' θ x) k : ℂ)) →
      modeSourceNorm s 1 (R' k - R k) ≤ J * d + (C * h * w + C * h * w) := by
  obtain ⟨e,C,he,hC,h⟩ := exists_densityCauchy_nonlinear_modes c s
  refine ⟨min e 1,C,flatRateConstant c,lt_min he zero_lt_one,hC,flatRateConstant_lt_top c,?_⟩
  intro Q H H' W W' b w d V V' D D' R R' hb hw hHm hHm' hWm hWm' hHn hHn' hWn hWn'
    hD hHr hHr' hWr hWr' k hRm hRm' hRn hRn' hRr hRr'
  obtain ⟨f,hfm,hfn,hfr⟩ := h (hb.trans (min_le_left _ _)) hw hHm hWm hHn hWn hHr hWr k
  obtain ⟨g,hgm,hgn,hgr⟩ := h (hb.trans (min_le_left _ _)) hw hHm' hWm' hHn' hWn' hHr' hWr' k
  have hF : C * b * w < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hC ((hb.trans (min_le_right _ _)).trans_lt ENNReal.one_lt_top)) hw
  have hM (W : RateIndex → ModeDensity) (q : ModeDensity)
      (hWm : ∀ i l, Measurable (W i l)) (hqm : ∀ l, Measurable (q l)) :
      ∀ l, Measurable ((linearJetMode c W k + q) l) := fun l =>
    (linearJetMode_measurable c hWm k l).add (hqm l)
  have hN (W : RateIndex → ModeDensity) (q : ModeDensity)
      (hWn : ∀ i, modeSourceNorm s 1 (W i) ≤ w) (hqn : modeSourceNorm s 1 q ≤ C * b * w) :
      modeSourceNorm s 1 (linearJetMode c W k + q) < ∞ :=
    ((modeSourceNorm_add_le s le_rfl _ _).trans (add_le_add
      (linearJetMode_bound c hWn k) hqn)).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (flatRateConstant_lt_top c) hw,hF⟩)
  have hOld := evalMode_injective_ae Q hRm (hM W f hWm hfm) hRn (hN W f hWn hfn)
    (fun θ x => (hRr θ x).trans (hfr θ x).symm)
  have hNew := evalMode_injective_ae Q hRm' (hM W' g hWm' hgm) hRn' (hN W' g hWn' hgn)
    (fun θ x => (hRr' θ x).trans (hgr θ x).symm)
  have hLin : linearJetMode c W' k - linearJetMode c W k = linearJetMode c (fun i => W' i - W i) k := by
    funext l x
    simp only [linearJetMode, Finset.sum_apply, Pi.sub_apply, ← Finset.sum_sub_distrib, mul_sub]
  have hEq (l : ℤ) :
      (R' k - R k) l =ᵐ[volume] (linearJetMode c (fun i => W' i - W i) k + (g - f)) l := by
    filter_upwards [hOld l,hNew l] with x h1 h2
    have h3 := congrFun (congrFun hLin l) x
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 ⊢
    rw [h1,h2,← h3]
    ring
  rw [modeSourceNorm_congr_ae hEq]
  exact (modeSourceNorm_add_le s le_rfl _ _).trans
    (add_le_add (linearJetMode_bound c hD k)
      ((modeNorm_sub_le s le_rfl _ _).trans (add_le_add hgn hfn)))

end QG.Scalar.Geometry.AuxiliaryPrice
