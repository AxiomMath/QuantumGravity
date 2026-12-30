import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualBounds

/-! Common value and divergence budgets for the actual ADM residual.
All norms are weighted harmonic sums of Lebesgue spatial norms. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option maxRecDepth 1000

private def valueSlotConstant (c : Constants) (s : ℕ) (b : ℝ≥0∞) (j : AuxiliarySlot) : ℝ≥0∞ :=
  ∑ i : RateIndex, ∑ k : RateIndex,
    (‖(rateEntryVariation c flatValues j i k : ℂ)‖ₑ + normalizedProductConstant s * b) *
      normalizedProductConstant s

private def fluxSlotConstant (s : ℕ) (j : AuxiliarySlot × Axis) : ℝ≥0∞ :=
  ∑ i : RateIndex, ∑ k : RateIndex, normalizedProductConstant s *
    (‖(rateGradientEntry j i : ℂ)‖ₑ + ‖(rateGradientEntry j k : ℂ)‖ₑ)

/-- Common coefficient for the value-source mass. The argument (b)
bounds the nonconstant coefficient in weighted (L^1). -/
def valueResidualConstant (c : Constants) (s : ℕ) (b : ℝ≥0∞) : ℝ≥0∞ :=
  8 * ∑ j : AuxiliarySlot, valueSlotConstant c s b j

/-- Common coefficient for the divergence-source mass. -/
def fluxResidualConstant (s : ℕ) : ℝ≥0∞ :=
  24 * ∑ j : AuxiliarySlot × Axis, fluxSlotConstant s j

private theorem normalizedProductConstant_lt_top (s : ℕ) : normalizedProductConstant s < ∞ :=
  ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

theorem valueResidualConstant_mono (c : Constants) (s : ℕ) : Monotone (valueResidualConstant c s) := by
  intro b b' h
  unfold valueResidualConstant valueSlotConstant
  exact mul_le_mul_right (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun k _ => mul_le_mul_left (add_le_add le_rfl (mul_le_mul_right h _)) _) _

theorem valueResidualConstant_lt_top (c : Constants) (s : ℕ) {b : ℝ≥0∞} (hb : b < ∞) :
    valueResidualConstant c s b < ∞ := by
  unfold valueResidualConstant valueSlotConstant
  refine ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.mpr fun j _ =>
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun k _ => ?_)
  exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
    ⟨by simp, ENNReal.mul_lt_top (normalizedProductConstant_lt_top s) hb⟩)
      (normalizedProductConstant_lt_top s)

theorem fluxResidualConstant_lt_top (s : ℕ) : fluxResidualConstant s < ∞ := by
  unfold fluxResidualConstant fluxSlotConstant
  refine ENNReal.mul_lt_top (by simp) (ENNReal.sum_lt_top.mpr fun j _ =>
    ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun k _ => ?_)
  exact ENNReal.mul_lt_top (normalizedProductConstant_lt_top s)
    (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)

theorem rateValueModes_measurable (c : Constants)
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (j : AuxiliarySlot) (l : ℤ) : Measurable (rateValueModes c a H W j l) := by
  let term (i k : RateIndex) (x : Space3) : ℂ :=
    (rateEntryVariation c flatValues j i k : ℂ) * normalizedModeProduct (W i) (W k) l x +
      normalizedModeProduct (modeTaylorSeries (a (.inr (j,i,k))) H)
        (normalizedModeProduct (W i) (W k)) l x
  have hterm (i k : RateIndex) : Measurable (term i k) :=
    (measurable_const.mul (normalizedModeProduct_measurable (hW i) (hW k) l)).add
      (normalizedModeProduct_measurable (modeTaylorSeries_measurable _ hH)
        (normalizedModeProduct_measurable (hW i) (hW k)) l)
  have he : rateValueModes c a H W j l = fun x => ∑ i, ∑ k, term i k x := by
    funext x
    simp only [rateValueModes, Finset.sum_apply, Pi.add_apply, term]
  rw [he]
  exact Finset.measurable_sum (f := fun i x => ∑ k, term i k x) _ fun i _ =>
    Finset.measurable_sum (f := term i) _ fun k _ => hterm i k

theorem rateFluxModes_measurable
    (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (j : AuxiliarySlot × Axis) (l : ℤ) : Measurable (rateFluxModes a H W j l) := by
  let term (i k : RateIndex) : Space3 → ℂ := normalizedModeProduct
    (modeTaylorSeries (a (.inl (i,k))) H)
    (fun m x => (rateGradientEntry j i : ℂ) * W k m x + (rateGradientEntry j k : ℂ) * W i m x) l
  have hterm (i k : RateIndex) : Measurable (term i k) :=
    normalizedModeProduct_measurable (modeTaylorSeries_measurable _ hH)
      (fun m => (measurable_const.mul (hW k m)).add (measurable_const.mul (hW i m))) l
  have he : rateFluxModes a H W j l = fun x => ∑ i, ∑ k, term i k x := by
    funext x
    simp only [rateFluxModes, Finset.sum_apply, term]
  rw [he]
  exact Finset.measurable_sum (f := fun i x => ∑ k, term i k x) _ fun i _ =>
    Finset.measurable_sum (f := term i) _ fun k _ => hterm i k

private theorem valueResidualMass_bound {s : ℕ} {p q r : ℝ≥0∞} (hr : 1 ≤ r)
    (hInner : ModeYoungBound s p q r) (hOuter : ModeYoungBound s 1 r r)
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {b u v : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hC : ∀ l i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (l, i, k))) H) ≤ b)
    (hp : ∀ i, modeSourceNorm s p (W i) ≤ u) (hq : ∀ i, modeSourceNorm s q (W i) ≤ v) :
    modeSourceNorm s r (tupleSourceMass (rateValueModes c a H W)) ≤
      valueResidualConstant c s b * (u * v) := by
  refine (modeSourceNorm_tupleSourceMass_le hr
    (fun j l => (rateValueModes_measurable c a hH hW j l).aestronglyMeasurable)
    (A := (∑ j : AuxiliarySlot, valueSlotConstant c s b j) * (u * v)) ?_).trans_eq ?_
  · intro j
    refine (rateValueModes_bound hr hInner hOuter c a j hH hW (hC j) hp hq).trans ?_
    calc
      _ = valueSlotConstant c s b j * (u * v) := by
        simp only [valueSlotConstant, Finset.sum_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_left (Finset.single_le_sum (f := valueSlotConstant c s b)
        (fun _ _ => bot_le) (Finset.mem_univ j)) _
  · exact (mul_assoc _ _ _).symm

private theorem fluxResidualMass_bound {s : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hYoung : ModeYoungBound s 1 p p) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {b u : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i, k))) H) ≤ b)
    (hu : ∀ i, modeSourceNorm s p (W i) ≤ u) :
    modeSourceNorm s p (fluxSourceMass (fun i j => rateFluxModes a H W (j,i))) ≤
      fluxResidualConstant s * (b * u) := by
  refine (modeSourceNorm_fluxSourceMass_le hp
    (fun i j l => (rateFluxModes_measurable a hH hW (j,i) l).aestronglyMeasurable)
    (A := (∑ j : AuxiliarySlot × Axis, fluxSlotConstant s j) * (b * u)) ?_).trans_eq ?_
  · intro i j
    refine (rateFluxModes_bound hp hYoung a (j,i) hH hW hC hu).trans ?_
    calc
      _ = fluxSlotConstant s (j,i) * (b * u) := by
        simp only [fluxSlotConstant, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro m _
        ac_rfl
      _ ≤ _ := mul_le_mul_left (Finset.single_le_sum (f := fluxSlotConstant s)
        (fun _ _ => bot_le) (Finset.mem_univ (j,i))) _
  · exact (mul_assoc _ _ _).symm

/-- The analytic coefficient witness supplies every source norm required
by the flat inverse. The bound is independent of the carrier frequency. -/
theorem rateResidualBudgets {s : ℕ} (c : Constants) {r : ℝ≥0} {K : ℝ≥0∞}
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} {h w : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hVal : ∀ i, modeSourceNorm s 1 (H i) ≤ h) (hh : h < ∞)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * h ≤ (r : ℝ≥0∞))
    (hTaylor : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞))
    (h₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w) (h₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w) :
    let G := tupleSourceMass (rateValueModes c a H W)
    let F := fluxSourceMass (fun i j => rateFluxModes a H W (j,i))
    (modeSourceNorm s 1 G ≤ valueResidualConstant c s (K * h) * (w * w)) ∧
    (modeSourceNorm s 2 G ≤ valueResidualConstant c s (K * h) * (w * w)) ∧
    (modeSourceNorm s ∞ G ≤ valueResidualConstant c s (K * h) * (w * w)) ∧
    (modeSourceNorm s 1 F ≤ fluxResidualConstant s * (K * h * w)) ∧
    (modeSourceNorm s 2 F ≤ fluxResidualConstant s * (K * h * w)) := by
  have hc (j : RateCoefficientIndex) : modeSourceNorm s 1 (modeTaylorSeries (a j) H) ≤ K * h :=
    ((ha j).1 H h hH hVal hh hEval hTaylor).2.1
  exact ⟨valueResidualMass_bound le_rfl (normalizedModeYoung_L1 s) (normalizedModeYoung_L1 s)
      c a hH hW (fun j i k => hc (.inr (j,i,k))) h₁ h₁,
    valueResidualMass_bound (by norm_num) (normalizedModeYoung_L2 s) (normalizedModeYoung_L2 s)
      c a hH hW (fun j i k => hc (.inr (j,i,k))) h₁ h₂,
    valueResidualMass_bound le_top (normalizedModeYoung_Linfty s) (normalizedModeYoung_L1_Linfty s)
      c a hH hW (fun j i k => hc (.inr (j,i,k))) h₂ h₂,
    fluxResidualMass_bound le_rfl (normalizedModeYoung_L1 s) a hH hW (fun i k => hc (.inl (i,k))) h₁,
    fluxResidualMass_bound (by norm_num) (normalizedModeYoung_L2 s) a hH hW
      (fun i k => hc (.inl (i,k))) h₂⟩

private theorem valueResidualDifferenceMass_bound {s : ℕ} {p q r : ℝ≥0∞} (hr : 1 ≤ r)
    (hInner : ModeYoungBound s p q r) (hOuter : ModeYoungBound s 1 r r)
    (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity}
    {b db w dw : ℝ≥0∞} (hH : ∀ i l, Measurable (H i l)) (hH' : ∀ i l, Measurable (H' i l))
    (hW : ∀ i l, Measurable (W i l)) (hW' : ∀ i l, Measurable (W' i l))
    (hCfin : ∀ j i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j,i,k))) H) < ∞)
    (hCfin' : ∀ j i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j,i,k))) H') < ∞)
    (hWfin : ∀ i, modeSourceNorm s 1 (W i) < ∞) (hWfin' : ∀ i, modeSourceNorm s 1 (W' i) < ∞)
    (hC : ∀ j i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j,i,k))) H) ≤ b)
    (hdC : ∀ j i k, modeSourceNorm s 1
      (modeTaylorSeries (a (.inr (j,i,k))) H - modeTaylorSeries (a (.inr (j,i,k))) H') ≤ db)
    (hp : ∀ i, modeSourceNorm s p (W i) ≤ w) (hp' : ∀ i, modeSourceNorm s p (W' i) ≤ w)
    (hq' : ∀ i, modeSourceNorm s q (W' i) ≤ w)
    (hdp : ∀ i, modeSourceNorm s p (W i - W' i) ≤ dw)
    (hdq : ∀ i, modeSourceNorm s q (W i - W' i) ≤ dw) :
    modeSourceNorm s r (tupleSourceMass (rateValueModes c a H W - rateValueModes c a H' W')) ≤
      valueResidualConstant c s (b + 1) * (w * dw + dw * w + db * (w * w)) := by
  let C := normalizedProductConstant s
  let D := w * dw + dw * w + db * (w * w)
  refine (modeSourceNorm_tupleSourceMass_le hr (fun j l =>
    ((rateValueModes_measurable c a hH hW j l).sub
      (rateValueModes_measurable c a hH' hW' j l)).aestronglyMeasurable)
    (A := (∑ j, valueSlotConstant c s (b + 1) j) * D) ?_).trans_eq ?_
  · intro j
    refine (rateValueModes_sub_bound hr hInner hOuter c a j hH hH' hW hW' (hCfin j) (hCfin' j)
      hWfin hWfin' (hC j) (hdC j) hp hp' hq' hdp hdq).trans ?_
    calc
      _ ≤ valueSlotConstant c s (b+1) j * D := by
        simp only [valueSlotConstant, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        let A := ‖(rateEntryVariation c flatValues j i k : ℂ)‖ₑ
        have h₁ : A + C * b ≤ A + C * (b + 1) :=
          add_le_add le_rfl (mul_le_mul_right (le_add_of_nonneg_right bot_le) C)
        have h₂ : C ≤ A + C * (b + 1) := calc
          C = C * 1 := (mul_one _).symm
          _ ≤ C * (b + 1) := mul_le_mul_right (le_add_of_nonneg_left bot_le) C
          _ ≤ _ := le_add_of_nonneg_left bot_le
        change (A + C * b) * (C * (w * dw + dw * w)) + C * db * (C * (w * w)) ≤
          (A + C * (b + 1)) * C * D
        rw [mul_assoc C db (C * (w * w))]
        refine (add_le_add (mul_le_mul_left h₁ _) (mul_le_mul_left h₂ _)).trans_eq ?_
        dsimp only [D]
        ring
      _ ≤ _ := mul_le_mul_left (Finset.single_le_sum (f := valueSlotConstant c s (b + 1))
        (fun _ _ => bot_le) (Finset.mem_univ j)) _
  · exact (mul_assoc _ _ _).symm

private theorem fluxResidualDifferenceMass_bound {s : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hYoung : ModeYoungBound s 1 p p) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity} {b db w dw : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hH' : ∀ i l, Measurable (H' i l))
    (hW : ∀ i l, Measurable (W i l)) (hW' : ∀ i l, Measurable (W' i l))
    (hCfin : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i,k))) H) < ∞)
    (hCfin' : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i,k))) H') < ∞)
    (hWfin : ∀ i, modeSourceNorm s 1 (W i) < ∞) (hWfin' : ∀ i, modeSourceNorm s 1 (W' i) < ∞)
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i,k))) H) ≤ b)
    (hdC : ∀ i k, modeSourceNorm s 1
      (modeTaylorSeries (a (.inl (i,k))) H - modeTaylorSeries (a (.inl (i,k))) H') ≤ db)
    (hu : ∀ i, modeSourceNorm s p (W' i) ≤ w) (hdu : ∀ i, modeSourceNorm s p (W i - W' i) ≤ dw) :
    modeSourceNorm s p (fluxSourceMass
      (fun i j => rateFluxModes a H W (j,i) - rateFluxModes a H' W' (j,i))) ≤
      fluxResidualConstant s * (b * dw + db * w) := by
  let D := b * dw + db * w
  refine (modeSourceNorm_fluxSourceMass_le hp (fun i j l =>
    ((rateFluxModes_measurable a hH hW (j,i) l).sub
      (rateFluxModes_measurable a hH' hW' (j,i) l)).aestronglyMeasurable)
    (A := (∑ j, fluxSlotConstant s j) * D) ?_).trans_eq ?_
  · intro i j
    refine (rateFluxModes_sub_bound hp hYoung a (j,i) hH hH' hW hW' hCfin hCfin' hWfin hWfin'
      hC hdC hu hdu).trans ?_
    calc
      _ = fluxSlotConstant s (j,i) * D := by simp only [fluxSlotConstant, Finset.sum_mul, D]
      _ ≤ _ := mul_le_mul_left (Finset.single_le_sum (f := fluxSlotConstant s)
        (fun _ _ => bot_le) (Finset.mem_univ (j,i))) _
  · exact (mul_assoc _ _ _).symm

/-- Common source bounds for the change of the actual residual under
changes of both the coefficients and the rate inputs. -/
theorem rateResidualDifferenceBudgets {s : ℕ} (c : Constants) {r : ℝ≥0} {K : ℝ≥0∞}
    {a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ}
    (ha : ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j))
    {H H' : ValueIndex → ModeDensity} {W W' : RateIndex → ModeDensity} {h dh w dw : ℝ≥0∞}
    (hH : ∀ i l, Measurable (H i l)) (hH' : ∀ i l, Measurable (H' i l))
    (hW : ∀ i l, Measurable (W i l)) (hW' : ∀ i l, Measurable (W' i l))
    (hVal : ∀ i, modeSourceNorm s 1 (H i) ≤ h) (hVal' : ∀ i, modeSourceNorm s 1 (H' i) ≤ h)
    (hdVal : ∀ i, modeSourceNorm s 1 (H i - H' i) ≤ dh) (hh : h < ∞) (hK : K < ∞) (hw : w < ∞)
    (hEval : ‖(auxFourierNormalization : ℂ)‖ₑ * h ≤ (r : ℝ≥0∞))
    (hTaylor : 2 * normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞))
    (h₁ : ∀ i, modeSourceNorm s 1 (W i) ≤ w) (h₂ : ∀ i, modeSourceNorm s 2 (W i) ≤ w)
    (h₁' : ∀ i, modeSourceNorm s 1 (W' i) ≤ w) (h₂' : ∀ i, modeSourceNorm s 2 (W' i) ≤ w)
    (hd₁ : ∀ i, modeSourceNorm s 1 (W i - W' i) ≤ dw) (hd₂ : ∀ i, modeSourceNorm s 2 (W i - W' i) ≤ dw) :
    let G := tupleSourceMass (rateValueModes c a H W - rateValueModes c a H' W')
    let F := fluxSourceMass (fun i j => rateFluxModes a H W (j,i) - rateFluxModes a H' W' (j,i))
    let B := valueResidualConstant c s (K * h + 1) * (w * dw + dw * w + K * dh * (w * w))
    let A := fluxResidualConstant s * (K * h * dw + K * dh * w)
    (modeSourceNorm s 1 G ≤ B) ∧ (modeSourceNorm s 2 G ≤ B) ∧ (modeSourceNorm s ∞ G ≤ B) ∧
    (modeSourceNorm s 1 F ≤ A) ∧ (modeSourceNorm s 2 F ≤ A) := by
  have hTaylor₁ : normalizedProductConstant s * ((Fintype.card ValueIndex : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞) := by
    refine (le_mul_of_one_le_left bot_le (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans ?_
    rwa [← mul_assoc]
  have hc (j : RateCoefficientIndex) : modeSourceNorm s 1 (modeTaylorSeries (a j) H) ≤ K * h :=
    ((ha j).1 H h hH hVal hh hEval hTaylor₁).2.1
  have hc' (j : RateCoefficientIndex) : modeSourceNorm s 1 (modeTaylorSeries (a j) H') ≤ K * h :=
    ((ha j).1 H' h hH' hVal' hh hEval hTaylor₁).2.1
  have hd (j : RateCoefficientIndex) :
    modeSourceNorm s 1 (modeTaylorSeries (a j) H - modeTaylorSeries (a j) H') ≤ K * dh :=
    (ha j).2 H H' h dh hH hH' hVal hVal' hdVal hh hTaylor
  have hcf (j) := (hc j).trans_lt (ENNReal.mul_lt_top hK hh)
  have hcf' (j) := (hc' j).trans_lt (ENNReal.mul_lt_top hK hh)
  have hWf (j) := (h₁ j).trans_lt hw
  have hWf' (j) := (h₁' j).trans_lt hw
  have hg {p q t : ℝ≥0∞} (ht : 1 ≤ t) (hI : ModeYoungBound s p q t) (hO : ModeYoungBound s 1 t t)
      (hp : ∀ i, modeSourceNorm s p (W i) ≤ w) (hp' : ∀ i, modeSourceNorm s p (W' i) ≤ w)
      (hq' : ∀ i, modeSourceNorm s q (W' i) ≤ w)
      (hdp : ∀ i, modeSourceNorm s p (W i - W' i) ≤ dw)
      (hdq : ∀ i, modeSourceNorm s q (W i - W' i) ≤ dw) :=
    valueResidualDifferenceMass_bound ht hI hO c a hH hH' hW hW'
      (fun j i k => hcf (.inr (j,i,k))) (fun j i k => hcf' (.inr (j,i,k))) hWf hWf'
      (fun j i k => hc (.inr (j,i,k))) (fun j i k => hd (.inr (j,i,k))) hp hp' hq' hdp hdq
  have hf {p : ℝ≥0∞} (hp : 1 ≤ p) (hY : ModeYoungBound s 1 p p)
      (hp' : ∀ i, modeSourceNorm s p (W' i) ≤ w)
      (hdp : ∀ i, modeSourceNorm s p (W i - W' i) ≤ dw) :=
    fluxResidualDifferenceMass_bound hp hY a hH hH' hW hW'
      (fun i k => hcf (.inl (i,k))) (fun i k => hcf' (.inl (i,k))) hWf hWf'
      (fun i k => hc (.inl (i,k))) (fun i k => hd (.inl (i,k))) hp' hdp
  exact ⟨hg le_rfl (normalizedModeYoung_L1 s) (normalizedModeYoung_L1 s) h₁ h₁' h₁' hd₁ hd₁,
    hg (by norm_num) (normalizedModeYoung_L2 s) (normalizedModeYoung_L2 s) h₁ h₁' h₂' hd₁ hd₂,
    hg le_top (normalizedModeYoung_Linfty s) (normalizedModeYoung_L1_Linfty s) h₂ h₂' h₂' hd₂ hd₂,
    hf le_rfl (normalizedModeYoung_L1 s) h₁' hd₁,
    hf (by norm_num) (normalizedModeYoung_L2 s) h₂' hd₂⟩

end QG.Scalar.Geometry.AuxiliaryPrice
