import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientWitness
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxModeReality

/-! The initial value and flux loads in their periodic Fourier representation. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

theorem modeSourceNorm_const_mul (s : ℕ) (p : ℝ≥0∞) (c : ℂ) (f : ModeDensity) :
    modeSourceNorm s p (fun l k => c * f l k) = ‖c‖ₑ * modeSourceNorm s p f := by
  unfold modeSourceNorm
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  have he : weightedMode s (fun l k => c * f l k) l = c • weightedMode s f l := by
    funext k
    simp only [weightedMode, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [he, eLpNorm_const_smul]

theorem modeSourceNorm_sum_le {ι : Type*} (S : Finset ι) (s : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : ι → ModeDensity) : modeSourceNorm s p (∑ i ∈ S, f i) ≤ ∑ i ∈ S, modeSourceNorm s p (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hzero (l : ℤ) : weightedMode s 0 l = 0 := by funext k; simp [weightedMode]
    simp [modeSourceNorm, hzero]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (modeSourceNorm_add_le s hp (f i) _).trans (add_le_add_right ih _)

theorem evalMode_sum {ι : Type*} [Fintype ι] {s : ℕ} (f : ι → ModeDensity) (Q t : ℝ) (x : Space3)
    (hf : ∀ i l, AEStronglyMeasurable (f i l) volume) (hcost : ∀ i, modeSourceNorm s 1 (f i) < ∞) :
    evalMode Q (∑ i, f i) t x = ∑ i, evalMode Q (f i) t x := by
  have hs : (∑' i, modeSourceNorm s 1 (f i)) < ∞ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun i _ => hcost i
  have h : (∑ i, f i) = fun l k => ∑ i, f i l k := by funext l k; simp only [Finset.sum_apply]
  rw [h]
  simpa only [tsum_fintype] using evalMode_tsum s Q t x f hf hs

private theorem modeSourceNorm_add_finite {s : ℕ} {f g : ModeDensity}
    (hf : modeSourceNorm s 1 f < ∞) (hg : modeSourceNorm s 1 g < ∞) :
    modeSourceNorm s 1 (f + g) < ∞ := (modeSourceNorm_add_le s le_rfl f g).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)

private theorem evalMode_add {s : ℕ} {f g : ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ l, AEStronglyMeasurable (f l) volume) (hg : ∀ l, AEStronglyMeasurable (g l) volume)
    (hF : modeSourceNorm s 1 f < ∞) (hG : modeSourceNorm s 1 g < ∞) :
    evalMode Q (f + g) t x = evalMode Q f t x + evalMode Q g t x := by
  let F : Fin 2 → ModeDensity := ![f, g]
  have hF' (i : Fin 2) (l : ℤ) : AEStronglyMeasurable (F i l) volume := by
    fin_cases i
    · exact hf l
    · exact hg l
  have hcost (i : Fin 2) : modeSourceNorm s 1 (F i) < ∞ := by fin_cases i <;> assumption
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, F] using evalMode_sum F Q t x hF' hcost

private theorem evalMode_doubleSum {ι σ : Type*} [Fintype ι] [Fintype σ] {s : ℕ}
    (f : ι → σ → ModeDensity) (Q t : ℝ) (x : Space3) (hf : ∀ i j l, AEStronglyMeasurable (f i j l) volume)
    (hcost : ∀ i j, modeSourceNorm s 1 (f i j) < ∞) :
    evalMode Q (∑ i, ∑ j, f i j) t x = ∑ i, ∑ j, evalMode Q (f i j) t x := by
  rw [evalMode_sum (s := s) (fun i => ∑ j, f i j) Q t x]
  · exact Finset.sum_congr rfl fun i _ => evalMode_sum (f i) Q t x (hf i) (hcost i)
  · intro i l
    simp only [Finset.sum_apply]
    exact Finset.aestronglyMeasurable_sum _ fun j _ => hf i j l
  · intro i
    exact (modeSourceNorm_sum_le _ s le_rfl (f i)).trans_lt (ENNReal.sum_lt_top.mpr fun j _ => hcost i j)

def normalizedModeProduct (f g : ModeDensity) : ModeDensity :=
  fun l k => (auxFourierNormalization : ℂ) * modeProduct f g l k

theorem normalizedModeProduct_measurable {f g : ModeDensity} (hf : ∀ l, Measurable (f l))
    (hg : ∀ l, Measurable (g l)) (l : ℤ) : Measurable (normalizedModeProduct f g l) :=
  measurable_const.mul (modeProduct_measurable hf hg l)

theorem normalizedModeProduct_eval {s : ℕ} {f g : ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ l, AEStronglyMeasurable (f l) volume) (hg : ∀ l, AEStronglyMeasurable (g l) volume)
    (hF : modeSourceNorm s 1 f < ∞) (hG : modeSourceNorm s 1 g < ∞) :
    evalMode Q (normalizedModeProduct f g) t x = evalMode Q f t x * evalMode Q g t x := by
  obtain ⟨hfi, hfs⟩ := modeSourceNorm_L1_integrable hf hF
  obtain ⟨hgi, hgs⟩ := modeSourceNorm_L1_integrable hg hG
  exact (evalMode_const_mul Q t x _ (modeProduct f g)).trans (evalMode_modeProduct Q t x hfi hgi hfs hgs)

theorem normalizedModeProduct_L1 {s : ℕ} {f g : ModeDensity} (hf : ∀ l, Measurable (f l))
    (hg : ∀ l, Measurable (g l)) :
    modeSourceNorm s 1 (normalizedModeProduct f g) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) *
        (modeSourceNorm s 1 f * modeSourceNorm s 1 g) := by
  unfold normalizedModeProduct
  rw [modeSourceNorm_L1_const_mul s _ _ fun l => (modeProduct_measurable hf hg l).aestronglyMeasurable, mul_assoc]
  exact mul_le_mul_right (modeProduct_L1 hf hg) _

private theorem normalizedModeProduct_finite {s : ℕ} {f g : ModeDensity} (hf : ∀ l, Measurable (f l))
    (hg : ∀ l, Measurable (g l)) (hF : modeSourceNorm s 1 f < ∞) (hG : modeSourceNorm s 1 g < ∞) :
    modeSourceNorm s 1 (normalizedModeProduct f g) < ∞ :=
  (normalizedModeProduct_L1 hf hg).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) (ENNReal.mul_lt_top hF hG))

def rateValueModes (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (j : AuxiliarySlot) : ModeDensity :=
  ∑ i, ∑ k,
    let rates := normalizedModeProduct (W i) (W k)
    let coefficient := modeTaylorSeries (a (.inr (j, i, k))) H
    (fun l x => (rateEntryVariation c flatValues j i k : ℂ) * rates l x) +
      normalizedModeProduct coefficient rates

def rateFluxModes (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    (H : ValueIndex → ModeDensity) (W : RateIndex → ModeDensity) (j : AuxiliarySlot × Axis) : ModeDensity :=
  ∑ i, ∑ k,
    let coefficient := modeTaylorSeries (a (.inl (i, k))) H
    let rates := fun l x => (rateGradientEntry j i : ℂ) * W k l x + (rateGradientEntry j k : ℂ) * W i l x
    normalizedModeProduct coefficient rates

set_option maxHeartbeats 1000000 in
theorem evalMode_rateValueModes {s : ℕ} (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} (j : AuxiliarySlot) (Q t : ℝ) (x : Space3)
    (z : ValueIndex → ℝ) (D : DensityRates) (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inr (j, i, k))) H) < ∞)
    (hW' : ∀ i, modeSourceNorm s 1 (W i) < ∞)
    (hEvalC : ∀ i k, (rateEntryVariation c flatValues j i k : ℂ) +
      evalMode Q (modeTaylorSeries (a (.inr (j, i, k))) H) t x =
        rateEntryVariation c (perturbValues (valueCoordinateMap z)) j i k)
    (hEvalW : ∀ i, evalMode Q (W i) t x = (D.entry i : ℂ)) :
    evalMode Q (rateValueModes c a H W j) t x =
      (valueSource c (perturbValues (valueCoordinateMap z)) D D j : ℂ) := by
  let rates i k := normalizedModeProduct (W i) (W k)
  let coefficient i k := modeTaylorSeries (a (.inr (j, i, k))) H
  let L i k : ModeDensity := fun l x => (rateEntryVariation c flatValues j i k : ℂ) * rates i k l x
  let R i k := normalizedModeProduct (coefficient i k) (rates i k)
  have hRates (i k : RateIndex) := normalizedModeProduct_measurable (hW i) (hW k)
  have hRates' (i k : RateIndex) := normalizedModeProduct_finite (hW i) (hW k) (hW' i) (hW' k)
  have hCoeff (i k : RateIndex) := modeTaylorSeries_measurable (a (.inr (j, i, k))) hH
  have hL (i k : RateIndex) (l : ℤ) : Measurable (L i k l) := measurable_const.mul (hRates i k l)
  have hR (i k : RateIndex) := normalizedModeProduct_measurable (hCoeff i k) (hRates i k)
  have hL' (i k : RateIndex) : modeSourceNorm s 1 (L i k) < ∞ := by
    dsimp only [L]
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top (by simp) (hRates' i k)
  have hR' (i k : RateIndex) := normalizedModeProduct_finite (hCoeff i k) (hRates i k) (hC i k) (hRates' i k)
  change evalMode Q (∑ i, ∑ k, (L i k + R i k)) t x = _
  rw [evalMode_doubleSum (fun i k => L i k + R i k) Q t x
    (fun i k l => ((hL i k l).add (hR i k l)).aestronglyMeasurable)
    (fun i k => modeSourceNorm_add_finite (hL' i k) (hR' i k))]
  simp only [valueSource, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [evalMode_add Q t x (fun l => (hL i k l).aestronglyMeasurable) (fun l => (hR i k l).aestronglyMeasurable)
    (hL' i k) (hR' i k)]
  change evalMode Q (fun l x => (rateEntryVariation c flatValues j i k : ℂ) * rates i k l x) t x +
      evalMode Q (normalizedModeProduct (coefficient i k) (rates i k)) t x = _
  rw [evalMode_const_mul, normalizedModeProduct_eval Q t x (fun l => (hCoeff i k l).aestronglyMeasurable)
    (fun l => (hRates i k l).aestronglyMeasurable) (hC i k) (hRates' i k), ← add_mul]
  rw [show (rateEntryVariation c flatValues j i k : ℂ) + evalMode Q (coefficient i k) t x = _ from hEvalC i k]
  change _ * evalMode Q (normalizedModeProduct (W i) (W k)) t x = _
  rw [normalizedModeProduct_eval Q t x (fun l => (hW i l).aestronglyMeasurable)
    (fun l => (hW k l).aestronglyMeasurable) (hW' i) (hW' k), hEvalW, hEvalW, mul_assoc]

set_option maxHeartbeats 1000000 in
theorem evalMode_rateFluxModes {s : ℕ} (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} (j : AuxiliarySlot × Axis) (Q t : ℝ) (x : Space3)
    (z : ValueIndex → ℝ) (D : DensityRates) (hH : ∀ i l, Measurable (H i l)) (hW : ∀ i l, Measurable (W i l))
    (hC : ∀ i k, modeSourceNorm s 1 (modeTaylorSeries (a (.inl (i, k))) H) < ∞) (hW' : ∀ i, modeSourceNorm s 1 (W i) < ∞)
    (hEvalC : ∀ i k, evalMode Q (modeTaylorSeries (a (.inl (i, k))) H) t x =
      (rateEntry c (perturbValues (valueCoordinateMap z)) i k - rateEntry c flatValues i k : ℝ))
    (hEvalW : ∀ i, evalMode Q (W i) t x = (D.entry i : ℂ)) :
    evalMode Q (rateFluxModes a H W j) t x = (fluxSource c (perturbValues (valueCoordinateMap z)) D j : ℂ) := by
  let coefficient i k := modeTaylorSeries (a (.inl (i, k))) H
  let L i k : ModeDensity := fun l x => (rateGradientEntry j i : ℂ) * W k l x
  let R i k : ModeDensity := fun l x => (rateGradientEntry j k : ℂ) * W i l x
  let term i k := normalizedModeProduct (coefficient i k) (L i k + R i k)
  have hCoeff (i k : RateIndex) := modeTaylorSeries_measurable (a (.inl (i, k))) hH
  have hL (i k : RateIndex) (l : ℤ) : Measurable (L i k l) := measurable_const.mul (hW k l)
  have hR (i k : RateIndex) (l : ℤ) : Measurable (R i k l) := measurable_const.mul (hW i l)
  have hs (i k : RateIndex) (l : ℤ) : Measurable ((L i k + R i k) l) := (hL i k l).add (hR i k l)
  have hL' (i k : RateIndex) : modeSourceNorm s 1 (L i k) < ∞ := by
    dsimp only [L]
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top (by simp) (hW' k)
  have hR' (i k : RateIndex) : modeSourceNorm s 1 (R i k) < ∞ := by
    dsimp only [R]
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top (by simp) (hW' i)
  have hs' (i k : RateIndex) := modeSourceNorm_add_finite (hL' i k) (hR' i k)
  change evalMode Q (∑ i, ∑ k, term i k) t x = _
  rw [evalMode_doubleSum term Q t x (fun i k l => (normalizedModeProduct_measurable (hCoeff i k) (hs i k) l).aestronglyMeasurable)
    (fun i k => normalizedModeProduct_finite (hCoeff i k) (hs i k) (hC i k) (hs' i k))]
  simp only [fluxSource, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [show evalMode Q (term i k) t x = evalMode Q (coefficient i k) t x * evalMode Q (L i k + R i k) t x from
    normalizedModeProduct_eval Q t x (fun l => (hCoeff i k l).aestronglyMeasurable)
      (fun l => (hs i k l).aestronglyMeasurable) (hC i k) (hs' i k),
    show evalMode Q (coefficient i k) t x = _ from hEvalC i k,
    evalMode_add Q t x (fun l => (hL i k l).aestronglyMeasurable) (fun l => (hR i k l).aestronglyMeasurable)
      (hL' i k) (hR' i k)]
  dsimp only [L, R]
  rw [evalMode_const_mul, evalMode_const_mul, hEvalW, hEvalW, mul_comm (rateGradientEntry j k : ℂ)]

theorem normalizedModeProduct_reality {f g : ModeDensity} (hf : ModeConjugateSymmetric f)
    (hg : ModeConjugateSymmetric g) : ModeConjugateSymmetric (normalizedModeProduct f g) :=
  modeRealScale_reality (modeProduct_reality hf hg) auxFourierNormalization

theorem modeConjugateSymmetric_add {f g : ModeDensity} (hf : ModeConjugateSymmetric f)
    (hg : ModeConjugateSymmetric g) : ModeConjugateSymmetric (f + g) := by
  intro l
  filter_upwards [hf l, hg l] with k h₁ h₂
  simp only [Pi.add_apply, star_add, h₁, h₂]

theorem modeConjugateSymmetric_sum {ι : Type*} (S : Finset ι) {f : ι → ModeDensity}
    (hf : ∀ i ∈ S, ModeConjugateSymmetric (f i)) : ModeConjugateSymmetric (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ModeConjugateSymmetric]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact modeConjugateSymmetric_add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem rateValueModes_reality (c : Constants) (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} (j : AuxiliarySlot)
    (hH : ∀ i, ModeConjugateSymmetric (H i)) (hW : ∀ i, ModeConjugateSymmetric (W i)) :
    ModeConjugateSymmetric (rateValueModes c a H W j) := by
  unfold rateValueModes
  apply modeConjugateSymmetric_sum
  intro i _
  apply modeConjugateSymmetric_sum
  intro k _
  have hp := normalizedModeProduct_reality (hW i) (hW k)
  exact modeConjugateSymmetric_add (modeRealScale_reality hp _) <|
    normalizedModeProduct_reality (modeTaylorSeries_reality _ hH) hp

theorem rateFluxModes_reality (a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ)
    {H : ValueIndex → ModeDensity} {W : RateIndex → ModeDensity} (j : AuxiliarySlot × Axis)
    (hH : ∀ i, ModeConjugateSymmetric (H i)) (hW : ∀ i, ModeConjugateSymmetric (W i)) :
    ModeConjugateSymmetric (rateFluxModes a H W j) := by
  unfold rateFluxModes
  apply modeConjugateSymmetric_sum
  intro i _
  apply modeConjugateSymmetric_sum
  intro k _
  exact normalizedModeProduct_reality (modeTaylorSeries_reality _ hH) <|
    modeConjugateSymmetric_add (modeRealScale_reality (hW k) _) (modeRealScale_reality (hW i) _)

end QG.Scalar.Geometry.AuxiliaryPrice
