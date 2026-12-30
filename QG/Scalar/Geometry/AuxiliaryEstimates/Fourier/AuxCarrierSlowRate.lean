import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowFree
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCauchyRateFamily

/-! Initial slow-rate estimates for analytic finite families of Cauchy rates. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private def dividedMap (Q : ℝ) : ModeDensity →ₗ[ℂ] ModeDensity where
  toFun := carrierDividedMode Q
  map_add' f g := by funext l x; simp [carrierDividedMode, mul_add]
  map_smul' a f := by funext l x; simp [carrierDividedMode, mul_left_comm]

private def meanMap : ModeDensity →ₗ[ℂ] ModeDensity where
  toFun := carrierMeanMode
  map_add' f g := by
    funext l x
    by_cases hl : l = 0 <;> simp [carrierMeanMode, hl]
  map_smul' a f := by
    funext l x
    by_cases hl : l = 0 <;> simp [carrierMeanMode, hl]

/-- Bounds for the divided rate at order 45 and the phase average at order
44 in the corresponding weighted harmonic norm. -/
def CarrierSlowBound (Q : ℝ) (p : ℝ≥0∞) (f : ModeDensity) (b : ℝ≥0∞) : Prop :=
  modeSourceNorm 45 p (dividedMap Q f) ≤ b ∧ modeSourceNorm 44 p (meanMap f) ≤ b

theorem carrierSlowBound_iff {Q p f b} : CarrierSlowBound Q p f b ↔
    modeSourceNorm 45 p (carrierDividedMode Q f) ≤ b ∧ modeSourceNorm 44 p (carrierMeanMode f) ≤ b :=
  Iff.rfl

theorem CarrierSlowBound.congr {Q p f g b} (hf : CarrierSlowBound Q p f b)
    (he : ∀ l, f l =ᵐ[volume] g l) : CarrierSlowBound Q p g b := by
  have hd (l : ℤ) : carrierDividedMode Q f l =ᵐ[volume] carrierDividedMode Q g l :=
    (he l).mono fun x hx => by simp only [carrierDividedMode, hx]
  have hm (l : ℤ) : carrierMeanMode f l =ᵐ[volume] carrierMeanMode g l := by
    by_cases hl : l = 0
    · simpa only [carrierMeanMode, hl, ite_true] using he l
    · simp [carrierMeanMode, hl]
  rw [carrierSlowBound_iff, ← modeSourceNorm_congr_ae hd, ← modeSourceNorm_congr_ae hm]
  exact hf

/-- Common slow-rate price for the order-45 initial auxiliary graph. The
quadratic input prices absorb the configuration times rate correction. -/
def initialCarrierSlowPrice (c : Constants) (B L S : ℝ) : ℝ≥0∞ :=
  (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2) +
    affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)) *
    (1 + freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
      affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2))

private theorem CarrierSlowBound.of_rate {Q p f b} (hm : ∀ l, Measurable (f l))
    (h : modeSourceNorm 45 p f ≤ b) : CarrierSlowBound Q p f b :=
  ⟨(modeSourceNorm_divided_le Q 45 p hm).trans h,
    (modeSourceNorm_mean_le 44 p hm).trans ((modeSourceNorm_order_mono (by decide : 44 ≤ 45) p f).trans h)⟩

private theorem CarrierSlowBound.add {Q p f g b d} (hp : 1 ≤ p)
    (hf : CarrierSlowBound Q p f b) (hg : CarrierSlowBound Q p g d) :
    CarrierSlowBound Q p (f + g) (b + d) := by
  constructor
  · rw [map_add]
    exact (modeSourceNorm_add_le 45 hp _ _).trans (add_le_add hf.1 hg.1)
  · rw [map_add]
    exact (modeSourceNorm_add_le 44 hp _ _).trans (add_le_add hf.2 hg.2)

private theorem CarrierSlowBound.sum_smul {ι : Type*} [Fintype ι] {Q p b}
    (hp : 1 ≤ p) (F : ι → ModeDensity) (a : ι → ℂ) (h : ∀ i, CarrierSlowBound Q p (F i) b) :
    CarrierSlowBound Q p (∑ i, a i • F i) ((∑ i, ‖a i‖ₑ) * b) := by
  have pr (s : ℕ) (L : ModeDensity →ₗ[ℂ] ModeDensity) (hL : ∀ i, modeSourceNorm s p (L (F i)) ≤ b) :
      modeSourceNorm s p (L (∑ i, a i • F i)) ≤ (∑ i, ‖a i‖ₑ) * b := by
    rw [map_sum, Finset.sum_mul]
    simp only [map_smul]
    refine (modeSourceNorm_sum_le Finset.univ s hp _).trans (Finset.sum_le_sum fun i _ => ?_)
    change modeSourceNorm s p (fun l k => a i * L (F i) l k) ≤ _
    rw [modeSourceNorm_const_mul]
    exact mul_le_mul_right (hL i) _
  exact ⟨pr 45 (dividedMap Q) (fun i => (h i).1), pr 44 meanMap (fun i => (h i).2)⟩

private theorem carrierSlowBound_affine (c : Constants) {S Q B L : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) {z : AuxiliaryModeGraph Q} (hPrice : ‖z‖ ≤ L * weakScale S ^ 2)
    {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (i : RateIndex) :
    CarrierSlowBound Q p (affineCarrierRates 45 (carrierFreeRates c Q u) z i)
      (freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
        affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)) := by
  have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  have hf := carrierFreeRates_slowBudgets c hu hp i
  have hz : ‖z‖ₑ ≤ ENNReal.ofReal (L * weakScale S ^ 2) := by
    simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hPrice
  let W := affineCarrierRates 45 (0 : RateIndex → ModeDensity) z i
  have hW : ∀ l, Measurable (W l) := affineCarrierRates_measurable (fun j l => measurable_const) _ _
  have hn : modeSourceNorm 45 p W ≤ affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2) := by
    have hZero : modeSourceNorm 45 p (0 : ModeDensity) = 0 := by
      have he (l : ℤ) : weightedMode 45 0 l = 0 := by funext x; simp [weightedMode]
      simp [modeSourceNorm, he]
    simpa only [Pi.zero_apply, hZero, zero_add] using
      ((affineCarrierRates_bound (s := 45) (W := 0) z i hp).trans (add_le_add le_rfl (mul_le_mul_right hz _)))
  have hSplit : affineCarrierRates 45 (carrierFreeRates c Q u) z i = carrierFreeRates c Q u i + W := by
    simp [affineCarrierRates, W]
  rw [hSplit]
  exact CarrierSlowBound.add hp' hf (.of_rate hW hn)

private theorem rawScaledRate_norm_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a : ι → ℂ) (W : ι → ModeDensity) (b : ℝ≥0∞)
    (hW : ∀ i, modeSourceNorm 45 p (W i) ≤ b) :
    modeSourceNorm 45 p (∑ i, a i • W i) ≤ (∑ i, ‖a i‖ₑ) * b := by
  rw [Finset.sum_mul]
  refine (modeSourceNorm_sum_le Finset.univ 45 hp _).trans (Finset.sum_le_sum fun i _ => ?_)
  change modeSourceNorm 45 p (fun l k => a i * W i l k) ≤ _
  rw [modeSourceNorm_const_mul]
  exact mul_le_mul_right (hW i) _

/-- Reconstruct the true rate using its flat linear part and its analytic
coefficient correction. Each slow norm has a quadratic initial price,
plus the product of the configuration price and the ordinary rate price. -/
theorem eventually_initialCarrier_cauchySlowRateFamily {κ : Type*} [Fintype κ] [Nonempty κ]
    (g : κ → RateIndex → (ValueIndex → ℝ) → ℝ)
    (hg : ∀ k j, AnalyticAt ℝ (g k j) 0) (c : Constants) (B L : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ S in atTop,
      ∀ (Q : ℝ) (u : CarrierData), CarrierInput S Q B u →
      ∀ z ∈ RealAuxiliaryModeGraph 45 Q, ‖z‖ ≤ L * weakScale S ^ 2 →
      ∀ k, ∃ v : ModeDensity, (∀ l, Measurable (v l)) ∧ modeSourceNorm 45 1 v < ∞ ∧
        (∀ p : ℝ≥0∞, p = 1 ∨ p = 2 → CarrierSlowBound Q p v (C * initialCarrierSlowPrice c B L S)) ∧
        ∀ (t : ℝ) (y : Amp), SmoothEnergy y →
          (∀ i, position y i = alongCarrier Q t (u.q i) ∧ velocity y i = alongCarrier Q t (u.p i)) →
          ∀ x, let a := reconstructedAux Q (fun j => graphDensity 45 (z j)) t
            evalMode Q v t x = ((∑ j, g k j (densityValueOffset (baseDensityValues c y a x)) *
              (baseDensityRates c y a x).entry j : ℝ) : ℂ) := by
  let g₁ (i : κ) (j : RateIndex) := fun u => g i j u - g i j 0
  have hg₁ (i : κ) (j : RateIndex) : AnalyticAt ℝ (g₁ i j) 0 := (hg i j).fun_sub analyticAt_const
  obtain ⟨K, hK, hCorr⟩ := eventually_initialCarrier_cauchyRateCorrection g₁ hg₁
    (fun i j => sub_self (g i j 0)) c B L
  let d (i : κ) := ∑ j, ‖(g i j 0 : ℂ)‖ₑ
  let D := ∑ i, d i
  have hdTop (i : κ) : d i < ∞ := ENNReal.sum_lt_top.mpr (fun _ _ => enorm_lt_top)
  have hD : D < ∞ := ENNReal.sum_lt_top.mpr fun i _ => hdTop i
  let C := D + K
  refine ⟨C, ENNReal.add_lt_top.mpr ⟨hD, hK⟩, ?_⟩
  filter_upwards [hCorr] with S hS
  intro Q u hu z hz hPrice i
  obtain ⟨v, hm, hNorm, _, hRead⟩ := hS Q u hu z hz hPrice i
  let W := affineCarrierRates 45 (carrierFreeRates c Q u) z
  let a (j : RateIndex) : ℂ := g i j 0
  let P : ModeDensity := ∑ j, a j • W j
  let M := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
    affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)
  let b := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineValueConstant * ENNReal.ofReal (L * weakScale S ^ 2)
  let b' := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2) +
    affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)
  let bAll := b + affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)
  have hM : M < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top, ENNReal.mul_lt_top affineRateConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hb : b < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (freeCarrierConstant_lt_top c) ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top affineValueConstant_lt_top ENNReal.ofReal_lt_top⟩
  have hd : d i ≤ D := Finset.single_le_sum (f := d) (fun _ _ => bot_le) (Finset.mem_univ i)
  have hwm := affineCarrierRates_measurable (s := 45) (carrierFreeRates_measurable c Q u) z
  have hW (j : RateIndex) : modeSourceNorm 45 1 (W j) ≤ M := by
    have hh := (CarrierInput_freeBudgets (s := 45) le_rfl c hu).2.1 j
    have hzE : ‖z‖ₑ ≤ ENNReal.ofReal (L * weakScale S ^ 2) := by
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hPrice
    exact (affineCarrierRates_bound z j (Or.inl rfl)).trans (add_le_add hh (mul_le_mul_right hzE _))
  have hPmeas (l : ℤ) : Measurable (P l) := by
    have he : P l = fun x => ∑ j, a j * W j l x := by
      funext x
      simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact Finset.measurable_sum _ fun j _ => measurable_const.mul (hwm j l)
  have hP : modeSourceNorm 45 1 P < ∞ :=
    (rawScaledRate_norm_le le_rfl a W M hW).trans_lt (ENNReal.mul_lt_top (hdTop i) hM)
  have hv : modeSourceNorm 45 1 v < ∞ := (hNorm 1 (Or.inl rfl)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hb) hM)
  have hV := (modeSourceNorm_add_le 45 le_rfl P v).trans_lt (ENNReal.add_lt_top.mpr ⟨hP, hv⟩)
  refine ⟨P + v, fun l => (hPmeas l).add (hm l), hV, ?_, ?_⟩
  · intro p hp
    have hp' : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
    have hFlat : CarrierSlowBound Q p P (d i * b') :=
      CarrierSlowBound.sum_smul hp' W a (carrierSlowBound_affine c hu hPrice hp)
    have hVar : CarrierSlowBound Q p v (K * b * M) := .of_rate hm (hNorm p hp)
    have h := CarrierSlowBound.add hp' hFlat hVar
    have hbAll : b' ≤ bAll := add_le_add ((le_self_add : _ ≤ b)) le_rfl
    have hB : d i * b' + K * b * M ≤ C * bAll * (1 + M) := by
      calc
        _ ≤ D * bAll * (1 + M) + K * bAll * (1 + M) := add_le_add
          ((mul_le_mul' hd hbAll).trans (le_mul_of_one_le_right' le_self_add))
          (mul_le_mul' (mul_le_mul_right (show b ≤ bAll from le_self_add) K)
            (show M ≤ 1 + M from le_add_self))
        _ = _ := by simp only [C, add_mul]
    have hB' : d i * b' + K * b * M ≤ C * bAll *
        (1 + freeCarrierConstant c * ENNReal.ofReal (B * weakScale S) +
          affineRateConstant * ENNReal.ofReal (L * weakScale S ^ 2)) := by
      simpa only [M, add_assoc] using hB
    change CarrierSlowBound Q p (P + v) (_ * (_ * _))
    rw [← mul_assoc]
    exact ⟨h.1.trans hB', h.2.trans hB'⟩
  · intro t y hy hyread x
    obtain ⟨_, htW⟩ := evalMode_initialCarrier_affineSource (by decide : 1 ≤ 45) le_rfl c hu hz t hy hyread x
    let U : Fin 2 → ModeDensity := ![P, v]
    have hSum : evalMode Q (P + v) t x = evalMode Q P t x + evalMode Q v t x := by
      have hUM (j : Fin 2) (l : ℤ) : AEStronglyMeasurable (U j l) volume := by
        fin_cases j
        · exact (hPmeas l).aestronglyMeasurable
        · exact (hm l).aestronglyMeasurable
      have hUN (j : Fin 2) : modeSourceNorm 45 1 (U j) < ∞ := by fin_cases j; exact hP; exact hv
      simpa only [U, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        evalMode_sum U Q t x hUM hUN
    rw [hSum, hRead t y hy hyread x, show P = _ from rfl]
    rw [evalMode_sum (s := 45) (fun j => a j • W j) Q t x
      (fun j l => (measurable_const.mul (hwm j l)).aestronglyMeasurable) (fun j => ?_)]
    · have hmEval (j : RateIndex) : evalMode Q (a j • W j) t x = a j * evalMode Q (W j) t x :=
        evalMode_const_mul Q t x (a j) (W j)
      simp only [hmEval]
      simp only [W, htW, a, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        ← Complex.ofReal_add, g₁]
      congr 1
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · change modeSourceNorm 45 1 (fun l x => a j * W j l x) < ∞
      rw [modeSourceNorm_const_mul]
      exact ENNReal.mul_lt_top enorm_lt_top ((hW j).trans_lt hM)

end QG.Scalar.Geometry.AuxiliaryPrice
