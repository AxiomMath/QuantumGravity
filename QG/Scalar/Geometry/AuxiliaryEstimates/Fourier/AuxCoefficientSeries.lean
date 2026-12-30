import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxModeMonomial
import Mathlib.Analysis.Analytic.Basic

/-! The positive-degree part of a coordinate power series lifted to Fourier densities. -/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

abbrev TaylorWord (ι : Type*) := Σ n : ℕ, Fin (n + 1) → ι

def modeTaylorTerm {ι : Type*} (a : TaylorWord ι → ℝ) (f : ι → ModeDensity) (w : TaylorWord ι) :
    ModeDensity := fun l k => (a w : ℂ) * modeMonomial w.1 (fun i => f (w.2 i)) l k

def modeTaylorSeries {ι : Type*} (a : TaylorWord ι → ℝ) (f : ι → ModeDensity) : ModeDensity :=
  fun l k => ∑' w, modeTaylorTerm a f w l k

def modeTaylorMajorant {ι : Type*} (s : ℕ) (a : TaylorWord ι → ℝ) (f : ι → ModeDensity)
    (w : TaylorWord ι) : ℝ≥0∞ :=
  ‖(a w : ℂ)‖ₑ * ((‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) ^ w.1 *
    ∏ i, modeSourceNorm s 1 (f (w.2 i)))

private theorem modeTaylorTerm_measurable {ι : Type*} (a : TaylorWord ι → ℝ) {f : ι → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) (w : TaylorWord ι) (l : ℤ) :
    Measurable (modeTaylorTerm a f w l) :=
  measurable_const.mul (modeMonomial_measurable (fun i => hf (w.2 i)) l)

theorem modeTaylorSeries_measurable {ι : Type*} [Fintype ι] (a : TaylorWord ι → ℝ) {f : ι → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) (l : ℤ) : Measurable (modeTaylorSeries a f l) :=
  Measurable.tsum fun w => modeTaylorTerm_measurable a hf w l

private theorem modeTaylorTerm_L1 {ι : Type*} (s : ℕ) (a : TaylorWord ι → ℝ) {f : ι → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) (w : TaylorWord ι) :
    modeSourceNorm s 1 (modeTaylorTerm a f w) ≤ modeTaylorMajorant s a f w := by
  unfold modeTaylorTerm modeTaylorMajorant
  rw [modeSourceNorm_L1_const_mul s _ _ (fun l =>
    (modeMonomial_measurable (fun i => hf (w.2 i)) l).aestronglyMeasurable)]
  exact mul_le_mul_right (modeMonomial_L1 (fun i => hf (w.2 i))) _

theorem modeTaylorSeries_L1 {ι : Type*} [Fintype ι] (s : ℕ) (a : TaylorWord ι → ℝ) {f : ι → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) :
    modeSourceNorm s 1 (modeTaylorSeries a f) ≤ ∑' w, modeTaylorMajorant s a f w :=
  (modeSourceNorm_tsum_L1 s (modeTaylorTerm a f) (fun w l =>
    (modeTaylorTerm_measurable a hf w l).aestronglyMeasurable)).trans
      (ENNReal.tsum_le_tsum (modeTaylorTerm_L1 s a hf))

theorem modeTaylorMajorant_bound {ι : Type*} [Fintype ι] (s : ℕ) (a : TaylorWord ι → ℝ)
    {f : ι → ModeDensity} (M : ℕ → ℝ≥0∞) {h r : ℝ≥0∞}
    (hf : ∀ i, modeSourceNorm s 1 (f i) ≤ h)
    (ha : ∀ n (w : Fin (n + 1) → ι), ‖(a ⟨n, w⟩ : ℂ)‖ₑ ≤ M n)
    (hr : (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) *
      ((Fintype.card ι : ℝ≥0∞) * h) ≤ r) :
    (∑' w, modeTaylorMajorant s a f w) ≤ (Fintype.card ι : ℝ≥0∞) * h * ∑' n, M n * r ^ n := by
  classical
  let C := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)
  let N := (Fintype.card ι : ℝ≥0∞)
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have hw (w : Fin (n + 1) → ι) : modeTaylorMajorant s a f ⟨n, w⟩ ≤ M n * (C ^ n * h ^ (n + 1)) := by
    unfold modeTaylorMajorant
    apply mul_le_mul' (ha n w) (mul_le_mul_right ?_ _)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hf (w i)))
  refine (ENNReal.tsum_le_tsum hw).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  change N ^ (n + 1) * (M n * (C ^ n * h ^ (n + 1))) ≤ N * h * (M n * r ^ n)
  have hp : C ^ n * (N ^ n * h ^ n) ≤ r ^ n := by
    rw [← mul_pow N h, ← mul_pow C (N * h)]
    exact pow_le_pow_left' hr _
  rw [pow_succ N, pow_succ h]
  calc
    _ = N * h * (M n * (C ^ n * (N ^ n * h ^ n))) := by ac_rfl
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hp _) _

set_option maxHeartbeats 1000000 in
theorem modeTaylorSeries_sub_L1 {ι : Type*} [Fintype ι] (s : ℕ) (a : TaylorWord ι → ℝ)
    {f g : ι → ModeDensity} (M : ℕ → ℝ≥0∞) {h r d : ℝ≥0∞}
    (hf : ∀ i l, Measurable (f i l)) (hg : ∀ i l, Measurable (g i l))
    (hf' : ∀ i, modeSourceNorm s 1 (f i) ≤ h) (hg' : ∀ i, modeSourceNorm s 1 (g i) ≤ h)
    (hd : ∀ i, modeSourceNorm s 1 (f i - g i) ≤ d) (hh : h < ∞)
    (ha : ∀ n (w : Fin (n + 1) → ι), ‖(a ⟨n, w⟩ : ℂ)‖ₑ ≤ M n)
    (hr : 2 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) *
      ((Fintype.card ι : ℝ≥0∞) * h) ≤ r) (hM : (∑' n, M n * r ^ n) < ∞) :
    modeSourceNorm s 1 (modeTaylorSeries a f - modeTaylorSeries a g) ≤
      (Fintype.card ι : ℝ≥0∞) * d * ∑' n, M n * r ^ n := by
  classical
  let C := ‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)
  let N := (Fintype.card ι : ℝ≥0∞)
  have hs : C * (N * h) ≤ r := calc
    _ ≤ 2 * (C * (N * h)) := le_mul_of_one_le_left bot_le (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ r := hr
  have hsum {p : ι → ModeDensity} (hp : ∀ i l, Measurable (p i l))
      (hp' : ∀ i, modeSourceNorm s 1 (p i) ≤ h) :
      (∑' w, modeSourceNorm s 1 (modeTaylorTerm a p w)) < ∞ := by
    refine ((ENNReal.tsum_le_tsum (modeTaylorTerm_L1 s a hp)).trans
      (modeTaylorMajorant_bound s a M hp' ha hs)).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hh) hM
  have hdiff (n : ℕ) (w : Fin (n + 1) → ι) :
      modeSourceNorm s 1 (modeTaylorTerm a f ⟨n, w⟩ - modeTaylorTerm a g ⟨n, w⟩) ≤
        M n * (C ^ n * ((n + 1 : ℕ) : ℝ≥0∞) * h ^ n * d) := by
    let F := modeMonomial n (fun i => f (w i))
    let G := modeMonomial n (fun i => g (w i))
    have hF := modeMonomial_measurable (fun i => hf (w i))
    have hG := modeMonomial_measurable (fun i => hg (w i))
    have he : modeTaylorTerm a f ⟨n, w⟩ - modeTaylorTerm a g ⟨n, w⟩ =
        fun l k => (a ⟨n, w⟩ : ℂ) * (F - G) l k := by
      funext l k
      simp only [modeTaylorTerm, Pi.sub_apply, F, G, mul_sub]
    rw [he, modeSourceNorm_L1_const_mul s _ (F - G) (fun l => ((hF l).sub (hG l)).aestronglyMeasurable)]
    exact mul_le_mul' (ha n w) (modeMonomial_sub_L1 (fun i => hf (w i)) (fun i => hg (w i))
      (fun i => hf' (w i)) (fun i => hg' (w i)) (fun i => hd (w i)) hh)
  have hmain := modeSourceNorm_tsum_sub_le s (modeTaylorTerm a f) (modeTaylorTerm a g)
    (fun w l => (modeTaylorTerm_measurable a hf w l).aestronglyMeasurable)
    (fun w l => (modeTaylorTerm_measurable a hg w l).aestronglyMeasurable) (hsum hf hf') (hsum hg hg')
  refine hmain.trans ?_
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  refine (ENNReal.tsum_le_tsum (hdiff n)).trans ?_
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  change N ^ (n + 1) * (M n * (C ^ n * ((n + 1 : ℕ) : ℝ≥0∞) * h ^ n * d)) ≤ N * d * (M n * r ^ n)
  have hn : ((n + 1 : ℕ) : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := by
    exact_mod_cast (show n + 1 ≤ 2 ^ n by simpa using Nat.choose_succ_le_two_pow n 1)
  have hp : ((n + 1 : ℕ) : ℝ≥0∞) * (C * (N * h)) ^ n ≤ r ^ n :=
    (mul_le_mul_left hn _).trans (by rw [← mul_pow, ← mul_assoc]; exact pow_le_pow_left' hr _)
  rw [mul_pow C, mul_pow N] at hp
  rw [pow_succ N]
  calc
    _ = N * d * (M n * (((n + 1 : ℕ) : ℝ≥0∞) * (C ^ n * (N ^ n * h ^ n)))) := by ac_rfl
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hp _) _

theorem evalMode_modeTaylorSeries {ι : Type*} [Fintype ι] (s : ℕ) (a : TaylorWord ι → ℝ)
    {f : ι → ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ i l, Measurable (f i l)) (hcost : ∀ i, modeSourceNorm s 1 (f i) < ∞)
    (hmajorant : (∑' w, modeTaylorMajorant s a f w) < ∞) :
    evalMode Q (modeTaylorSeries a f) t x =
      ∑' w, (a w : ℂ) * ∏ i, evalMode Q (f (w.2 i)) t x := by
  have hm := (ENNReal.tsum_le_tsum (modeTaylorTerm_L1 s a hf)).trans_lt hmajorant
  refine (evalMode_tsum s Q t x (modeTaylorTerm a f) (fun w l =>
    (modeTaylorTerm_measurable a hf w l).aestronglyMeasurable) hm).trans ?_
  apply tsum_congr
  intro w
  change evalMode Q (fun l k => (a w : ℂ) * modeMonomial w.1 (fun i => f (w.2 i)) l k) t x = _
  rw [evalMode_const_mul, evalMode_modeMonomial Q t x
    (fun i => hf (w.2 i)) (fun i => hcost (w.2 i))]

def coordinateTaylorCoefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (w : TaylorWord ι) : ℝ :=
  p (w.1 + 1) (fun j => Pi.single (w.2 j) (1 : ℝ))

theorem coordinateTaylorCoefficient_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (w : TaylorWord ι) :
    ‖(coordinateTaylorCoefficient p w : ℂ)‖ₑ ≤ ‖p (w.1 + 1)‖ₑ := by
  simpa only [← ofReal_norm, Complex.norm_real] using ENNReal.ofReal_le_ofReal (show
      ‖coordinateTaylorCoefficient p w‖ ≤ ‖p (w.1 + 1)‖ by
    unfold coordinateTaylorCoefficient
    simpa only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using
      (p (w.1 + 1)).le_opNorm (fun j => Pi.single (w.2 j) (1 : ℝ)))

theorem coordinateTaylorCoefficient_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (z : ι → ℝ) (n : ℕ) :
    p (n + 1) (fun _ => z) = ∑ w : Fin (n + 1) → ι, coordinateTaylorCoefficient p ⟨n, w⟩ * ∏ j, z (w j) := by
  have hz : z = ∑ i : ι, z i • Pi.single i (1 : ℝ) := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · simp
    · intro i hij
      simp [Pi.single_eq_of_ne hij.symm]
  calc
    _ = p (n + 1) (fun _ => ∑ i : ι, z i • Pi.single i (1 : ℝ)) :=
      congrArg (p (n + 1)) (funext fun _ => hz)
    _ = ∑ w : Fin (n + 1) → ι, p (n + 1) (fun j => z (w j) • Pi.single (w j) (1 : ℝ)) :=
      (p (n + 1)).map_sum _
    _ = _ := by simp only [ContinuousMultilinearMap.map_smul_univ, coordinateTaylorCoefficient,
      smul_eq_mul, mul_comm]

private theorem formalTaylorTail_lt_top {ι : Type*} [Fintype ι] (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    {r : ℝ≥0} (hr₀ : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius) :
    (∑' n : ℕ, ‖p (n + 1)‖ₑ * (r : ℝ≥0∞) ^ n) < ∞ := by
  have hs := (p.summable_norm_mul_pow hrp).comp_injective (i := fun n : ℕ => n + 1)
    (fun _ _ he => Nat.add_right_cancel he)
  have hsum : Summable (fun n : ℕ => ‖p (n + 1)‖ * (r : ℝ) ^ n) := by
    refine (hs.mul_right ((r : ℝ)⁻¹)).congr fun n => ?_
    simp only [Function.comp_def, pow_succ, mul_assoc]
    rw [mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hr₀.ne'), mul_one]
  have he (n : ℕ) : ‖p (n + 1)‖ₑ * (r : ℝ≥0∞) ^ n = ENNReal.ofReal (‖p (n + 1)‖ * (r : ℝ) ^ n) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_pow r.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ofReal_norm]
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal (‖p (n + 1)‖ * (r : ℝ) ^ n) := tsum_congr he
    _ = ENNReal.ofReal (∑' n : ℕ, ‖p (n + 1)‖ * (r : ℝ) ^ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

theorem coordinateTaylorMajorant_lt_top {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {f : ι → ModeDensity} {h : ℝ≥0∞} {r : ℝ≥0}
    (hf : ∀ i, modeSourceNorm s 1 (f i) ≤ h) (hh : h < ∞)
    (hr : (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) *
      ((Fintype.card ι : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞)) (hr₀ : 0 < r) (hrp : (r : ℝ≥0∞) < p.radius) :
    (∑' w, modeTaylorMajorant s (coordinateTaylorCoefficient p) f w) < ∞ :=
  (modeTaylorMajorant_bound s (coordinateTaylorCoefficient p) (fun n => ‖p (n + 1)‖ₑ) hf
    (fun n w => coordinateTaylorCoefficient_bound p ⟨n, w⟩) hr).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hh) (formalTaylorTail_lt_top p hr₀ hrp))

theorem evalMode_formalTaylor {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℕ)
    {g : (ι → ℝ) → ℝ} {p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall g p 0 R) {z : ι → ℝ} (hz : z ∈ Metric.eball (0 : ι → ℝ) R)
    {f : ι → ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ i l, Measurable (f i l)) (hcost : ∀ i, modeSourceNorm s 1 (f i) < ∞)
    (heval : ∀ i, evalMode Q (f i) t x = (z i : ℂ))
    (hmajorant : (∑' w, modeTaylorMajorant s (coordinateTaylorCoefficient p) f w) < ∞) :
    (g 0 : ℂ) + evalMode Q (modeTaylorSeries (coordinateTaylorCoefficient p) f) t x = (g z : ℂ) := by
  let a := coordinateTaylorCoefficient p
  let term (w : TaylorWord ι) := evalMode Q (modeTaylorTerm a f w) t x
  have hb (w : TaylorWord ι) : ‖term w‖ₑ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ * modeTaylorMajorant s a f w :=
    (evalMode_enorm_le (s := s) Q t x (fun l => (modeTaylorTerm_measurable a hf w l).aestronglyMeasurable)).trans
      (mul_le_mul_right (modeTaylorTerm_L1 s a hf w) _)
  have ht : (∑' w, ‖term w‖ₑ) < ∞ := (ENNReal.tsum_le_tsum hb).trans_lt (by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by simp) hmajorant)
  have hs : Summable term := (by
    simpa only [toReal_enorm] using ENNReal.summable_toReal ht.ne : Summable (fun w => ‖term w‖)).of_norm
  have hEval : evalMode Q (modeTaylorSeries a f) t x = ∑' w, term w :=
    evalMode_tsum s Q t x (modeTaylorTerm a f) (fun w l =>
      (modeTaylorTerm_measurable a hf w l).aestronglyMeasurable)
      ((ENNReal.tsum_le_tsum (modeTaylorTerm_L1 s a hf)).trans_lt hmajorant)
  have hword (n : ℕ) (w : Fin (n + 1) → ι) : term ⟨n, w⟩ = (a ⟨n, w⟩ * ∏ j, z (w j) : ℝ) := by
    change evalMode Q (fun l k => (a ⟨n, w⟩ : ℂ) * modeMonomial n (fun j => f (w j)) l k) t x = _
    rw [evalMode_const_mul, evalMode_modeMonomial Q t x (fun i => hf (w i)) (fun i => hcost (w i))]
    simp only [heval, Complex.ofReal_mul, Complex.ofReal_prod]
  have hT : HasSum (fun n => p n fun _ => z) (g z) := by simpa only [zero_add] using hp.hasSum hz
  have h₀ : p 0 (fun _ => z) = g 0 := hp.coeff_zero _
  have he : (g z : ℂ) = (g 0 : ℂ) + ∑' n : ℕ, (↑(p (n + 1) (fun _ => z)) : ℂ) := by
    have hs : HasSum (fun n => (↑(p n (fun _ => z)) : ℂ)) (g z : ℂ) := Complex.hasSum_ofReal.mpr hT
    simpa only [h₀] using (hs.tsum_eq.symm.trans hs.summable.tsum_eq_zero_add)
  rw [hEval, hs.tsum_sigma, he]
  congr 1
  apply tsum_congr
  intro n
  rw [tsum_fintype, coordinateTaylorCoefficient_expand, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun w _ => hword n w

def ModeSubstitutionAt {ι : Type*} [Fintype ι] (s : ℕ) (g : (ι → ℝ) → ℝ)
    (r : ℝ≥0) (K : ℝ≥0∞) (a : TaylorWord ι → ℝ) : Prop :=
      (∀ (f : ι → ModeDensity) (h : ℝ≥0∞), (∀ i l, Measurable (f i l)) →
        (∀ i, modeSourceNorm s 1 (f i) ≤ h) → h < ∞ →
        ‖(auxFourierNormalization : ℂ)‖ₑ * h ≤ (r : ℝ≥0∞) →
        (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) *
          ((Fintype.card ι : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞) →
          (∀ l, Measurable (modeTaylorSeries a f l)) ∧ modeSourceNorm s 1 (modeTaylorSeries a f) ≤ K * h ∧
          ∀ (Q t : ℝ) (x : Space3) (z : ι → ℝ),
            (∀ i, evalMode Q (f i) t x = (z i : ℂ)) →
            (g 0 : ℂ) + evalMode Q (modeTaylorSeries a f) t x = (g z : ℂ)) ∧
      (∀ (f f' : ι → ModeDensity) (h d : ℝ≥0∞),
        (∀ i l, Measurable (f i l)) → (∀ i l, Measurable (f' i l)) →
        (∀ i, modeSourceNorm s 1 (f i) ≤ h) → (∀ i, modeSourceNorm s 1 (f' i) ≤ h) →
        (∀ i, modeSourceNorm s 1 (f i - f' i) ≤ d) → h < ∞ →
        2 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) *
          ((Fintype.card ι : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞) →
        modeSourceNorm s 1 (modeTaylorSeries a f - modeTaylorSeries a f') ≤ K * d)

def HasModeSubstitution {ι : Type*} [Fintype ι] (s : ℕ) (g : (ι → ℝ) → ℝ) : Prop :=
  ∃ r : ℝ≥0, 0 < r ∧ ∃ K : ℝ≥0∞, K < ∞ ∧ ∃ a : TaylorWord ι → ℝ, ModeSubstitutionAt s g r K a

theorem analyticMode_substitution {ι : Type*} [Fintype ι] (s : ℕ) {g : (ι → ℝ) → ℝ}
    (hAnalytic : AnalyticAt ℝ g 0) : HasModeSubstitution s g := by
  classical
  unfold HasModeSubstitution
  obtain ⟨p, R, hp⟩ := hAnalytic
  obtain ⟨r, hr₀, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr : 0 < r := by exact_mod_cast hr₀
  let M (n : ℕ) := ‖p (n + 1)‖ₑ
  let C := ∑' n : ℕ, M n * (r : ℝ≥0∞) ^ n
  have hC : C < ∞ := formalTaylorTail_lt_top p hr (hrR.trans_le hp.r_le)
  let N := (Fintype.card ι : ℝ≥0∞)
  let a := coordinateTaylorCoefficient p
  refine ⟨r, hr, N * C, ENNReal.mul_lt_top (by simp [N]) hC, a, ?_, ?_⟩
  swap
  · intro f f' h d hf hf' hm hm' hd hh hsmall
    exact (modeTaylorSeries_sub_L1 s a M hf hf' hm hm' hd hh
      (fun n w => coordinateTaylorCoefficient_bound p ⟨n, w⟩) hsmall hC).trans_eq (by
        change N * d * C = N * C * d
        ac_rfl)
  intro f h hf hm hh hsmall hsmall'
  have hB : (∑' w, modeTaylorMajorant s a f w) ≤ N * h * C :=
    modeTaylorMajorant_bound s a M hm (fun n w => coordinateTaylorCoefficient_bound p ⟨n, w⟩) hsmall'
  have hBfinite : (∑' w, modeTaylorMajorant s a f w) < ∞ :=
    hB.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp [N]) hh) hC)
  refine ⟨modeTaylorSeries_measurable a hf, (modeTaylorSeries_L1 s a hf).trans (hB.trans_eq ?_), ?_⟩
  · ac_rfl
  · intro Q t x z hz
    have hcomponent (i : ι) : ‖z i‖ ≤ (r : ℝ) := by
      apply ENNReal.ofReal_le_coe.mp
      rw [← Complex.norm_real, ofReal_norm, ← hz i]
      exact (evalMode_enorm_le (s := s) Q t x (fun l => (hf i l).aestronglyMeasurable)).trans
        ((mul_le_mul_right (hm i) _).trans hsmall)
    have hzNorm : ‖z‖ ≤ (r : ℝ) := (pi_norm_le_iff_of_nonneg r.coe_nonneg).mpr hcomponent
    have hzBall : z ∈ Metric.eball (0 : ι → ℝ) R := by
      rw [mem_eball_zero_iff]
      exact (ENNReal.coe_le_coe.mpr hzNorm).trans_lt hrR
    exact evalMode_formalTaylor s hp hzBall Q t x hf (fun i => (hm i).trans_lt hh) hz hBfinite

theorem modeSubstitution_mono {ι : Type*} [Fintype ι] {s : ℕ} {g : (ι → ℝ) → ℝ}
    {r r' : ℝ≥0} {K K' : ℝ≥0∞} {a : TaylorWord ι → ℝ}
    (h : ModeSubstitutionAt s g r K a) (hr : r' ≤ r) (hK : K ≤ K') : ModeSubstitutionAt s g r' K' a := by
  have hm : (r' : ℝ≥0∞) ≤ r := ENNReal.coe_le_coe.mpr hr
  constructor
  · intro f d hf hcost hd hsmall hsmall'
    obtain ⟨hmeas, hbound, hEval⟩ := h.1 f d hf hcost hd (hsmall.trans hm) (hsmall'.trans hm)
    exact ⟨hmeas, hbound.trans (mul_le_mul_left hK _), hEval⟩
  · intro f f' d e hf hf' hcost hcost' hdiff hd hsmall
    exact (h.2 f f' d e hf hf' hcost hcost' hdiff hd (hsmall.trans hm)).trans (mul_le_mul_left hK _)

theorem finiteAnalyticMode_substitution {ι σ : Type*} [Fintype ι] [Fintype σ] [Nonempty σ]
    (s : ℕ) (g : σ → (ι → ℝ) → ℝ) (h : ∀ j, AnalyticAt ℝ (g j) 0) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ K : ℝ≥0∞, K < ∞ ∧ ∃ a : σ → TaylorWord ι → ℝ,
      ∀ j, ModeSubstitutionAt s (g j) r K (a j) := by
  classical
  have h₀ (j : σ) := analyticMode_substitution s (h j)
  choose r hr K hK a ha using h₀
  let u : Finset σ := Finset.univ
  have hu : u.Nonempty := Finset.univ_nonempty
  let r' := u.inf' hu r
  let K' := u.sup' hu K
  refine ⟨r', (Finset.lt_inf'_iff _).2 (fun j _ => hr j),
    K', (Finset.sup'_lt_iff _).2 (fun j _ => hK j), a, ?_⟩
  intro j
  have hm : j ∈ u := Finset.mem_univ j
  exact modeSubstitution_mono (ha j) (Finset.inf'_le _ hm) (Finset.le_sup' _ hm)

end QG.Scalar.Geometry.AuxiliaryPrice
