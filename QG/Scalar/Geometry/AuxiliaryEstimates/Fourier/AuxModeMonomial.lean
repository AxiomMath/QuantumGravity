import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxProductReconstruct

/-! Positive-degree monomials of Fourier profiles and their weighted mass. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

abbrev ModeDensity := ℤ → Space3 → ℂ

def modeMonomial : (n : ℕ) → (Fin (n + 1) → ModeDensity) → ModeDensity
  | 0, f => f 0
  | n + 1, f => fun l k => (auxFourierNormalization : ℂ) *
      modeProduct (f 0) (modeMonomial n (fun i => f i.succ)) l k

theorem modeMonomial_measurable {n : ℕ} {f : Fin (n + 1) → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) (l : ℤ) : Measurable (modeMonomial n f l) := by
  induction n generalizing l with
  | zero => exact hf 0 l
  | succ n ih =>
    exact measurable_const.mul (modeProduct_measurable (hf 0) (fun m => ih (fun i => hf i.succ) m) l)

theorem modeMonomial_L1 {n s : ℕ} {f : Fin (n + 1) → ModeDensity}
    (hf : ∀ i l, Measurable (f i l)) :
    modeSourceNorm s 1 (modeMonomial n f) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) ^ n *
        ∏ i, modeSourceNorm s 1 (f i) := by
  induction n with
  | zero => simp [modeMonomial]
  | succ n ih =>
    let g := modeMonomial n (fun i => f i.succ)
    have hg : ∀ l, Measurable (g l) := modeMonomial_measurable (fun i => hf i.succ)
    change modeSourceNorm s 1 (fun l k => (auxFourierNormalization : ℂ) * modeProduct (f 0) g l k) ≤ _
    rw [modeSourceNorm_L1_const_mul s _ _ fun l => (modeProduct_measurable (hf 0) hg l).aestronglyMeasurable]
    refine (mul_le_mul_right (modeProduct_L1 (s := s) (hf 0) hg) _).trans ?_
    rw [Fin.prod_univ_succ, pow_succ]
    have htail := ih (fun i => hf i.succ)
    convert (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right htail _) _) _) using 1
    ac_rfl

theorem evalMode_modeMonomial {n s : ℕ} {f : Fin (n + 1) → ModeDensity} (Q t : ℝ) (x : Space3)
    (hf : ∀ i l, Measurable (f i l)) (hm : ∀ i, modeSourceNorm s 1 (f i) < ∞) :
    evalMode Q (modeMonomial n f) t x = ∏ i, evalMode Q (f i) t x := by
  induction n with
  | zero => simp [modeMonomial]
  | succ n ih =>
    let g := modeMonomial n (fun i => f i.succ)
    have hg : ∀ l, Measurable (g l) := modeMonomial_measurable (fun i => hf i.succ)
    have hcost : modeSourceNorm s 1 g < ∞ := (modeMonomial_L1 (fun i => hf i.succ)).trans_lt (by
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top))
        (ENNReal.prod_lt_top (fun i _ => hm i.succ)))
    obtain ⟨hfi, hfs⟩ := modeSourceNorm_L1_integrable (fun l => (hf 0 l).aestronglyMeasurable) (hm 0)
    obtain ⟨hgi, hgs⟩ := modeSourceNorm_L1_integrable (fun l => (hg l).aestronglyMeasurable) hcost
    change evalMode Q (fun l k => (auxFourierNormalization : ℂ) * modeProduct (f 0) g l k) t x = _
    rw [evalMode_const_mul, evalMode_modeProduct Q t x hfi hgi hfs hgs, Fin.prod_univ_succ]
    exact congrArg (evalMode Q (f 0) t x * ·) (ih (fun i => hf i.succ) (fun i => hm i.succ))

set_option maxHeartbeats 1000000 in
theorem modeMonomial_sub_L1 {n s : ℕ} {f g : Fin (n + 1) → ModeDensity} {h d : ℝ≥0∞}
    (hf : ∀ i l, Measurable (f i l)) (hg : ∀ i l, Measurable (g i l))
    (hf' : ∀ i, modeSourceNorm s 1 (f i) ≤ h) (hg' : ∀ i, modeSourceNorm s 1 (g i) ≤ h)
    (hd : ∀ i, modeSourceNorm s 1 (f i - g i) ≤ d) (hh : h < ∞) :
    modeSourceNorm s 1 (modeMonomial n f - modeMonomial n g) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ) ^ s)) ^ n *
        ((n + 1 : ℕ) : ℝ≥0∞) * h ^ n * d := by
  induction n with
  | zero => simpa [modeMonomial] using hd 0
  | succ n ih =>
    let T := ENNReal.ofReal ((2 : ℝ) ^ s)
    let A := ‖(auxFourierNormalization : ℂ)‖ₑ
    let C := A * T
    let F := modeMonomial n (fun i => f i.succ)
    let G := modeMonomial n (fun i => g i.succ)
    have hF (l : ℤ) : Measurable (F l) := modeMonomial_measurable (fun i => hf i.succ) l
    have hG (l : ℤ) : Measurable (G l) := modeMonomial_measurable (fun i => hg i.succ) l
    have htail {p : Fin (n + 1) → ModeDensity} (hp : ∀ i l, Measurable (p i l))
        (hp' : ∀ i, modeSourceNorm s 1 (p i) ≤ h) : modeSourceNorm s 1 (modeMonomial n p) ≤ C ^ n * h ^ (n + 1) := by
      refine (modeMonomial_L1 hp).trans (mul_le_mul_right ?_ _)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hp' i))
    have hfin : C ^ n * h ^ (n + 1) < ∞ :=
      ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by simp [A]) (by simp [T])))
        (ENNReal.pow_lt_top hh)
    have hGmass := htail (fun i => hg i.succ) (fun i => hg' i.succ)
    obtain ⟨hFi, hFs⟩ := modeSourceNorm_L1_integrable (fun l => (hF l).aestronglyMeasurable)
      ((htail (fun i => hf i.succ) (fun i => hf' i.succ)).trans_lt hfin)
    obtain ⟨hGi, hGs⟩ := modeSourceNorm_L1_integrable (fun l => (hG l).aestronglyMeasurable) (hGmass.trans_lt hfin)
    obtain ⟨hfi, hfs⟩ := modeSourceNorm_L1_integrable (fun l => (hf 0 l).aestronglyMeasurable) ((hf' 0).trans_lt hh)
    obtain ⟨hgi, hgs⟩ := modeSourceNorm_L1_integrable (fun l => (hg 0 l).aestronglyMeasurable) ((hg' 0).trans_lt hh)
    let u := modeProduct (f 0) (F - G)
    let v := modeProduct (f 0 - g 0) G
    have hu : ∀ l, Measurable (u l) := modeProduct_measurable (hf 0) (fun l => (hF l).sub (hG l))
    have hv : ∀ l, Measurable (v l) := modeProduct_measurable (fun l => (hf 0 l).sub (hg 0 l)) hG
    have he (l : ℤ) : (modeMonomial (n + 1) f - modeMonomial (n + 1) g) l =ᵐ[volume]
        fun k => (auxFourierNormalization : ℂ) * (u l k + v l k) := by
      filter_upwards [modeProduct_sub_right_ae hfi hFi hGi hfs hFs hGs l,
        modeProduct_sub_left_ae hfi hgi hGi hfs hgs hGs l] with k hk hk'
      change u l k = _ at hk
      change v l k = _ at hk'
      change (auxFourierNormalization : ℂ) * modeProduct (f 0) F l k -
        (auxFourierNormalization : ℂ) * modeProduct (g 0) G l k = _
      rw [hk, hk']
      ring
    have hdTail := ih (fun i => hf i.succ) (fun i => hg i.succ)
      (fun i => hf' i.succ) (fun i => hg' i.succ) (fun i => hd i.succ)
    rw [modeSourceNorm_congr_ae he]
    change modeSourceNorm s 1 (fun l k => (auxFourierNormalization : ℂ) * (u + v) l k) ≤
      C ^ (n + 1) * ((n + 1 + 1 : ℕ) : ℝ≥0∞) * h ^ (n + 1) * d
    rw [modeSourceNorm_L1_const_mul s _ (u + v) (fun l => ((hu l).add (hv l)).aestronglyMeasurable)]
    have huBound := (modeProduct_L1 (s := s) (hf 0) (fun l => (hF l).sub (hG l))).trans
      (mul_le_mul_right (mul_le_mul' (hf' 0) hdTail) T)
    have hvBound := (modeProduct_L1 (s := s) (fun l => (hf 0 l).sub (hg 0 l)) hG).trans
      (mul_le_mul_right (mul_le_mul' (hd 0) hGmass) T)
    refine (mul_le_mul_right (modeSourceNorm_add_le s le_rfl u v) A).trans ?_
    refine (mul_le_mul_right (add_le_add huBound hvBound) A).trans_eq ?_
    change A * (T * (h * (C ^ n * ((n + 1 : ℕ) : ℝ≥0∞) * h ^ n * d)) +
      T * (d * (C ^ n * h ^ (n + 1)))) = _
    rw [pow_succ C, pow_succ h]
    simp only [Nat.cast_add, Nat.cast_one]
    unfold C
    ring

end QG.Scalar.Geometry.AuxiliaryPrice
