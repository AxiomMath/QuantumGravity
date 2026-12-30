import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionTail

/-! A graph bound for nonnegative additive hard weights. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private movingJointAdditive from QG.Scalar.Fields.Transfers.MovingAdditiveGraphPrice

set_option autoImplicit false

/-- A nonnegative one-leg weight bounded by the sixteenth energy power
has an additive graph priced by the same coefficient on the shifted
sixteenth free-energy graph. -/
theorem newton_hard_graph {H : Hilbert} {h : ℝ} (S : Sectors H) (hh : 0 < h)
    {w : Space3 → ℝ} (hw : Measurable w) {q : ℝ} (hq : 0 ≤ q)
    (hW : ∀ k, 0 ≤ w k ∧ w k ≤ q * (h * ‖k‖)^16) {v z : H.E}
    (hz : Graph ((S.fock h).energy.power 16) v z) :
    ∃ y, Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y ∧
      ‖y‖ ≤ q * ‖z‖ := by
  let W := movingJointAdditive h w hw
  let b (p : ℝ × ℝ) : ℝ := max 0 (min q (p.2 / (1 + p.1)^16))
  let B (p : ℝ × ℝ) : ℂ := b p
  have hNorm (p : ℝ × ℝ) : ‖B p‖ ≤ q := by
    rw [show B p = (b p : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ b p from le_max_left _ _)]
    exact max_le hq (min_le_left _ _)
  have hB : IsBoundedBorel B :=
    ⟨(show Measurable b by unfold b; fun_prop).complex_ofReal, q, hNorm⟩
  have hRatio {n : ℕ} (k : Shell n) :
      b (W.value n k) * (1 + (freeTotal h k).1)^16 = ∑ j, w (k j) := by
    let E (j : Fin n) := h * ‖k j‖
    let e := ∑ j, E j
    let t := ∑ j, w (k j)
    have hE (j : Fin n) : 0 ≤ E j := mul_nonneg hh.le (norm_nonneg _)
    have he : 0 ≤ e := Finset.sum_nonneg fun j _ => hE j
    have ht : 0 ≤ t := Finset.sum_nonneg fun j _ => (hW (k j)).1
    have hPow : (∑ j, E j ^ 16) ≤ e^16 := by
      change (∑ j, E j ^ (15 + 1)) ≤ (∑ j, E j) ^ (15 + 1)
      simp only [pow_succ]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hE j) (Finset.single_le_sum (fun l _ => hE l) hj) 15) (hE j)
    have hup : t ≤ q * (1 + e)^16 := by
      calc
        _ ≤ ∑ j, q * E j ^ 16 := Finset.sum_le_sum fun j _ => (hW (k j)).2
        _ = q * ∑ j, E j ^ 16 := (Finset.mul_sum ..).symm
        _ ≤ q * e^16 := mul_le_mul_of_nonneg_left hPow hq
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (by linarith) 16) hq
    have hDen : 0 < (1 + e)^16 := pow_pos (by positivity) _
    have hClamp : max 0 (min q (t / (1 + e)^16)) = t / (1 + e)^16 := by
      rw [min_eq_right ((div_le_iff₀ hDen).mpr hup), max_eq_right (div_nonneg ht hDen.le)]
    change max 0 (min q (t / (1 + (freeTotal h k).1)^16)) * (1 + (freeTotal h k).1)^16 = t
    rw [show (freeTotal h k).1 = e from freeTotal_time k, hClamp, div_mul_cancel₀ t hDen.ne']
  let T := (W.spectral S).bounded B
  refine ⟨T z, ?_, (T.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (boundedNorm _ hB hq hNorm) (norm_nonneg _))⟩
  change Graph (((sharpAdditiveObservable w hw).spectral S).mult freq) v (T z)
  apply ((sharpAdditiveObservable w hw).spectral_graph S freqMeas v (T z)).mpr
  intro n
  filter_upwards [W.spectral_bounded S hB n z, (S.energy_graph (powerMeas 16) v z).mp hz n]
    with k hT hz'
  rw [show S.wave n (T z) k = _ from hT, hz', smul_smul]
  congr 1
  change (b (W.value n k) : ℂ) * ((1 + (freeTotal h k).1)^((16 : ℕ) : ℝ) : ℝ) =
    ((∑ j, w (k j) : ℝ) : ℂ)
  rw [Real.rpow_natCast]
  exact_mod_cast hRatio k

end QG.Scalar.Fields
