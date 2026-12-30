import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFrozenSymbol
import Mathlib.Analysis.Calculus.MeanValue

/-! First-order remainders for the grazing speed and mixing coefficients. -/

noncomputable section

namespace QG.Scalar.Fields

set_option autoImplicit false

def flightGrazingSpeed (v lam shift : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((v s * lam s) / lam 0 + (v s / lam s) * lam 0) / 2 - shift s

def flightGrazingMix (v lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((v s * lam s) / lam 0 - (v s / lam s) * lam 0) / 2

theorem flight_grazing_coefficients {v lam shift : ℝ → ℝ} {h M dv dl ds : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M) (hl : 0 < lam 0)
    (hv : HasDerivAt v dv 0) (hd : HasDerivAt lam dl 0) (hs : HasDerivAt shift ds 0)
    (hB : ∀ f ∈ ({fun s => (v s * lam s) / lam 0, fun s => (v s / lam s) * lam 0, shift} :
        Set (ℝ → ℝ)), ∀ t ∈ Set.Icc 0 h, DifferentiableAt ℝ f t ∧
        |deriv f t - deriv f 0| ≤ M*t) :
    let q := flightGrazingSpeed v lam shift
    let m := flightGrazingMix v lam
    q 0 = v 0 - shift 0 ∧ m 0 = 0 ∧
    |q h - q 0 - h * (dv-ds)| ≤ (2*M) * h^2 ∧
    |m h - m 0 - h * (v 0 * (dl/lam 0))| ≤ (2*M) * h^2 := by
  let a : ℝ → ℝ := fun t => (v t * lam t) / lam 0
  let b : ℝ → ℝ := fun t => (v t / lam t) * lam 0
  let d := v 0 * (dl / lam 0)
  have ha_mem : a ∈ ({a, b, shift} : Set (ℝ → ℝ)) := by simp
  have hb_mem : b ∈ ({a, b, shift} : Set (ℝ → ℝ)) := by simp
  have hs_mem : shift ∈ ({a, b, shift} : Set (ℝ → ℝ)) := by simp
  obtain ⟨hda, hdb, _⟩ :=
    QG.Scalar.Laboratory.PilotGrazingFrozenSymbol.grazing_symbol_offDiagonal_derivative hv hd hl
  have remainder (f : ℝ → ℝ) (hf : f ∈ ({a, b, shift} : Set (ℝ → ℝ)))
      {c : ℝ} (hc : HasDerivAt f c 0) :
      |f h - f 0 - h * c| ≤ M * h^2 := by
    have hderiv (t : ℝ) (ht : t ∈ Set.Icc 0 h) :
        HasDerivWithinAt (fun x => f x - x * deriv f 0) (deriv f t - deriv f 0)
          (Set.Icc 0 h) t := by
      exact ((hB f hf t ht).1.hasDerivAt.sub ((hasDerivAt_id t).mul_const _)
        |>.hasDerivWithinAt).congr_deriv (by simp)
    have hbound (t : ℝ) (ht : t ∈ Set.Ico 0 h) : ‖deriv f t - deriv f 0‖ ≤ M * h := by
      rw [Real.norm_eq_abs]
      exact ((hB f hf t ⟨ht.1, ht.2.le⟩).2).trans (mul_le_mul_of_nonneg_left ht.2.le hM)
    have hest := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound h
      (Set.right_mem_Icc.mpr hh.le)
    rw [Real.norm_eq_abs, hc.deriv, zero_mul, sub_zero, sub_zero] at hest
    have heq : f h - f 0 - h * c = f h - h * c - f 0 := by ring
    calc
      |f h - f 0 - h * c| = |f h - h * c - f 0| := by rw [heq]
      _ ≤ M * h * h := hest
      _ = M * h^2 := by ring
  have ha : |a h - a 0 - h * (dv + d)| ≤ M * h^2 := remainder a ha_mem hda
  have hb : |b h - b 0 - h * (dv - d)| ≤ M * h^2 := remainder b hb_mem hdb
  have hshift := remainder shift hs_mem hs
  have ha0 : a 0 = v 0 := mul_div_cancel_right₀ _ hl.ne'
  have hb0 : b 0 = v 0 := div_mul_cancel₀ _ hl.ne'
  have hq0 : flightGrazingSpeed v lam shift 0 = v 0 - shift 0 := by
    change (a 0 + b 0) / 2 - shift 0 = _
    rw [ha0, hb0]
    ring
  have hm0 : flightGrazingMix v lam 0 = 0 := by
    change (a 0 - b 0) / 2 = _
    rw [ha0, hb0, sub_self, zero_div]
  have hq : flightGrazingSpeed v lam shift h - flightGrazingSpeed v lam shift 0 -
      h * (dv - ds) =
      ((a h - a 0 - h * (dv + d)) + (b h - b 0 - h * (dv - d))) / 2 -
        (shift h - shift 0 - h * ds) := by
    change (a h + b h) / 2 - shift h - ((a 0 + b 0) / 2 - shift 0) - h * (dv - ds) = _
    ring
  have hm : flightGrazingMix v lam h - flightGrazingMix v lam 0 - h * d =
      ((a h - a 0 - h * (dv + d)) - (b h - b 0 - h * (dv - d))) / 2 := by
    change (a h - b h) / 2 - (a 0 - b 0) / 2 - h * d = _
    ring
  have hnonneg : 0 ≤ M * h^2 := mul_nonneg hM (sq_nonneg h)
  refine ⟨hq0, hm0, ?_, ?_⟩
  · rw [hq, abs_le]
    obtain ⟨ha_lower, ha_upper⟩ := abs_le.mp ha
    obtain ⟨hb_lower, hb_upper⟩ := abs_le.mp hb
    obtain ⟨hs_lower, hs_upper⟩ := abs_le.mp hshift
    constructor <;> linarith
  · change |flightGrazingMix v lam h - flightGrazingMix v lam 0 - h * d| ≤ _
    rw [hm, abs_le]
    obtain ⟨ha_lower, ha_upper⟩ := abs_le.mp ha
    obtain ⟨hb_lower, hb_upper⟩ := abs_le.mp hb
    constructor <;> linarith

end QG.Scalar.Fields
