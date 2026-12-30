import QG.Scalar.Fields.Flight.Columns.FlightFrameMoment
import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-! Recover the complex adjoint test from the two real phase columns. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "Slots" => Component → FourierLp

theorem flight_frame_time_dual {f : ℝ → (Slots) →L[ℝ] ℝ} {C s r : ℝ}
    {u : ℝ → Slots} {w : Slots}
    (h : ∀ a : ℂ, ‖a‖ = 1 → ∃ e : ℝ, |e| ≤ C ∧
      HasDerivAt (fun b => f b (a • u b)) (f s (a • w) + r * e) s) :
    let Z := fun t => StrongDual.extendRCLike (𝕜 := ℂ) (f t)
    ∃ e : ℂ, ‖e‖ ≤ 2 * C ∧
      HasDerivAt (fun b => Z b (u b)) (Z s w + (r : ℂ) * e) s := by
  intro Z
  obtain ⟨e,he,hd⟩ := h 1 norm_one
  obtain ⟨e',he',hd'⟩ := h Complex.I Complex.norm_I
  simp only [one_smul] at hd
  refine ⟨(e : ℂ) - Complex.I * e', ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
    exact add_le_add he he'
  · have hD := hd.ofReal_comp.sub (hd'.ofReal_comp.const_mul Complex.I)
    change HasDerivAt (fun b => Z b (u b))
      (((f s w + r*e : ℝ) : ℂ) - Complex.I * ((f s (Complex.I • w) + r*e' : ℝ) : ℂ)) s at hD
    change HasDerivAt _ (((f s w : ℝ) : ℂ) - Complex.I * (f s (Complex.I • w) : ℂ) +
      (r : ℂ) * _) s
    convert hD using 1
    push_cast
    ring

end QG.Scalar.Fields
