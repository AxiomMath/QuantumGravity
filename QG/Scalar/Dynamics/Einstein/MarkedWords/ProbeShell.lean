import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbeHard
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeFilling
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeShellCap
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeShortStep

/-! The physical bare probe on both shell types, the clipped square
and the ordinary caps. All estimates include both signs, uniformly
in the length and on arbitrarily short secants. -/

noncomputable section

open Filter
open QG.ScalarModel QG.Boson QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem restore_probe {c : Constants} {z : Label} {a : ProbePoint} {d N K : ℝ}
    (hd : 4 ≤ d)
    (tail : ∀ v, ShiftCap c (K*d) v →
      ‖bareProbe (lateShear c) whiteBasis z a v - cutProbe c z d a v‖ ≤ d^(-(N+1))*‖v‖)
    {P Q : completedHilbert.E → Prop} (cap : ∀ v, P v → ShiftCap c (K*d) v)
    (step : ShiftOuterStep c (d^(3/20:ℝ)) (cutProbe c z d a) (3*d^(-(N+1))) P Q) :
    ShiftOuterStep c (d^(3/20:ℝ)) (bareProbe (lateShear c) whiteBasis z a) (d^(-N)) P Q := by
  intro v hv
  obtain ⟨y,hy,err,hQ,tt⟩ := step v hv
  refine ⟨y,hy,?_,hQ,tt⟩
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (cutProbe c z d a v) y
    _ ≤ _ := add_le_add (tail _ (cap _ hv)) err
    _ = (4*d^(-(N+1)))*‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (shift_absorb_dyad (by linarith only [hd]) hd) (norm_nonneg v)

theorem bareProbe_shell (c : Constants) (z : Label) :
    ShellFamily c (bareProbe (lateShear c) whiteBasis z) := by
  intro C C₀ θ θ' α β η hC hC₀ hθ hGap hθ' hα _ hβ hβ' hη
  refine ⟨4*C,by linarith only [hC],fun N hN => ?_⟩
  have hN' : 0 ≤ N+1 := by positivity
  filter_upwards [eventually_ge_atTop (4:ℝ),
    cutProbe_error (c := c) z (le_max_left 1 (c.mass*(C+1))) hN',
    cutProbe_filling (c := c) z hC hθ hGap hθ' (show β < α by linarith only [hα,hβ'])
      (show η < β by linarith only [hβ]) hη hN',
    cutProbe_hard (c := c) z hC hC₀ hθ hGap hθ' hN'] with d hd tail fill hard a
  have hd₁ : 1 ≤ d := by linarith only [hd]
  have hθ₀ := hθ.trans hGap
  have cap {v : completedHilbert.E} :=
    probeShell_cap (c := c) (C := C) (C₀ := C₀) (α := α) (β := β) (v := v) hd₁ hθ₀
  refine ⟨restore_probe hd (tail a) (fun _ hv => cap (.inl hv)) (fill a),fun P hP => ?_⟩
  refine restore_probe hd (tail a) (fun _ hv => cap (.inr hv.1)) ((hard a P hP).error_mono ?_)
  exact le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hd₁) _) (by norm_num)

theorem bareProbe_caps (c : Constants) (z : Label) :
    CappedMotion c (bareProbe (lateShear c) whiteBasis z) := by
  obtain ⟨_,hm,step⟩ := probeDyad_step c z
  exact probe_caps_of_dyads c z hm step

end QG.Scalar.Dynamics.Radiation
