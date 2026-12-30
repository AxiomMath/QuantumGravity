import QG.Boson.Ordinary
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Convergence of amplitudes from ordinary coherent overlaps. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false

/-- Unit limiting coherent overlap modulus forces convergence in the physical amplitude norm. -/
theorem flight_overlap_limit {H : Hilbert} (S : Sectors H)
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (h : Tendsto (fun n => ‖⟪S.displacement g (S.expVec 0),
      S.displacement (f n) (S.expVec 0)⟫_ℂ‖) atTop (𝓝 1)) :
    Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0) := by
  have hMod (n : ℕ) :
      ‖⟪S.displacement g (S.expVec 0), S.displacement (f n) (S.expVec 0)⟫_ℂ‖ =
        Real.exp (-(normAmp (f n - g))^2 / 2) := by
    have hPhase : ‖ordinaryPhase (-g) (f n)‖ = 1 := by
      simp [ordinaryPhase, Complex.norm_exp, Complex.mul_re]
    have hDiff : -g + f n = f n - g := by rw [sub_eq_add_neg, add_comm]
    have hValid := amplitude_sub (hf n) hg
    rw [← (S.displacement g).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
      S.displacement_symm hg, S.displacement_mul (amplitude_neg hg) (hf n),
      hDiff, inner_smul_right, norm_mul, hPhase, one_mul,
      S.displacement_expect hValid, pair_norm_sq hValid, Complex.norm_exp,
      ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, Complex.ofReal_re]
  have hExp := h.congr hMod
  have hLog := (Real.continuousAt_log (x := (1 : ℝ)) one_ne_zero).tendsto.comp hExp
  have hSq : Tendsto (fun n => normAmp (f n - g)^2) atTop (𝓝 0) := by
    have hScale := hLog.const_mul (-2 : ℝ)
    simp only [Function.comp_apply, Real.log_exp, Real.log_one, mul_zero] at hScale
    exact hScale.congr fun n => by ring
  rw [← Real.sqrt_zero]
  exact hSq.sqrt.congr fun n => Real.sqrt_sq (Real.sqrt_nonneg _)

end QG.Scalar.Fields
