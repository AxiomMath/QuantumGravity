import QG.Scalar.Fields.Peierls.WaitSecondVariation

/-! Linear variation of a fitted kick followed by free flight. -/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace QG.Scalar.Fields

open Canonical.BH.RegularFlow

set_option autoImplicit false

/-- Quadratic coordinate errors at the two ends of a free step preserve
the value and first variation of the kicked path. -/
theorem response_fit_deriv_step {y p z : ℝ → Phase} {v a : Phase} (T : ℝ)
    (hy : y 0 = 0) (hd : HasDerivAt y v 0)
    (hIn : ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖p t - (y t + t • a)‖ ≤ C * t^2)
    (hOut : ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖phaseFreeFlight T (p t) - z t‖ ≤ C * t^2) :
    z 0 = 0 ∧ HasDerivAt z (phaseFreeFlight T (v + a)) 0 := by
  have hTransfer {f g : ℝ → Phase} {u : Phase} (hf : HasDerivAt f u 0)
      (h : ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ‖g t - f t‖ ≤ C * t^2) :
      g 0 = f 0 ∧ HasDerivAt g u 0 := by
    obtain ⟨C, hC⟩ := h
    have h0 : g 0 = f 0 := by
      have hAtZero : ‖g 0 - f 0‖ ≤ C * (0 : ℝ)^2 := hC.self_of_nhds
      have hNorm : ‖g 0 - f 0‖ ≤ 0 := by simpa only [pow_two, zero_mul, mul_zero] using hAtZero
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _)))
    have hBig : (fun t => g t - f t) =O[𝓝 0] (fun t : ℝ => t^2) := by
      refine isBigO_iff.mpr ⟨C, hC.mono fun t ht => ?_⟩
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using ht
    have hError : HasDerivAt (fun t => g t - f t) 0 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simpa only [zero_add, h0, sub_self, smul_zero, sub_zero] using
        hBig.trans_isLittleO (isLittleO_pow_id (n := 2) (by decide))
    have hSum : HasDerivAt (fun t => g t - f t + f t) (0 + u) 0 := hError.add hf
    exact ⟨h0, by simpa only [zero_add, sub_add_cancel] using hSum⟩
  have hLine : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have hKick : HasDerivAt (fun t => y t + t • a) (v + a) 0 := hd.add hLine
  obtain ⟨hp, hpDeriv⟩ := hTransfer hKick hIn
  have hFlight : HasDerivAt (fun t => phaseFreeFlight T (p t)) (phaseFreeFlight T (v + a)) 0 :=
    (phaseFreeFlight T).hasFDerivAt.comp_hasDerivAt 0 hpDeriv
  obtain ⟨hz, hzDeriv⟩ := hTransfer (g := z) hFlight (by
    obtain ⟨C, hC⟩ := hOut
    exact ⟨C, hC.mono fun t ht => by rw [norm_sub_rev]; exact ht⟩)
  exact ⟨by simpa only [hp, hy, zero_smul, add_zero, map_zero] using hz, hzDeriv⟩

end QG.Scalar.Fields
