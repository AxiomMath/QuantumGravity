import QG.Canonical.AreaSource
import Mathlib.Analysis.Calculus.Taylor

/-! Recover the actual second variation from a signed cubic remainder. -/

noncomputable section
open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

/-- A cubic remainder and a twice continuously differentiable signed
germ determine the second derivative with its factor of two. -/
theorem secondVariation_of_cubic_remainder {f : ℝ → ℝ} {A C : ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hRem : QG.Canonical.AreaSource.Remainder f A C) :
    iteratedDeriv 2 f 0 / 2 = A := by
  have hAtZero := Filter.Eventually.self_of_nhds hRem
  have h0 : f 0 = 0 := by simpa using hAtZero
  have hBig : (fun a => f a - A*a^2) =O[𝓝 (0 : ℝ)] (fun a => a^3) := by
    apply Asymptotics.IsBigO.of_bound C
    simpa only [Real.norm_eq_abs, abs_pow, QG.Canonical.AreaSource.Remainder] using hRem
  have hSmall : (fun a => f a - A*a^2) =o[𝓝 (0 : ℝ)] (fun a => a^2) :=
    hBig.trans_isLittleO (isLittleO_pow_pow (by decide : 2 < 3))
  have hPow : (fun a : ℝ => a^2) =o[𝓝 (0 : ℝ)] fun a => a :=
    isLittleO_pow_id (by decide : 1 < 2)
  have hSmall₁ : f =o[𝓝 (0 : ℝ)] fun a => a :=
    ((hSmall.trans hPow).add (hPow.const_mul_left A)).congr_left fun _ => by ring
  have hDeriv : HasDerivAt f 0 0 := by
    apply HasDerivAt.of_isLittleO
    simpa only [h0, sub_zero, smul_zero] using hSmall₁
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := 2) le_rfl (by norm_num)
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  let I := Ioo l u
  have hI : I ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds hlu
  have hTaylor := taylor_isLittleO (convex_Ioo l u) hlu (hfs.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr hI] at hTaylor
  have hPoly (a : ℝ) : taylorWithinEval f 2 (Ioo l u) 0 a =
      (iteratedDeriv 2 f 0 / 2) * a^2 := by
    change taylorWithinEval f (1+1) I 0 a = _
    rw [taylorWithinEval_succ]
    change taylorWithinEval f (0+1) I 0 a + _ = _
    rw [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_of_isOpen isOpen_Ioo hlu, iteratedDerivWithin_of_isOpen isOpen_Ioo hlu]
    simp [h0, hDeriv.deriv, smul_eq_mul]
    ring
  simp only [hPoly, sub_zero] at hTaylor
  let d := iteratedDeriv 2 f 0 / 2 - A
  have hDiff : (fun a : ℝ => d*a^2) =o[𝓝 (0 : ℝ)] (fun a => a^2) :=
    (hSmall.sub hTaylor).congr_left (fun a => by dsimp [d]; ring)
  have hLimit : Tendsto (fun a : ℝ => d*a^2/a^2) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hDiff.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hEq : (fun a : ℝ => d*a^2/a^2) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => d := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact mul_div_cancel_right₀ d (pow_ne_zero 2 ha)
  have hd : d = 0 := tendsto_nhds_unique tendsto_const_nhds (hLimit.congr' hEq)
  exact sub_eq_zero.mp hd

end QG.Scalar.Laboratory
