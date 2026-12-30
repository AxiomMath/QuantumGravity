import Mathlib.Analysis.Calculus.Taylor

/-! The right-sided vanishing order removes the lower Taylor terms. -/

open Asymptotics Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem flight_frame_ward_pole {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : ℝ → E} {x C : ℝ} (hx : 0 < x) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 x, ContDiffAt ℝ n f s)
    (hbound : ∀ s ∈ Icc 0 x, ‖iteratedDeriv n f s‖ ≤ C)
    (haxis : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ‖f s‖ ≤ M*s^n) :
    ‖f x‖ ≤ C * x^n := by
  have hxI : x ∈ Icc 0 x := ⟨hx.le, le_rfl⟩
  cases n with
  | zero => simpa using hbound x hxI
  | succ N =>
    have hOn : ContDiffOn ℝ (N + 1 : ℕ) f (Icc 0 x) :=
      fun s hs => (hf s hs).contDiffWithinAt
    have hPos : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := eventually_mem_nhdsWithin
    have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 x] (0 : ℝ) := by
      apply nhdsWithin_le_iff.mpr
      filter_upwards [hPos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with s hs hsx
      exact ⟨hs.le, (mem_Iio.mp hsx).le⟩
    have hBig : f =O[𝓝[>] (0 : ℝ)] fun s : ℝ => s ^ (N + 1) := by
      obtain ⟨M, hM⟩ := haxis
      apply IsBigO.of_bound M
      filter_upwards [hM, hPos] with s hs hs0
      simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hs0 (N + 1))] using hs
    -- At order j, the lower coefficients vanish by induction. The remaining
    -- coefficient is the right limit of the Taylor polynomial divided by s^j.
    have hZero : ∀ j < N + 1, iteratedDerivWithin j f (Icc 0 x) 0 = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro hj
        let d := (j.factorial : ℝ)⁻¹ • iteratedDerivWithin j f (Icc 0 x) 0
        have hPoly (s : ℝ) : taylorWithinEval f j (Icc 0 x) 0 s = s ^ j • d := by
          rw [taylor_within_apply, Finset.sum_range_succ]
          rw [Finset.sum_eq_zero (fun k hk =>
            by rw [ih k (Finset.mem_range.mp hk) ((Finset.mem_range.mp hk).trans hj), smul_zero])]
          simp only [zero_add, sub_zero, d, smul_smul, mul_comm]
        have hTaylor := (taylor_isLittleO (n := j) (convex_Icc 0 x) (show 0 ∈ Icc 0 x from ⟨le_rfl, hx.le⟩)
          (hOn.of_le (by exact_mod_cast hj.le))).mono hFilter
        have hfSmall : f =o[𝓝[>] (0 : ℝ)] fun s : ℝ => s ^ j :=
          hBig.trans_isLittleO
            ((isLittleO_pow_pow (𝕜 := ℝ) hj).mono nhdsWithin_le_nhds)
        have hPolySmall : taylorWithinEval f j (Icc 0 x) 0 =o[𝓝[>] (0 : ℝ)] fun s : ℝ => s ^ j :=
          (hTaylor.congr_right fun s => by rw [sub_zero]).congr_of_sub.mp hfSmall
        have hScale : (fun s : ℝ => (s ^ j)⁻¹ • taylorWithinEval f j (Icc 0 x) 0 s)
            =ᶠ[𝓝[>] (0 : ℝ)] fun _ => d := by
          filter_upwards [hPos] with s hs
          rw [hPoly, smul_smul, inv_mul_cancel₀ (pow_ne_zero j hs.ne'), one_smul]
        have hd : d = 0 :=
          tendsto_nhds_unique tendsto_const_nhds (hPolySmall.tendsto_inv_smul_nhds_zero.congr' hScale)
        exact (smul_eq_zero.mp hd).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
    have hPoly : taylorWithinEval f N (Icc 0 x) 0 x = 0 := by
      rw [taylor_within_apply]
      exact Finset.sum_eq_zero fun j hj => by rw [hZero j (Finset.mem_range.mp hj), smul_zero]
    have hRem := taylor_mean_remainder_bound hx.le hOn hxI fun s hs => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx) (hf s hs) hs]
      exact hbound s hs
    rw [hPoly, sub_zero, sub_zero] at hRem
    refine hRem.trans (div_le_self (mul_nonneg hC (pow_nonneg hx.le _)) ?_)
    exact_mod_cast (Nat.factorial_pos N : 1 ≤ N.factorial)

end QG.Scalar.Fields
