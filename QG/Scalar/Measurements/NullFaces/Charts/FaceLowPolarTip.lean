import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital

/-! Vertex limit for the dipole pivot after the radial constraint cancels
the lower powers. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem tip_power_ratio {f f' : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hD : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt f (f' r) r)
    {L : ℝ} (hL : Tendsto (fun r => f' r / r^(n-1)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => f r / r^n) (𝓝[>] 0) (𝓝 (L/n)) := by
  have hPow (r : ℝ) : HasDerivAt (fun s => s^n) ((n : ℝ)*r^(n-1)) r := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id' r).fun_pow n
  apply HasDerivAt.lhopital_zero_nhdsGT hD (Eventually.of_forall hPow)
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_ne_zero (by positivity) (pow_ne_zero _ hr.ne')
  · exact h0
  · have h : ContinuousAt (fun s : ℝ => s^n) 0 := by fun_prop
    simpa only [zero_pow hn.ne'] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  · apply (hL.div_const (n : ℝ)).congr'
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    field_simp [hr.ne',show (n : ℝ) ≠ 0 by positivity]

/-- The dipole coefficient at the vertex follows from the exact derivative
on positive cuts. The formula retains only the scalar and metric jets at
the same vertex. -/
theorem faceLowPolar_tip_limit {F U K W : ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F 0) (hU : ContDiffAt ℝ 2 U 0) (hK : ContDiffAt ℝ 2 K 0)
    (hFU : F 0 = U 0) (hK₀ : K 0 = 1) (hK₁ : deriv K 0 = 0)
    (hW : ContinuousAt W 0) (hW₀ : W 0 = 0)
    (hWD : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      HasDerivAt W
        (r^2 * (F r * (K r * F r - U r) + r * (F r * deriv U r - U r * deriv F r))) r) :
    Tendsto (fun r => W r / r^5) (𝓝[>] 0)
      (𝓝 ((F 0 * (deriv (deriv U) 0 - deriv (deriv F) 0) / 2 +
        deriv F 0 * (deriv F 0 - deriv U 0) + deriv (deriv K) 0 / 2 * (F 0)^2) / 5)) := by
  let Δ : ℝ → ℝ := F - U
  have hΔ : ContDiffAt ℝ 2 Δ 0 := hF.sub hU
  have hΔ₀ : Δ 0 = 0 := sub_eq_zero.mpr hFU
  have hΔD := hΔ.derivWithin (m := 1) (by norm_num)
  have hFD := hF.derivWithin (m := 1) (by norm_num)
  have hUD := hU.derivWithin (m := 1) (by norm_num)
  have hKD := hK.derivWithin (m := 1) (by norm_num)
  have hD₀ : Tendsto (fun r => Δ r / r) (𝓝[>] 0) (𝓝 (deriv Δ 0)) := by
    have h := (hΔ.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
    simpa only [zero_add,hΔ₀,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  have hKd₀ : Tendsto (fun r => deriv K r / r) (𝓝[>] 0) (𝓝 (deriv (deriv K) 0)) := by
    have h := (hKD.differentiableAt (by norm_num)).hasDerivAt.tendsto_slope_zero_right
    simpa only [zero_add,hK₁,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  have hK₂ : Tendsto (fun r => (K r - 1)/r^2) (𝓝[>] 0) (𝓝 (deriv (deriv K) 0 / 2)) := by
    have hC : Tendsto (fun r => K r - 1) (𝓝[>] 0) (𝓝 0) := by
      simpa only [hK₀,sub_self] using
        (hK.continuousAt.tendsto.sub_const (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine tip_power_ratio (n := 2) (by decide) hC ?_ (by simpa using hKd₀)
    exact (hK.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds |>.mono fun _ h =>
      (h.differentiableAt (by norm_num)).hasDerivAt.sub_const _
  have hΔ₂ : Tendsto (fun r => (Δ r - r*deriv Δ r)/r^2) (𝓝[>] 0)
      (𝓝 (-deriv (deriv Δ) 0 / 2)) := by
    have hC : Tendsto (fun r => Δ r - r*deriv Δ r) (𝓝[>] 0) (𝓝 0) := by
      have h := hΔ.continuousAt.tendsto.sub (continuous_id.continuousAt.tendsto.mul hΔD.continuousAt.tendsto)
      simpa only [hΔ₀,id_eq,zero_mul,sub_zero] using h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine tip_power_ratio (n := 2) (by decide) hC (f' := fun r => -r * deriv (deriv Δ) r) ?_ ?_
    · filter_upwards [(hΔ.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds,
        (hΔD.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds] with r hd hdd
      convert ((hd.differentiableAt (by norm_num)).hasDerivAt.sub
        ((hasDerivAt_id' r).fun_mul (hdd.differentiableAt (by norm_num)).hasDerivAt)) using 1
      ring
    · have h := (hΔD.derivWithin (m := 0) (by norm_num)).continuousAt.tendsto.neg.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp only [Nat.reduceSubDiff,pow_one]
      field_simp [hr.ne']
  have hDelta : deriv Δ =ᶠ[𝓝 (0 : ℝ)] fun r => deriv F r - deriv U r := by
    filter_upwards [hF.eventually (by norm_num), hU.eventually (by norm_num)] with r hf hu
    exact ((hf.differentiableAt (by norm_num)).hasDerivAt.sub
      (hu.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hAt := hDelta.eq_of_nhds
  have hAt₂ : deriv (deriv Δ) 0 = deriv (deriv F) 0 - deriv (deriv U) 0 :=
    hDelta.deriv_eq.trans (((hFD.differentiableAt (by norm_num)).hasDerivAt).fun_sub
      (hUD.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hFT := hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hFDT := hFD.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hLimit := ((hFT.mul hΔ₂).add (hFDT.mul hD₀)).add (hK₂.mul (hFT.pow 2))
  rw [hAt,hAt₂] at hLimit
  have hTarget : Tendsto (fun r => W r / r^5) (𝓝[>] 0)
      (𝓝 ((F 0 * (-(deriv (deriv F) 0 - deriv (deriv U) 0) / 2) +
        deriv F 0 * (deriv F 0 - deriv U 0) + deriv (deriv K) 0 / 2 * (F 0)^2) / 5)) := by
    refine tip_power_ratio (n := 5) (by decide)
      (show Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 0) by
        simpa only [hW₀] using hW.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) hWD ?_
    apply hLimit.congr'
    filter_upwards [self_mem_nhdsWithin, hDelta.filter_mono nhdsWithin_le_nhds] with r (hr : 0 < r) hd
    dsimp [Δ] at hd ⊢
    rw [hd]
    field_simp [hr.ne']
    ring
  convert hTarget using 2
  ring

end QG.Scalar.Laboratory
