import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-! Radial scalar-wave coefficients at a regular characteristic vertex. -/

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem right_jet_eq {f g : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0)
    (h : f =ᶠ[𝓝[>] (0 : ℝ)] g) : iteratedDeriv n f 0 = iteratedDeriv n g 0 := by
  have h₀ := tendsto_nhds_unique
    (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)
  have hI : UniqueDiffOn ℝ (insert (0 : ℝ) (Ioi 0)) := by
    rw [Ioi_insert]
    exact uniqueDiffOn_Ici _
  have hAt : (0 : ℝ) ∈ insert (0 : ℝ) (Ioi 0) := mem_insert _ _
  rw [← iteratedDerivWithin_eq_iteratedDeriv hI hf hAt,
    ← iteratedDerivWithin_eq_iteratedDeriv hI hg hAt]
  have hIns : f =ᶠ[𝓝[insert (0 : ℝ) (Ioi 0)] 0] g := mem_nhdsWithin_insert.mpr ⟨h₀,h⟩
  exact hIns.iteratedDerivWithin_eq h₀

private theorem vertex_mul_two {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun r => f r * g r) 0 =
      f 0 * iteratedDeriv 2 g 0 + 2 * deriv f 0 * deriv g 0 +
      iteratedDeriv 2 f 0 * g 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ, Nat.choose]

private theorem vertex_mul_three {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 3 f 0) (hg : ContDiffAt ℝ 3 g 0) :
    iteratedDeriv 3 (fun r => f r * g r) 0 =
      f 0 * iteratedDeriv 3 g 0 + 3 * deriv f 0 * iteratedDeriv 2 g 0 +
      3 * iteratedDeriv 2 f 0 * deriv g 0 + iteratedDeriv 3 f 0 * g 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Matching the second and third derivatives of the regular radial wave
identity gives the first two radial jets of the scalar gradient. -/
theorem faceScalarVertex_coefficients {F U K V : ℝ → ℝ}
    (hF : ContDiffAt ℝ ∞ F 0) (hU : ContDiffAt ℝ ∞ U 0)
    (hK : ContDiffAt ℝ ∞ K 0) (hV : ContDiffAt ℝ ∞ V 0)
    (hK₀ : K 0 = 1) (hK₁ : deriv K 0 = 0) (hV₀ : V 0 = 0)
    (hV' : deriv V =ᶠ[𝓝[>] (0 : ℝ)] K)
    (hWave : (fun r => 2 * (r * U r + r^2 * deriv U r)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun r => r * (K r * F r) + V r * F r + (r * V r) * deriv F r)) :
    3 * deriv F 0 = 4 * deriv U 0 ∧
      2 * deriv (deriv F) 0 = 3 * deriv (deriv U) 0 -
        (2/3) * deriv (deriv K) 0 * F 0 := by
  have hF' := hF.derivWithin (m := ∞) (by simp)
  have hU' := hU.derivWithin (m := ∞) (by simp)
  have hD := hV.derivWithin (m := ∞) (by simp)
  have hV₁ : deriv V 0 = 1 := by
    have h := right_jet_eq (n := 0) (hD.of_le (by simp)) (hK.of_le (by simp)) hV'
    simpa only [iteratedDeriv_zero,hK₀] using h
  have hV₂ : iteratedDeriv 2 V 0 = 0 := by
    rw [iteratedDeriv_succ']
    simpa [hK₁] using right_jet_eq (n := 1) (hD.of_le (by simp)) (hK.of_le (by simp)) hV'
  have hV₃ : iteratedDeriv 3 V 0 = iteratedDeriv 2 K 0 := by
    rw [iteratedDeriv_succ']
    exact right_jet_eq (hD.of_le (by simp)) (hK.of_le (by simp)) hV'
  have hR : ContDiffAt ℝ ∞ (fun r : ℝ => r) 0 := contDiffAt_id
  have hR₂ := hR.pow 2
  have hL := (contDiffAt_const (c := (2 : ℝ))).mul ((hR.mul hU).add (hR₂.mul hU'))
  have hA := ((hR.mul (hK.mul hF)).add (hV.mul hF)).add ((hR.mul hV).mul hF')
  have h₂ := right_jet_eq (n := 2) (hL.of_le (by simp)) (hA.of_le (by simp)) hWave
  have h₃ := right_jet_eq (n := 3) (hL.of_le (by simp)) (hA.of_le (by simp)) hWave
  have hVt₂ : iteratedDeriv 2 (fun r => r * V r) 0 = 2 := by
    rw [vertex_mul_two (hR.of_le (by simp)) (hV.of_le (by simp))]
    norm_num [iteratedDeriv_fun_id, hV₁]
  have hVt₃ : iteratedDeriv 3 (fun r => r * V r) 0 = 0 := by
    rw [vertex_mul_three (hR.of_le (by simp)) (hV.of_le (by simp))]
    norm_num [iteratedDeriv_fun_id, hV₂]
  rw [iteratedDeriv_const_mul _ (((hR.mul hU).add (hR₂.mul hU')).of_le (by simp)),
    iteratedDeriv_fun_add ((hR.mul hU).of_le (by simp)) ((hR₂.mul hU').of_le (by simp)),
    iteratedDeriv_fun_add (((hR.mul (hK.mul hF)).add (hV.mul hF)).of_le (by simp))
      (((hR.mul hV).mul hF').of_le (by simp)),
    iteratedDeriv_fun_add ((hR.mul (hK.mul hF)).of_le (by simp)) ((hV.mul hF).of_le (by simp)),
    vertex_mul_two (hR.of_le (by simp)) (hU.of_le (by simp)),
    vertex_mul_two (hR₂.of_le (by simp)) (hU'.of_le (by simp)),
    vertex_mul_two (hR.of_le (by simp)) ((hK.mul hF).of_le (by simp)),
    vertex_mul_two (hV.of_le (by simp)) (hF.of_le (by simp)),
    vertex_mul_two ((hR.mul hV).of_le (by simp)) (hF'.of_le (by simp)), hVt₂] at h₂
  rw [iteratedDeriv_const_mul _ (((hR.mul hU).add (hR₂.mul hU')).of_le (by simp)),
    iteratedDeriv_fun_add ((hR.mul hU).of_le (by simp)) ((hR₂.mul hU').of_le (by simp)),
    iteratedDeriv_fun_add (((hR.mul (hK.mul hF)).add (hV.mul hF)).of_le (by simp))
      (((hR.mul hV).mul hF').of_le (by simp)),
    iteratedDeriv_fun_add ((hR.mul (hK.mul hF)).of_le (by simp)) ((hV.mul hF).of_le (by simp)),
    vertex_mul_three (hR.of_le (by simp)) (hU.of_le (by simp)),
    vertex_mul_three (hR₂.of_le (by simp)) (hU'.of_le (by simp)),
    vertex_mul_three (hR.of_le (by simp)) ((hK.mul hF).of_le (by simp)),
    vertex_mul_three (hV.of_le (by simp)) (hF.of_le (by simp)),
    vertex_mul_three ((hR.mul hV).of_le (by simp)) (hF'.of_le (by simp)), hVt₂, hVt₃,
    vertex_mul_two (hK.of_le (by simp)) (hF.of_le (by simp))] at h₃
  have hkf := ((hK.differentiableAt (by simp)).hasDerivAt.fun_mul
    (hF.differentiableAt (by simp)).hasDerivAt).deriv
  have hrv := ((hR.differentiableAt (by simp)).hasDerivAt.fun_mul
    (hV.differentiableAt (by simp)).hasDerivAt).deriv
  have hSquare : deriv (fun r : ℝ => r^2) 0 = 0 := by
    simp
  norm_num [iteratedDeriv_fun_id, iteratedDeriv_fun_pow_zero, hK₀, hK₁,
    hV₀, hV₁, hV₂, hV₃, hkf, hrv, hSquare] at h₂ h₃
  simp only [iteratedDeriv_succ' (n := 1), iteratedDeriv_one] at h₃
  exact ⟨by linarith only [h₂],by linarith only [h₃]⟩

end QG.Scalar.Laboratory
