import QG.Geometry.Hamiltonian.RelativeEnergy
import QG.Geometry.Hamiltonian.VertexFields
import Mathlib.Analysis.Analytic.Order

/-! The quadratic ADM vertex on any real line through the zero label. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Geometry
open ScalarModel

private theorem gradientSquare_test_smul (t : ℝ) (f : Test) (x : Space3) :
    gradientSquare (↑(t • f)) x = t ^ 2 * gradientSquare (↑f) x := by
  change gradientSquare (fun y => t * f y) x = _
  simp only [gradientSquare, partialD_scale, mul_pow, Finset.mul_sum]

theorem freeEnergy_smul (t : ℝ) (z : Label) :
    freeEnergy (t • z) = t ^ 2 * freeEnergy z := by
  unfold freeEnergy
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [freeDensity, tensorGradient, tensorSquare, Prod.smul_fst, Prod.smul_snd,
    Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply, smul_eq_mul, gradientSquare_test_smul,
    mul_pow, ← Finset.mul_sum]
  ring

theorem energy_ray_remainder {c : Constants} (C : Chart c) (z : Label) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝 0,
      |C.energy (t • z) - t ^ 2 * freeEnergy z| ≤ K * |t| ^ 3 := by
  obtain ⟨K, _, hK⟩ := relative_energy_near c
  have ht : Tendsto (fun t : ℝ => includeLabel 5 (t • z)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
    exact ((includeLabel 5).continuous.comp h).tendsto' 0 0 (by simp)
  refine ⟨K * ‖includeLabel 5 z‖ * freeEnergy z, ?_⟩
  have he := (einsteinGerm c 5).agrees C (by decide) (rayLabel z)
  filter_upwards [ht.eventually hK, he] with t h₁ h₂
  rw [rayLabel_apply] at h₂
  change einsteinSolve c (t • z) = _ at h₂
  have h := h₁ (t • z) rfl
  rw [Chart.energy, ← h₂, ← freeEnergy_smul]
  calc
    _ ≤ K * ‖includeLabel 5 (t • z)‖ * freeEnergy (t • z) := h
    _ = _ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, freeEnergy_smul, ← sq_abs t]
      ring

private theorem rayCoeff_zero_of_cubic {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {K : ℝ}
    (hK : ∀ᶠ t : ℝ in 𝓝 0, |f t| ≤ K * |t| ^ 3) {n : ℕ} (hn : n < 3) :
    rayCoeff n f = 0 := by
  suffices ho : (3 : ℕ∞) ≤ analyticOrderAt f 0 by
    rw [rayCoeff, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp ho n hn, zero_div]
  generalize hm : analyticOrderAt f 0 = m
  cases m with
  | top => exact le_top
  | coe m =>
    by_contra! h
    have hm3 : m < 3 := by exact_mod_cast h
    obtain ⟨g, hg, hg₀, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hm
    have hb : ∀ᶠ t : ℝ in 𝓝[≠] 0, |g t| ≤ K * |t| ^ (3 - m) := by
      filter_upwards [hK.filter_mono nhdsWithin_le_nhds, hfg.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht he ht₀
      have htpos : 0 < |t| := abs_pos.mpr ht₀
      apply le_of_mul_le_mul_left _ (pow_pos htpos m)
      calc
        |t| ^ m * |g t| = |f t| := by rw [he, sub_zero, smul_eq_mul, abs_mul, abs_pow]
        _ ≤ K * |t| ^ 3 := ht
        _ = |t| ^ m * (K * |t| ^ (3 - m)) := by
          rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hm3.le]
    have hr : ContinuousAt (fun t : ℝ => K * |t| ^ (3 - m)) 0 := by fun_prop
    have hlim := le_of_tendsto_of_tendsto hg.continuousAt.abs.continuousWithinAt
      hr.continuousWithinAt hb
    simp [zero_pow (show 3 - m ≠ 0 by omega)] at hlim
    exact hg₀ hlim

/-- Every chart has constant and linear coefficients zero and quadratic coefficient equal
to the free energy of the fixed label. -/
theorem energy_ray_coeff {c : Constants} (C : Chart c) (z : Label) {n : ℕ} (hn : n < 3) :
    rayCoeff n (fun t : ℝ => C.energy (t • z)) =
      if n = 2 then freeEnergy z else 0 := by
  have hA : AnalyticAt ℝ (fun t : ℝ => C.energy (t • z)) 0 :=
    (plane_bounds C (rayLabel z)).energy
  have hQ : AnalyticAt ℝ (fun t : ℝ => freeEnergy z * t ^ 2) 0 := by fun_prop
  obtain ⟨K, hK⟩ := energy_ray_remainder C z
  have h := rayCoeff_zero_of_cubic (hA.fun_sub hQ)
    (by simpa only [mul_comm (freeEnergy z)] using hK) hn
  rw [rayCoeff_sub n hA hQ, sub_eq_zero] at h
  rw [h, rayCoeff_scale]
  interval_cases n <;> norm_num [rayCoeff, iteratedDeriv_fun_pow_zero]

end QG.Geometry
