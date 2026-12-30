import QG.Approximation.Symbols.Screen

/-! Compact spectral truncations inside the Schwartz TT and scalar
spaces. They preserve reality, commute with differentiation, and
converge in the original topology. -/

noncomputable section
open Set Filter SchwartzMap
open scoped Topology ContDiff
namespace QG.Approximation
open ScalarModel QG.Geometry

def window : ContDiffBump (0:Space3) := ⟨1,2,by norm_num,by norm_num⟩

def taper (s : ℝ) (k : Space3) : ℝ := window (s • k)

theorem taper_growth (s : ℝ) : Function.HasTemperateGrowth (taper s) :=
  (window.hasCompactSupport.hasTemperateGrowth window.contDiff).comp
    (s • ContinuousLinearMap.id ℝ Space3).hasTemperateGrowth

theorem taper_even (s : ℝ) (k : Space3) : taper s (-k) = taper s k := by
  simp only [taper, smul_neg, window.neg]

theorem taper_inside {R : ℝ} (hR : 0 < R) {k : Space3} (hk : ‖k‖ ≤ R) :
    taper R⁻¹ k = 1 := by
  apply window.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hR]
  simpa [window]

theorem taper_outside {R : ℝ} (hR : 0 < R) {k : Space3} (hk : 2*R ≤ ‖k‖) :
    taper R⁻¹ k = 0 := by
  apply window.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ hR]
  simpa [window, mul_comm R]

def windowMap (s : ℝ) : SpectrumTest →L[ℝ] SpectrumTest := smulLeftCLM ℂ (taper s)

theorem window_apply (s : ℝ) (u : SpectrumTest) (k : Space3) :
    windowMap s u k = taper s k • u k :=
  smulLeftCLM_apply_apply (taper_growth s) _ _

theorem window_zero (u : SpectrumTest) : windowMap 0 u = u := by
  ext k
  have he : window 0 = 1 := window.one_of_mem_closedBall (by simp [window])
  rw [window_apply, taper, zero_smul, he, one_smul]

theorem taper_bound (n : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ∀ k, ‖iteratedFDeriv ℝ n (taper s) k‖ ≤ C := by
  obtain ⟨C,hC⟩ := (window.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) n).exists_bound_of_continuous
    ((window.contDiff (n := ⊤)).continuous_iteratedFDeriv (by simp))
  refine ⟨C,fun s hs k => ?_⟩
  unfold taper
  rw [iteratedFDeriv_comp_const_smul s ((window.contDiff (n := ⊤)).of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (pow_nonneg hs.1 _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hs.1 hs.2)).trans (hC _)

theorem window_bound (u : SpectrumTest) (k n : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖^k * ‖iteratedFDeriv ℝ n (windowMap s u) x‖ ≤ C := by
  choose C hC using taper_bound
  refine ⟨∑ j ∈ Finset.range (n+1),
    (n.choose j : ℝ) * C j * SchwartzMap.seminorm ℝ k (n-j) u, fun s hs x => ?_⟩
  rw [show ⇑(windowMap s u) = fun y => taper s y • u y from funext (window_apply s u)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_smul_le (taper_growth s).1 (u.smooth ⊤) x
      (by simp : (n:ℕ∞ω) ≤ ∞)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hb := hC j s hs x
  have hn := (norm_nonneg _).trans hb
  rw [mul_left_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    (le_seminorm ℝ _ _ _ _) (by positivity) (by positivity)

theorem window_continuous (u : SpectrumTest) :
    Continuous (fun s : Icc (0:ℝ) 1 => windowMap s.val u) := by
  let e : Icc (0:ℝ) 1 → Code := fun s => (s.val,0)
  have he : Continuous e := continuous_subtype_val.prodMk continuous_const
  have hs : SmoothFamily (fun t : Code => ⇑(windowMap t.1 u)) := by
    change ContDiff ℝ ∞ (fun p : Code × Space3 => windowMap p.1.1 u p.2)
    simp_rw [window_apply, taper]
    exact (window.contDiff.comp (contDiff_fst.fst.smul contDiff_snd)).smul
      ((u.smooth ⊤).comp contDiff_snd)
  apply continuous_schwartz
  · intro n
    have hc := (hs.iterated n).continuous.comp ((he.comp continuous_fst).prodMk continuous_snd)
    exact hc
  intro k n
  obtain ⟨C,hC⟩ := window_bound u k n
  exact ⟨C,fun s => hC s.val s.property⟩

theorem window_limit (u : SpectrumTest) :
    Tendsto (fun R : ℝ => windowMap R⁻¹ u) atTop (𝓝 u) := by
  let p := projIcc (0:ℝ) 1 zero_le_one
  have hl : Tendsto (fun R : ℝ => p R⁻¹) atTop (𝓝 (p 0)) :=
    continuous_projIcc.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hc := ((window_continuous u).tendsto (p 0)).comp hl
  have hz : (p 0).val = 0 := by simp [p]
  rw [hz, window_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have he : x⁻¹ ∈ Icc (0:ℝ) 1 := ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hx⟩
  simp only [p, Function.comp_apply, projIcc_of_mem _ he]

end QG.Approximation
