import QG.Scalar.Scattering.Shifts.Shift

/-! The soft shift comparison is uniform in the frequency and the base phase. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private cis_norm from QG.Scalar.Scattering.Shifts.Shift

private theorem tendsto_cis_zero : Tendsto cis (𝓝 (0 : ℝ)) (𝓝 1) := by
  have hc : Continuous cis := by unfold cis; fun_prop
  have h0 : cis 0 = 1 := by simp [cis]
  rw [← h0]
  exact hc.continuousAt

private theorem norm_shiftChar_small_outside {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ (1 : ℝ), ∀ x : ℝ, R < |x| → ‖shiftChar x‖ < ε := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp tendsto_shiftChar_atTop ε hε)
  obtain ⟨b, hb⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp tendsto_shiftChar_atBot ε hε)
  let R := max 1 (max a (-b))
  have hRa : a ≤ R := (le_max_left a (-b)).trans (le_max_right 1 (max a (-b)))
  have hRb : -b ≤ R := (le_max_right a (-b)).trans (le_max_right 1 (max a (-b)))
  refine ⟨R, le_max_left 1 _, fun x hx => ?_⟩
  by_cases hSign : 0 ≤ x
  · rw [abs_of_nonneg hSign] at hx
    simpa only [dist_zero_right] using ha x (hRa.trans hx.le)
  · rw [abs_of_neg (lt_of_not_ge hSign)] at hx
    have hxb : x ≤ b := by linarith only [hRb, hx]
    simpa only [dist_zero_right] using hb x hxb

private theorem norm_shiftChar_phase_sub_le (θ p x y : ℝ) :
    ‖cis (θ+p) * shiftChar x - cis θ * shiftChar y‖ ≤
      ‖cis p - 1‖ + ‖shiftChar x - shiftChar y‖ := by
  have hAdd : cis (θ+p) = cis θ * cis p := by
    simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [hAdd, mul_assoc, ← mul_sub, norm_mul, cis_norm, one_mul]
  rw [show cis p * shiftChar x - shiftChar y =
    (cis p - 1) * shiftChar x + (shiftChar x - shiftChar y) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_shiftChar_le x)

/-- Relative frequency and phase perturbations can be compared along any
filter, including families that enter and leave bounded frequency bands. -/
theorem shiftChar_phase_compare {ι : Type*} {l : Filter ι} (u θ δ ρ : ι → ℝ)
    (hδ : Tendsto δ l (𝓝 0)) (hρ : Tendsto ρ l (𝓝 1)) :
    Tendsto (fun i => cis (θ i + u i * δ i) * shiftChar (u i * ρ i) -
      cis (θ i) * shiftChar (u i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hHalf := half_pos hε
  obtain ⟨R, hR, hTail⟩ := norm_shiftChar_small_outside hHalf
  let M := 2 * R
  let S := Metric.closedBall (0 : ℝ) (M * 2)
  have hRPos : 0 < R := zero_lt_one.trans_le hR
  have hM : 0 < M := mul_pos two_pos hRPos
  have hCont := (isCompact_closedBall (0 : ℝ) (M * 2)).uniformContinuousOn_of_continuous
    continuous_shiftChar.continuousOn
  obtain ⟨d, hd, hFreq⟩ := Metric.uniformContinuousOn_iff.mp hCont (ε/2) hHalf
  have hNearPhase : {z : ℝ | dist (cis z) 1 < ε/2} ∈ 𝓝 0 :=
    Metric.tendsto_nhds.mp tendsto_cis_zero (ε/2) hHalf
  obtain ⟨s, hs, hPhase⟩ := Metric.mem_nhds_iff.mp hNearPhase
  have hδSmall : ∀ᶠ i in l, |δ i| < s/M :=
    (Metric.tendsto_nhds.mp hδ (s/M) (div_pos hs hM)).mono fun i hi => by
      simpa only [Real.dist_eq, sub_zero] using hi
  have hρSmall : ∀ᶠ i in l, |ρ i - 1| < min (1/2) (d/M) :=
    (Metric.tendsto_nhds.mp hρ (min (1/2) (d/M))
      (lt_min (by norm_num) (div_pos hd hM))).mono fun i hi => by
      simpa only [Real.dist_eq] using hi
  have hProduct {x y k : ℝ} (hx : |x| ≤ M) (hy : |y| < k/M) : |x*y| < k := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg y)).trans_lt
      (by simpa only [mul_comm] using (lt_div_iff₀ hM).mp hy)
  filter_upwards [hδSmall, hρSmall] with i hiδ hiρ
  rw [dist_zero_right]
  have hρBand := abs_lt.mp (hiρ.trans_le (min_le_left _ _))
  have hρPos : 0 < ρ i := by linarith only [hρBand.1]
  have hρLo : 1/2 ≤ |ρ i| := by rw [abs_of_pos hρPos]; linarith only [hρBand.1]
  have hρHi : |ρ i| ≤ 2 := by rw [abs_of_pos hρPos]; linarith only [hρBand.2]
  by_cases hu : |u i| ≤ M
  · have hMem (x : ℝ) (hx : |x| ≤ M * 2) : x ∈ S := by
      simpa only [S, Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx
    have huS : u i ∈ S := hMem _ (hu.trans (le_mul_of_one_le_right hM.le one_le_two))
    have hurS : u i * ρ i ∈ S := by
      apply hMem
      rw [abs_mul]
      exact mul_le_mul hu hρHi (abs_nonneg _) hM.le
    have hDist : dist (u i * ρ i) (u i) < d := by
      rw [Real.dist_eq, show u i * ρ i - u i = u i * (ρ i - 1) by ring]
      exact hProduct hu (hiρ.trans_le (min_le_right _ _))
    have hP : ‖cis (u i * δ i) - 1‖ < ε/2 := by
      rw [← dist_eq_norm]
      apply hPhase
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hProduct hu hiδ
    have hU : ‖shiftChar (u i * ρ i) - shiftChar (u i)‖ < ε/2 := by
      rw [← dist_eq_norm]
      exact hFreq _ hurS _ huS hDist
    exact (norm_shiftChar_phase_sub_le _ _ _ _).trans_lt (by linarith only [hP, hU])
  · have hLarge : M < |u i| := lt_of_not_ge hu
    have huR : R < |u i| := by dsimp only [M] at hLarge; linarith only [hR, hLarge]
    have hurR : R < |u i * ρ i| := by
      rw [abs_mul]
      calc
        R < |u i| * (1/2) := by dsimp only [M] at hLarge; linarith only [hLarge]
        _ ≤ |u i| * |ρ i| := mul_le_mul_of_nonneg_left hρLo (abs_nonneg _)
    refine (norm_sub_le _ _).trans_lt ?_
    simp only [norm_mul, cis_norm, one_mul]
    linarith only [hTail _ huR, hTail _ hurR]

/-- Vanishing frequency and phase give a normalized shift average of one. -/
theorem shiftChar_phase_zero {ι : Type*} {l : Filter ι} (u θ : ι → ℝ)
    (hu : Tendsto u l (𝓝 0)) (hθ : Tendsto θ l (𝓝 0)) :
    Tendsto (fun i => cis (θ i) * shiftChar (u i)) l (𝓝 1) := by
  have hChar : Tendsto shiftChar (𝓝 (0 : ℝ)) (𝓝 1) := by
    rw [← shiftChar_zero]
    exact continuous_shiftChar.continuousAt
  simpa only [Function.comp_apply, mul_one] using (tendsto_cis_zero.comp hθ).mul (hChar.comp hu)

end QG.Scalar.Scattering
