import QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Choose.Sum

/-! Uniform time-jet smallness of the part removed at the launch face. -/

open Filter Set
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private noncomputable def launchCutProfile (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u)

noncomputable def stationLaunchCutTransition (b r t : ℝ) : ℝ :=
  launchCutProfile (r⁻¹ * (t - (b - r)))

private theorem launchCutProfile_smooth : ContDiff ℝ ∞ launchCutProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem stationLaunchCutTransition_smooth (b r : ℝ) :
    ContDiff ℝ ∞ (stationLaunchCutTransition b r) :=
  launchCutProfile_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem stationLaunchCutTransition_one {b r t : ℝ} (hr : 0 < r)
    (ht : b - r / 2 ≤ t) : stationLaunchCutTransition b r t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  change 1 ≤ 2 * (r⁻¹ * (t - (b - r)))
  rw [mul_comm r⁻¹, ← div_eq_mul_inv]
  have h : (1:ℝ) / 2 ≤ (t - (b - r)) / r :=
    (le_div_iff₀ hr).2 (by linarith)
  linarith

private theorem launchCutTransition_zero {b r t : ℝ} (hr : 0 < r)
    (ht : t ≤ b-r) : stationLaunchCutTransition b r t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (sub_nonpos.mpr ht)))

private theorem launchCut_ninth_bound {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∃ A ≥ (0:ℝ), ∀ t x, ‖iteratedDeriv 9 (fun s => g (s,x)) t‖ ≤ A := by
  have hCont : Continuous (stationWaveTime g 9) :=
    continuous_iff_continuousAt.mpr fun z =>
      (stationWaveTime_regular 9 0 (hg.contDiffAt.of_le (by simp))).continuousAt
  obtain ⟨B, hB⟩ := hc.bddAbove_image hCont.norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t x => ?_⟩
  by_cases hz : (t,x) ∈ tsupport g
  · exact (hB ⟨(t,x), hz, rfl⟩).trans (le_max_left _ _)
  · have hOpen : (tsupport g)ᶜ ∈ 𝓝 ((t,x) : ℝ × ℝ) :=
      (isClosed_tsupport g).isOpen_compl.mem_nhds hz
    have hNear : (fun s => g (s,x)) =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
      have hLine : Tendsto (fun s : ℝ => (s,x)) (𝓝 t) (𝓝 (t,x)) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [hLine hOpen] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    rw [hNear.iteratedDeriv_eq 9, iteratedDeriv_const_zero, norm_zero]
    exact le_max_right _ _

private theorem launchCut_flat_bound {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {b : ℝ} (hz : ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0)
    {A : ℝ} (hA : 0 ≤ A) (hA9 : ∀ t x, ‖iteratedDeriv 9 (fun s => g (s,x)) t‖ ≤ A)
    {r : ℝ} (hr : 0 < r) :
    ∀ j ≤ 9, ∀ x t, t ∈ Icc (b-r) b →
      ‖iteratedDeriv j (fun s => g (s,x)) t‖ ≤ A * r^(9-j) := by
  have hAll (n : ℕ) (hn : n ≤ 9) (x t : ℝ) (ht : t ∈ Icc (b-r) b) :
      ‖iteratedDeriv (9-n) (fun s => g (s,x)) t‖ ≤ A * r^n := by
    induction n generalizing t with
    | zero => simpa using hA9 t x
    | succ n ih =>
      let k := 9 - n.succ
      have hk : k ≤ 8 := by dsimp [k]; omega
      have hNext : k + 1 = 9 - n := by dsimp [k]; omega
      have hb : b ∈ Icc (b-r) b := ⟨by linarith, le_rfl⟩
      have hs : ContDiff ℝ ∞ (fun s => g (s,x)) :=
        hg.comp (contDiff_id.prodMk contDiff_const)
      have hDerivative (u : ℝ) (hu : u ∈ Icc (b-r) b) :
          ‖deriv (iteratedDeriv k (fun s => g (s,x))) u‖ ≤ A * r^n := by
        rw [← iteratedDeriv_succ, hNext]
        exact ih (by omega) u hu
      have hDiff := ContDiff.differentiable_iteratedDeriv' k (hs.of_le (by simp))
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun u _ => hDiff u) hDerivative
        (convex_Icc (b-r) b) hb ht
      rw [hz k hk x, sub_zero, Real.norm_of_nonpos (sub_nonpos.mpr ht.2)] at hm
      change ‖iteratedDeriv k (fun s => g (s,x)) t‖ ≤ _
      calc
        _ ≤ (A * r^n) * -(t - b) := hm
        _ ≤ (A * r^n) * r := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
        _ = A * r^n.succ := by rw [pow_succ, mul_assoc]
  intro j hj x t ht
  simpa only [Nat.sub_sub_self hj] using hAll (9-j) (by omega) x t ht

private theorem launchCutProfile_bound :
    ∃ B ≥ (0:ℝ), ∀ i ≤ 8, ∀ u ∈ Icc (0:ℝ) 1, ‖iteratedDeriv i launchCutProfile u‖ ≤ B := by
  have hBounds (i : ℕ) : ∃ B : ℝ, ∀ u ∈ Icc (0:ℝ) 1,
      ‖iteratedDeriv i launchCutProfile u‖ ≤ B := by
    have h := (launchCutProfile_smooth.continuous_iteratedDeriv i (by simp)).norm
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image h.continuousOn
    exact ⟨B, fun u hu => hB ⟨u, hu, rfl⟩⟩
  choose B hB using hBounds
  refine ⟨∑ i ∈ Finset.range 9, ‖B i‖, by positivity, ?_⟩
  intro i hi u hu
  calc
    _ ≤ B i := hB i u hu
    _ ≤ ‖B i‖ := le_abs_self _
    _ ≤ ∑ j ∈ Finset.range 9, ‖B j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (B j)) (Finset.mem_range.mpr (by omega))

/-- Cutting off the flat time jets costs at most a constant times the strip width. -/
theorem stationLaunchCut_jet_bound {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {b : ℝ}
    (hz : ∀ j ≤ 8, ∀ x, iteratedDeriv j (fun t => g (t,x)) b = 0) :
    ∃ C ≥ (0:ℝ), ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ j ≤ 8, ∀ x t, t < b →
      ‖iteratedDeriv j (fun s => stationLaunchCutTransition b r s * g (s,x)) t‖ ≤ C * r := by
  obtain ⟨A, hA, hA9⟩ := launchCut_ninth_bound hg hc
  obtain ⟨B, hB, hProfile⟩ := launchCutProfile_bound
  refine ⟨2^8 * (B*A), by positivity, ?_⟩
  intro r hr hr1 j hj x t ht
  by_cases hFar : t < b-r
  · have hNear : (fun s => stationLaunchCutTransition b r s * g (s,x)) =ᶠ[𝓝 t] (0 : ℝ → ℝ) := by
      filter_upwards [gt_mem_nhds hFar] with s hs
      simp [launchCutTransition_zero hr hs.le]
    rw [hNear.iteratedDeriv_eq j, iteratedDeriv_const_zero, norm_zero]
    positivity
  have htStrip : t ∈ Icc (b-r) b := ⟨le_of_not_gt hFar, ht.le⟩
  have hu : r⁻¹ * (t - (b-r)) ∈ Icc (0:ℝ) 1 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact ⟨div_nonneg (sub_nonneg.mpr htStrip.1) hr.le,
      (div_le_iff₀ hr).2 (by linarith)⟩
  have hCut (i : ℕ) (hi : i ≤ 8) :
      ‖iteratedDeriv i (stationLaunchCutTransition b r) t‖ ≤ r⁻¹^i * B := by
    let P (u : ℝ) := launchCutProfile (r⁻¹ * u)
    change ‖iteratedDeriv i (fun s => P (s-(b-r))) t‖ ≤ _
    rw [iteratedDeriv_comp_sub_const i P (b-r)]
    change ‖iteratedDeriv i (fun u => launchCutProfile (r⁻¹ * u)) (t-(b-r))‖ ≤ _
    rw [iteratedDeriv_comp_const_mul (launchCutProfile_smooth.of_le (by simp))]
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ r⁻¹^i)]
    exact mul_le_mul_of_nonneg_left (hProfile i hi _ hu) (by positivity)
  have hs : ContDiff ℝ ∞ (fun s => g (s,x)) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  rw [iteratedDeriv_fun_mul
    ((stationLaunchCutTransition_smooth b r).contDiffAt.of_le (by simp))
    (hs.contDiffAt.of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1),
      ‖(j.choose i : ℝ) * iteratedDeriv i (stationLaunchCutTransition b r) t *
        iteratedDeriv (j-i) (fun s => g (s,x)) t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (B*A*r) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hExp : 9 - (j-i) = i + (9-j) := by omega
      have hCancel : r⁻¹^i * r^i = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
      rw [norm_mul, norm_mul, Real.norm_natCast, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc
        _ ≤ (r⁻¹^i * B) * (A * r^(9-(j-i))) :=
          mul_le_mul (hCut i (hij.trans hj))
            (launchCut_flat_bound hg hz hA hA9 hr (j-i) (by omega) x t htStrip)
            (norm_nonneg _) (by positivity)
        _ = B*A*r^(9-j) := by rw [hExp, pow_add]; linear_combination B*A*r^(9-j)*hCancel
        _ ≤ B*A*r :=
          mul_le_mul_of_nonneg_left
            (by simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ 9-j by omega))
            (by positivity)
    _ = 2^j * (B*A*r) := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; simp
    _ ≤ (2:ℝ)^8 * (B*A*r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) (by positivity)
    _ = (2:ℝ)^8 * (B*A) * r := by ring

end QG.Scalar.Measurements.Stations
