import QG.Scalar.Geometry.Normalization.VacuumZeroJets
import QG.Geometry.Constraints.Variations
import Mathlib.Analysis.Calculus.Taylor

/-! Vanishing lower Taylor coefficients and an exact fourth-order
remainder for a nonnegative scalar vacuum profile. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

theorem iteratedDeriv_affineLine {h : Function3} {n : ℕ∞ω}
    (hh : ContDiff ℝ n h) {k : ℕ} (hk : k ≤ n) (z v : Space3) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => h (z + s • v)) t =
      iteratedFDeriv ℝ k h (z + t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] Space3 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hshift : ContDiff ℝ n (fun x => h (z + x)) := hh.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv k ((fun x => h (z + x)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hshift t hk,
    iteratedFDeriv_comp_add_left]
  simp [L]

private theorem vacuum_iteratedFDeriv_one_zero {h : Function3}
    (hn : ∀ x, 0 ≤ h x) {z : Space3} (hz : h z = 0) (v : Fin 1 → Space3) :
    iteratedFDeriv ℝ 1 h z v = 0 := by
  rw [iteratedFDeriv_one_apply, fderiv_partialD]
  simp [partialD_zero_of_nonnegative_zero hn hz]

private theorem vacuum_iteratedFDeriv_two_zero {h : Function3}
    (hh : ContDiff ℝ 4 h) (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (v : Fin 2 → Space3) :
    iteratedFDeriv ℝ 2 h z v = 0 := by
  have hd := (hh.differentiable_iteratedFDeriv (m := 1) (by decide)) z
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp only [iteratedFDeriv_one_apply, Fin.tail]
  let w := v (Fin.succ 0)
  change fderiv ℝ (fun y => fderiv ℝ h y w) z (v 0) = 0
  have hw : (fun y => fderiv ℝ h y w) =
      (fun y => ∑ i, w i * partialD h i y) := by
    funext y
    nth_rw 1 [← axis_sum w]
    simp only [map_sum, map_smul, smul_eq_mul, partialD]
  rw [hw, fderiv_partialD]
  have hD (j : Axis) : partialD (fun y => ∑ i, w i * partialD h i y) j z = 0 := by
    rw [partialD_sum Finset.univ]
    · simp only [partialD_scale, partialD₂_eq_zero_of_vacuum_polynomial_zero hh hn he hz,
        mul_zero, Finset.sum_const_zero]
    · intro i _
      exact ((partialD_smooth (m := 3) hh i).differentiable (by decide) z).const_mul (w i)
  simp [hD]

private theorem cubic_line_jet_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hn : ∀ t, 0 ≤ f t) (h0 : f 0 = 0) (h1 : iteratedDeriv 1 f 0 = 0)
    (h2 : iteratedDeriv 2 f 0 = 0) : iteratedDeriv 3 f 0 = 0 := by
  have hp (t : ℝ) : taylorWithinEval f 3 univ 0 t = t^3 * (iteratedDeriv 3 f 0 / 6) := by
    norm_num [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
      show (1 : ℕ) = 0 + 1 from rfl, iteratedDerivWithin_univ, h0, h1, h2, Nat.factorial]
    ring
  have ht := Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ)) hf.contDiffOn
  simp only [nhdsWithin_univ, sub_zero, hp] at ht
  have hside {s : Set ℝ} (hs : ∀ᶠ t in 𝓝[s] (0 : ℝ), t ≠ 0) :
      Tendsto (fun t => f t / t^3) (𝓝[s] (0 : ℝ)) (𝓝 (iteratedDeriv 3 f 0 / 6)) := by
    have h := (ht.mono_left (nhdsWithin_le_nhds (s := s))).add_const (iteratedDeriv 3 f 0 / 6)
    rw [zero_add] at h
    refine h.congr' (hs.mono fun t htn => ?_)
    rw [sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 htn)]
    ring
  have hp₀ : 0 ≤ iteratedDeriv 3 f 0 / 6 := by
    apply ge_of_tendsto (hside (s := Ioi 0) ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin).mono fun _ ht =>
      ne_of_gt (mem_Ioi.mp ht)))
    filter_upwards [(show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin)] with t ht
    exact div_nonneg (hn t) (pow_nonneg (le_of_lt ht) 3)
  have hm₀ : iteratedDeriv 3 f 0 / 6 ≤ 0 := by
    apply le_of_tendsto (hside (s := Iio 0) ((show ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Iio (0 : ℝ) from self_mem_nhdsWithin).mono fun _ ht =>
      ne_of_lt (mem_Iio.mp ht)))
    filter_upwards [(show ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Iio (0 : ℝ) from self_mem_nhdsWithin)] with t ht
    exact div_nonpos_of_nonneg_of_nonpos (hn t) ((Odd.pow_neg (by decide : Odd 3) ht).le)
  linarith

/-- All cubic directional Taylor coefficients vanish at every zero. -/
theorem vacuum_cubic_directional_jet_zero {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (v : Space3) :
    iteratedFDeriv ℝ 3 h z (fun _ => v) = 0 := by
  let f : ℝ → ℝ := fun t => h (z + t • v)
  have hf : ContDiff ℝ 3 f := (hh.of_le (by decide)).comp
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hjet (k : ℕ) (hk : k ≤ (4 : ℕ∞ω)) :
      iteratedDeriv k f 0 = iteratedFDeriv ℝ k h z (fun _ => v) := by
    simpa only [f, zero_smul, add_zero] using iteratedDeriv_affineLine hh hk z v 0
  rw [← hjet 3 (by decide)]
  apply cubic_line_jet_zero hf (fun t => hn _) (by simpa [f] using hz)
  · rw [hjet 1 (by decide)]
    exact vacuum_iteratedFDeriv_one_zero hn hz _
  · rw [hjet 2 (by decide)]
    exact vacuum_iteratedFDeriv_two_zero hh hn he hz _


/-- On a segment starting at a zero the value of the profile is exactly
the quartic derivative along the segment, divided by four factorial. -/
theorem vacuum_quartic_segment_remainder {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (v : Space3) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      h (z + v) = iteratedFDeriv ℝ 4 h (z + t • v) (fun _ => v) / 24 := by
  let f : ℝ → ℝ := fun t => h (z + t • v)
  have hf : ContDiff ℝ 4 f :=
    hh.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hjet (k : ℕ) (hk : k ≤ (4 : ℕ∞ω)) :
      iteratedDeriv k f 0 = iteratedFDeriv ℝ k h z (fun _ => v) := by
    simpa only [f, zero_smul, add_zero] using iteratedDeriv_affineLine hh hk z v 0
  have hd1 : iteratedDeriv 1 f 0 = 0 :=
    (hjet 1 (by decide)).trans (vacuum_iteratedFDeriv_one_zero hn hz _)
  have hd2 : iteratedDeriv 2 f 0 = 0 :=
    (hjet 2 (by decide)).trans (vacuum_iteratedFDeriv_two_zero hh hn he hz _)
  have hd3 : iteratedDeriv 3 f 0 = 0 :=
    (hjet 3 (by decide)).trans (vacuum_cubic_directional_jet_zero hh hn he hz _)
  have h0 : f 0 = 0 := by simpa [f] using hz
  have hd (k : ℕ) (hk : k ≤ (4 : ℕ∞ω)) :
      iteratedDerivWithin k f (uIcc (0 : ℝ) 1) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
      (hf.contDiffAt.of_le hk) left_mem_uIcc
  have hp : taylorWithinEval f 3 (uIcc (0 : ℝ) 1) 0 1 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, taylorWithinEval_succ, hd 3 (by decide), hd3]
    rw [show (2 : ℕ) = 1 + 1 from rfl, taylorWithinEval_succ, hd 2 (by decide), hd2]
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, hd 1 (by decide), hd1]
    simp [h0]
  obtain ⟨t, ht, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) (show (0 : ℝ) ≠ 1 from zero_ne_one) hf.contDiffOn
  have hseg : t ∈ Ioo (0 : ℝ) 1 := by
    rwa [uIoo_of_le zero_le_one] at ht
  refine ⟨t, hseg, ?_⟩
  rw [hp, sub_zero, iteratedDeriv_affineLine hh (k := 4) (by decide) z v t] at hEq
  norm_num [Nat.factorial] at hEq
  simpa [f] using hEq

/-- The quartic remainder is bounded by the operator norm of the fourth
derivative on the segment. -/
theorem vacuum_quartic_growth_bound {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (v : Space3) {M : ℝ}
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1, ‖iteratedFDeriv ℝ 4 h (z + t • v)‖ ≤ M) :
    h (z + v) ≤ M * ‖v‖^4 / 24 := by
  obtain ⟨t, ht, htval⟩ := vacuum_quartic_segment_remainder hh hn he hz v
  rw [htval]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    iteratedFDeriv ℝ 4 h (z + t • v) (fun _ => v) ≤
        ‖iteratedFDeriv ℝ 4 h (z + t • v) (fun _ => v)‖ := le_abs_self _
    _ ≤ ‖iteratedFDeriv ℝ 4 h (z + t • v)‖ * ‖v‖^4 := by
      simpa using (iteratedFDeriv ℝ 4 h (z + t • v)).le_opNorm (fun _ => v)
    _ ≤ M * ‖v‖^4 := mul_le_mul_of_nonneg_right (hM t ht) (by positivity)

/-- The error after freezing the fourth derivative at the segment's
initial zero is controlled by its operator-norm oscillation on that segment. -/
theorem vacuum_frozen_quartic_error {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (v : Space3) {M : ℝ}
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 4 h (z + t • v) - iteratedFDeriv ℝ 4 h z‖ ≤ M) :
    ‖h (z + v) - iteratedFDeriv ℝ 4 h z (fun _ => v) / 24‖ ≤
      M * ‖v‖^4 / 24 := by
  obtain ⟨t, ht, htval⟩ := vacuum_quartic_segment_remainder hh hn he hz v
  let A := iteratedFDeriv ℝ 4 h (z + t • v) - iteratedFDeriv ℝ 4 h z
  have hEq : h (z + v) - iteratedFDeriv ℝ 4 h z (fun _ => v) / 24 =
      A (fun _ => v) / 24 := by
    rw [htval]
    simp [A, sub_div]
  rw [hEq, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ‖A (fun _ => v)‖ ≤ ‖A‖ * ‖v‖^4 := by simpa using A.le_opNorm (fun _ => v)
    _ ≤ M * ‖v‖^4 := mul_le_mul_of_nonneg_right (hM t ht) (by positivity)

/-- A direction with nonzero fourth-order coefficient defines a smooth
scalar equation containing the vacuum zero set near that point. -/
theorem vacuum_zero_set_regular_equation {h : Function3} (hh : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z v : Space3} (h4 : iteratedFDeriv ℝ 4 h z (fun _ => v) ≠ 0) :
    ∃ g : Function3, ContDiff ℝ 1 g ∧ (∀ x, h x = 0 → g x = 0) ∧
      fderiv ℝ g z v ≠ 0 := by
  let g : Function3 := fun x => iteratedFDeriv ℝ 3 h x (fun _ => v)
  refine ⟨g, ?_, fun x hx => vacuum_cubic_directional_jet_zero hh hn he hx v, ?_⟩
  · have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ 3 h) :=
      hh.iteratedFDeriv_right (m := 1) (i := 3) (by decide)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => Space3) ℝ (fun _ : Fin 3 => v)).contDiff.comp hd
  · have hd := (hh.differentiable_iteratedFDeriv (m := 3) (by decide)) z
    have hEq := hd.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 4 => v)
    exact hEq ▸ h4

end QG.Scalar.Geometry
