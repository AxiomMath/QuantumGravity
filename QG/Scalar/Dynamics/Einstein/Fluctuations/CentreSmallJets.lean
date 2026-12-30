import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreJets

/-! Centre jets on shrinking signed segments from the jets at zero. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem centre_jet_step {f : ℝ → F} {r B : ℝ} {j : ℕ} (hj : j ≤ 2)
    (hSmooth : ∀ u ∈ uIcc 0 r, ContDiffAt ℝ 3 f u)
    (hBound : ∀ u ∈ uIcc 0 r, ‖iteratedDeriv (j+1) f u‖ ≤ B)
    {u : ℝ} (hu : u ∈ uIcc 0 r) :
    ‖iteratedDeriv j f u - iteratedDeriv j f 0‖ ≤ B * |r| := by
  have hDiff (s : ℝ) (hs : s ∈ uIcc 0 r) : DifferentiableAt ℝ (iteratedDeriv j f) s := by
    have h := hSmooth s hs
    interval_cases j
    · simpa only [iteratedDeriv_zero] using h.differentiableAt (by norm_num)
    · simpa only [iteratedDeriv_one] using (h.derivWithin (m := 2) (by norm_num)).differentiableAt
        (by norm_num)
    · rw [show (2 : ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((h.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le hDiff
    (fun s hs => by rw [← iteratedDeriv_succ]; exact hBound s hs)
    (convex_uIcc (0 : ℝ) r) left_mem_uIcc hu
  have hB : 0 ≤ B := (norm_nonneg _).trans (hBound 0 left_mem_uIcc)
  have hAbs : |u| ≤ |r| := abs_le.mpr (uIcc_subset_Icc
    ⟨neg_nonpos.mpr (abs_nonneg r), abs_nonneg r⟩ (abs_le.mp le_rfl) hu)
  exact (by simpa only [sub_zero, Real.norm_eq_abs] using hMean :
    ‖iteratedDeriv j f u - iteratedDeriv j f 0‖ ≤ B * |u|).trans
      (mul_le_mul_of_nonneg_left hAbs hB)

/-- A vanishing third-derivative price times the signed segment length
moves all three fitted centre jets from zero to any point of the segment. -/
theorem response_centre_small_jets {Y : ℕ → ℝ → F} {E : ℝ → F} {r C : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hSmooth : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (r n), ContDiffAt ℝ 3 (Y n) u)
    (hZero : ∀ᶠ n in atTop, Y n 0 = E 0)
    (hFirst : ∀ᶠ n in atTop, deriv (Y n) 0 = deriv E 0)
    (hSecond : Tendsto (fun n => iteratedDeriv 2 (Y n) 0) atTop (𝓝 (iteratedDeriv 2 E 0)))
    (hThird : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (r n), ‖iteratedDeriv 3 (Y n) u‖ ≤ C n)
    (hPrice : Tendsto (fun n => C n * |r n|) atTop (𝓝 0)) :
    ∀ t : ℕ → ℝ, (∀ n, t n ∈ Icc (0 : ℝ) 1) →
      (∀ᶠ n in atTop, ContDiffAt ℝ 2 (Y n) (r n * t n)) ∧
      ∀ k : ℕ, k ≤ 2 → Tendsto (fun n => iteratedDeriv k (Y n) (r n * t n)) atTop
        (𝓝 (iteratedDeriv k E 0)) := by
  have hrAbs : Tendsto (fun n => |r n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hr.abs
  let d₂ (n : ℕ) := C n * |r n|
  let B₂ (n : ℕ) := d₂ n + ‖iteratedDeriv 2 (Y n) 0‖
  let d₁ (n : ℕ) := B₂ n * |r n|
  let B₁ (n : ℕ) := d₁ n + ‖deriv E 0‖
  let d₀ (n : ℕ) := B₁ n * |r n|
  have hShift₂ : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (r n),
      ‖iteratedDeriv 2 (Y n) u - iteratedDeriv 2 (Y n) 0‖ ≤ d₂ n := by
    filter_upwards [hSmooth, hThird] with n hS hT u hu
    exact centre_jet_step (j := 2) le_rfl hS hT hu
  have hShift₁ : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (r n),
      ‖iteratedDeriv 1 (Y n) u - iteratedDeriv 1 (Y n) 0‖ ≤ d₁ n := by
    filter_upwards [hSmooth, hShift₂] with n hS hShift u hu
    refine centre_jet_step (j := 1) (by decide) hS (B := B₂ n) ?_ hu
    intro v hv
    have h := norm_add_le (iteratedDeriv 2 (Y n) v - iteratedDeriv 2 (Y n) 0)
      (iteratedDeriv 2 (Y n) 0)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hShift v hv) le_rfl)
  have hShift₀ : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (r n),
      ‖iteratedDeriv 0 (Y n) u - iteratedDeriv 0 (Y n) 0‖ ≤ d₀ n := by
    filter_upwards [hSmooth, hShift₁, hFirst] with n hS hShift hAtZero u hu
    refine centre_jet_step (j := 0) (by decide) hS (B := B₁ n) ?_ hu
    intro v hv
    have h := norm_add_le (iteratedDeriv 1 (Y n) v - iteratedDeriv 1 (Y n) 0)
      (iteratedDeriv 1 (Y n) 0)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hShift v hv) (by rw [iteratedDeriv_one, hAtZero]))
  have hd₁ : Tendsto d₁ atTop (𝓝 0) := by
    have hB₂ : Tendsto B₂ atTop (𝓝 ‖iteratedDeriv 2 E 0‖) := by
      simpa only [B₂, zero_add] using hPrice.add hSecond.norm
    simpa only [d₁, mul_zero] using hB₂.mul hrAbs
  have hd₀ : Tendsto d₀ atTop (𝓝 0) := by
    have hB₁ : Tendsto B₁ atTop (𝓝 ‖deriv E 0‖) := by
      simpa only [B₁, zero_add] using hd₁.add tendsto_const_nhds
    simpa only [d₀, mul_zero] using hB₁.mul hrAbs
  intro t ht
  have hSegment (n : ℕ) : r n * t n ∈ uIcc 0 (r n) := by
    simpa only [smul_eq_mul, mul_comm] using
      (convex_uIcc (𝕜 := ℝ) (0 : ℝ) (r n)).smul_mem_of_zero_mem left_mem_uIcc right_mem_uIcc (ht n)
  refine ⟨hSmooth.mono (fun n hn => (hn _ (hSegment n)).of_le (by norm_num)), fun k hk => ?_⟩
  have hShift : Tendsto (fun n => iteratedDeriv k (Y n) (r n * t n) - iteratedDeriv k (Y n) 0)
      atTop (𝓝 0) := by
    interval_cases k
    · exact squeeze_zero_norm' (hShift₀.mono fun n hn => hn _ (hSegment n)) hd₀
    · exact squeeze_zero_norm' (hShift₁.mono fun n hn => hn _ (hSegment n)) hd₁
    · exact squeeze_zero_norm' (hShift₂.mono fun n hn => hn _ (hSegment n)) hPrice
  have hBase : Tendsto (fun n => iteratedDeriv k (Y n) 0) atTop (𝓝 (iteratedDeriv k E 0)) := by
    interval_cases k
    · simp only [iteratedDeriv_zero]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => E 0) atTop (𝓝 (E 0))).congr'
        (hZero.mono fun _ hn => hn.symm)
    · simp only [iteratedDeriv_one]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => deriv E 0) atTop (𝓝 (deriv E 0))).congr'
        (hFirst.mono fun _ hn => hn.symm)
    · exact hSecond
  simpa only [sub_add_cancel, zero_add] using hShift.add hBase

end QG.Scalar.Fields
