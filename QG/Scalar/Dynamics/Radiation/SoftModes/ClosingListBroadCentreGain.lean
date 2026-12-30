import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourArc

/-! The retained centre stays in the band where its velocity is controlled. -/

noncomputable section

open Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a : ℝ}

private theorem abs_lt_of_mem_signed_segment {r s : ℝ} (hr : r ∈ uIcc 0 s) (hne : r ≠ s) :
    |r| < |s| := by
  rcases le_total 0 s with hs | hs
  · rw [uIcc_of_le hs] at hr
    rw [abs_of_nonneg hr.1, abs_of_nonneg hs]
    exact lt_of_le_of_ne hr.2 hne
  · rw [uIcc_of_ge hs] at hr
    rw [abs_of_nonpos hr.2, abs_of_nonpos hs, neg_lt_neg_iff]
    exact lt_of_le_of_ne hr.1 hne.symm

/-- A velocity bound on the enlarged amplitude band gives the displacement
bound throughout the signed interval. -/
theorem BroadColourCentre.gain {l t H ε : ℝ} {p g : ℝ → Amp} {α : ℝ → ℝ} {j : ℕ} {b : Bool}
    (hc : BroadColourCentre C w δ a j b l t p g α) (hl : 1 ≤ l)
    (hi : normAmp (toAmp c (p 0)) ≤ H) (hε : 0 < ε) (ht : ε*|t| < c.hbar)
    (h : ∀ s ∈ uIcc 0 t, normAmp (toAmp c (p s)) ≤ H+1 →
      c.hbar/l * normAmp (g s) ≤ ε) :
    ∀ s ∈ uIcc 0 t, normAmp (toAmp c (p s)) ≤ H+1 ∧
      normAmp (toAmp c (p s) - toAmp c (p 0)) ≤ ε*|t|/c.hbar := by
  let I := uIcc 0 t
  let F (s : ℝ) := ampLp (toAmp c (p s))
  have hl₀ := zero_lt_one.trans_le hl
  have hNorm (s : ℝ) : ‖F s‖ = normAmp (toAmp c (p s)) := ampLp_norm (hc.regular s)
  have hInit : ‖F 0‖ ≤ H := (hNorm 0).trans_le hi
  have hRescale : (fun q => l⁻¹ • ampLp (broadLabel c l p q)) = F := by
    funext q
    change l⁻¹ • ampLp (l • toAmp c (p q)) = F q
    have hEq : ampLp (l • toAmp c (p q)) = l • F q :=
      ampLp_smul (l : ℂ) (hc.regular q)
    rw [hEq, smul_smul, inv_mul_cancel₀ hl₀.ne', one_smul]
  have hDeriv (s : ℝ) (hs : s ∈ I) : HasDerivAt F (l⁻¹ • ampLp (g s)) s := by
    have hd := (hc.derivative s hs).const_smul l⁻¹
    change HasDerivAt (fun q => l⁻¹ • ampLp (broadLabel c l p q)) (l⁻¹ • ampLp (g s)) s at hd
    rwa [hRescale] at hd
  have hCont : ContinuousOn (fun s => ‖F s‖) I :=
    (show ContinuousOn F I from fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt).norm
  have hSpeed (s : ℝ) (hs : s ∈ I) (hBand : ‖F s‖ ≤ H+1) :
      ‖l⁻¹ • ampLp (g s)‖ ≤ ε/c.hbar := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl₀.le), ampLp_norm (hc.velocity s hs).1]
    apply (le_div_iff₀ c.quantum).mpr
    calc
      _ = c.hbar/l * normAmp (g s) := by rw [div_eq_mul_inv]; ring
      _ ≤ ε := h s hs (by rwa [hNorm] at hBand)
  have hMean {s : ℝ} (hs : s ∈ I) (hBand : ∀ r ∈ uIcc 0 s, ‖F r‖ ≤ H+1) :
      ‖F s - F 0‖ ≤ ε*|t|/c.hbar := by
    have hSub : uIcc 0 s ⊆ I := uIcc_subset_uIcc_left hs
    have hMv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := uIcc 0 s) (fun r hr => (hDeriv r (hSub hr)).hasDerivWithinAt)
      (fun r hr => hSpeed r (hSub hr) (hBand r hr)) (convex_uIcc 0 s)
      left_mem_uIcc right_mem_uIcc
    have hAbs : |s| ≤ |t| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hs
    rw [sub_zero, Real.norm_eq_abs] at hMv
    calc
      _ ≤ (ε/c.hbar) * |s| := hMv
      _ ≤ (ε/c.hbar) * |t| := mul_le_mul_of_nonneg_left hAbs (div_nonneg hε.le c.quantum.le)
      _ = _ := by ring
  have hGainLt : ε*|t|/c.hbar < 1 := by
    apply (div_lt_iff₀ c.quantum).mpr
    simpa only [one_mul] using ht
  have hCross {s : ℝ} (hs : s ∈ I) (hOut : H+1 ≤ ‖F s‖) :
      ∃ r ∈ uIcc 0 s, ‖F r‖ = H+1 :=
    intermediate_value_uIcc (hCont.mono (uIcc_subset_uIcc_left hs))
      (mem_uIcc_of_le (hInit.trans (le_add_of_nonneg_right zero_le_one)) hOut)
  have hStay : ∀ s ∈ I, ‖F s‖ < H+1 := by
    intro s hs
    by_contra! hOut
    let A := I ∩ (fun r => ‖F r‖) ⁻¹' {H+1}
    have hClosed : IsClosed A :=
      hCont.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_singleton
    have hCompact : IsCompact A := isCompact_uIcc.of_isClosed_subset hClosed inter_subset_left
    obtain ⟨r₀, hr₀, hLevel₀⟩ := hCross hs hOut
    have hNonempty : A.Nonempty := ⟨r₀, uIcc_subset_uIcc_left hs hr₀, hLevel₀⟩
    obtain ⟨r, hr, hMin⟩ := hCompact.exists_isMinOn hNonempty continuous_abs.continuousOn
    have hrI : r ∈ I := hr.1
    have hLevel : ‖F r‖ = H+1 := hr.2
    have hBand (y : ℝ) (hy : y ∈ uIcc 0 r) : ‖F y‖ ≤ H+1 := by
      by_contra! hyOut
      have hyI : y ∈ I := uIcc_subset_uIcc_left hrI hy
      obtain ⟨z, hz, hLevelZ⟩ := hCross hyI hyOut.le
      have hne : z ≠ y := by
        rintro rfl
        exact (ne_of_gt hyOut) hLevelZ
      have hAbsY : |y| ≤ |r| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hy
      have hzA : z ∈ A := ⟨uIcc_subset_uIcc_left hyI hz, hLevelZ⟩
      exact (not_lt_of_ge (hMin hzA)) ((abs_lt_of_mem_signed_segment hz hne).trans_le hAbsY)
    have hDist := hMean hrI hBand
    have hTriangle := norm_add_le (F r - F 0) (F 0)
    rw [sub_add_cancel] at hTriangle
    linarith only [hLevel, hTriangle, hDist, hInit, hGainLt]
  intro s hs
  have hDist := hMean hs (fun r hr => (hStay r (uIcc_subset_uIcc_left hs hr)).le)
  refine ⟨(hNorm s).symm.trans_le (hStay s hs).le, ?_⟩
  simpa only [F, ← ampLp_sub (hc.regular s) (hc.regular 0),
    ampLp_norm (amplitude_sub (hc.regular s) (hc.regular 0))] using hDist

end QG.Scalar.Dynamics.Radiation
