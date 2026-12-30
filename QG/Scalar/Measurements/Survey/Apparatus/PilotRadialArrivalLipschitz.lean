import QG.Scalar.Measurements.Survey.Apparatus.PilotRadialArrivalBarrier

/-! Uniform bounds for radial secants on any compact part of the regular slab. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Laboratory.NativePilotAdmission

/-- C¹ signed-axis coefficients have a common Lipschitz constant on each
compact radial interval, uniformly throughout the closed date strip. -/
theorem pilotRadialArrival_radialLipschitz {F : ℝ × ℝ → ℝ} {J : Set ℝ}
    (hJ : IsOpen J) {a b M : ℝ} (hI : Icc a b ⊆ J)
    (hF : ContDiffOn ℝ 1 F (J ×ˢ (univ : Set ℝ))) :
    ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ r ∈ Icc 0 M, ∀ s ∈ Icc 0 M,
      |F (t,r) - F (t,s)| ≤ L * |r-s| := by
  let K := Icc a b ×ˢ Icc 0 M
  let U := J ×ˢ (univ : Set ℝ)
  have hU : IsOpen U := hJ.prod isOpen_univ
  have hKU : K ⊆ U := fun _ h => ⟨hI h.1,mem_univ _⟩
  have hDC : ContinuousOn (fderiv ℝ F) U := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨L₀,hL₀⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).bddAbove_image
    (hDC.norm.mono hKU)
  let L := max 0 L₀
  refine ⟨L,le_max_left _ _,fun t ht r hr s hs => ?_⟩
  have hD (q : ℝ) (hq : q ∈ Icc 0 M) :
      HasDerivAt (fun v => F (t,v)) (fderiv ℝ F (t,q) (0,1)) q := by
    have hf := (hF.contDiffAt (hU.mem_nhds (hKU (show (t,q) ∈ K from ⟨ht,hq⟩)))).differentiableAt one_ne_zero
    exact hf.hasFDerivAt.comp_hasDerivAt q
      ((hasDerivAt_const q t).prodMk (hasDerivAt_id q))
  have hBound (q : ℝ) (hq : q ∈ Icc 0 M) : ‖deriv (fun v => F (t,v)) q‖ ≤ L := by
    rw [(hD q hq).deriv]
    calc
      _ ≤ ‖fderiv ℝ F (t,q)‖ * ‖((0,1) : ℝ × ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ F (t,q)‖ := by simp [Prod.norm_def]
      _ ≤ L := (hL₀ ⟨(t,q),⟨ht,hq⟩,rfl⟩).trans (le_max_right _ _)
  have h := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_deriv_le
    (fun q hq => (hD q hq).differentiableAt) hBound hs hr
  simpa only [Real.norm_eq_abs] using h

end QG.Scalar.Laboratory.NativePilotAdmission
