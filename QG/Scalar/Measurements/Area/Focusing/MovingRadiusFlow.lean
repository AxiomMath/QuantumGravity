import QG.ScalarModel.FaceInverse
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Scalar radial transport with the signed coordinate speed of the actual metric. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

/-- The actual ODE keeps the sign of the requested terminal mark fixed. -/
def movingRadiusSpeed (g : Metric4) (t : ℝ) (q : ℝ × ℝ) : ℝ :=
  let h := g (q.1,q.2 • axis 2)
  let v := lapseOf h / Real.sqrt (spatialBlock h 2 2)
  (if t < 0 then -v else v) - shiftOf h 2

private theorem signedSpeed_extension {f : ℝ × ℝ → ℝ} {J S : Set ℝ}
    (hJ : IsOpen J) (hS : IsCompact S) (hSJ : S ⊆ J)
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ (univ : Set ℝ))) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ s ∈ J, ∀ r, |f (s,r)| ≤ C) :
    ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ q, |F q| ≤ C) ∧
      EqOn F f (S ×ˢ (univ : Set ℝ)) := by
  obtain ⟨L,hL,hSL,hLJ⟩ := exists_compact_between hS hJ hSJ
  obtain ⟨χ,hχ,hχunit,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hS.isClosed hSL
  have hSupp : tsupport χ ⊆ J := by
    apply Set.Subset.trans _ hLJ
    rw [tsupport, hχsupp]
    exact closure_minimal interior_subset hL.isClosed
  let F (q : ℝ × ℝ) := χ q.1 * f q
  refine ⟨F, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q.1 ∈ J
    · exact (hχ.comp contDiff_fst).contDiffAt.mul
        (hf.contDiffAt ((hJ.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩))
    · have hs : q.1 ∉ tsupport χ := fun h => hq (hSupp h)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have he : (χ ∘ Prod.fst) =ᶠ[𝓝 q] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hs).comp_tendsto continuous_fst.continuousAt.tendsto
      filter_upwards [he] with z hz
      change χ z.1 * f z = 0
      change χ z.1 = 0 at hz
      rw [hz, zero_mul]
  · intro q
    by_cases hq : q.1 ∈ J
    · rw [show F q = χ q.1 * f q from rfl, abs_mul, abs_of_nonneg (hχunit (mem_range_self q.1)).1]
      exact (mul_le_mul_of_nonneg_right (hχunit (mem_range_self q.1)).2 (abs_nonneg _)).trans
        (by simpa using hbound q.1 hq q.2)
    · have hz : χ q.1 = 0 := Function.notMem_support.mp (fun h => hq (hSupp (subset_tsupport _ h)))
      simp [F, hz, hC]
  · intro q hq
    change χ q.1 * f q = f q
    rw [(hχone _).mp hq.1, one_mul]


/-- On the actual signed segment, smoothness and a spatially uniform speed
bound suffice for continuation and the exponential radial first variation. -/
theorem movingRadius_of_smooth_speed_bound (g : Metric4) (t a b : ℝ)
    {J : Set ℝ} (hJ : IsOpen J) (htJ : uIcc 0 t ⊆ J)
    (hsmooth : ContDiffOn ℝ ∞ (movingRadiusSpeed g t) (J ×ˢ (univ : Set ℝ)))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ s ∈ J, ∀ r, |movingRadiusSpeed g t (s,r)| ≤ C) :
    ∃ (R p : ℝ → ℝ → ℝ) (A : ℝ), 0 ≤ A ∧
      ContDiff ℝ ∞ (Function.uncurry R) ∧
      (∀ r ∈ Icc a b, p 0 r = 1 ∧ movingRadius g R p t r) ∧
      ∀ r ∈ Icc a b, ∀ s ∈ uIcc 0 t,
        |R s r - r| ≤ C * |s| ∧
        Real.exp (-A * |s|) ≤ deriv (R s) r ∧ deriv (R s) r ≤ Real.exp (A * |s|) ∧
        Real.exp (-A * |s|) ≤ p s r ∧ p s r ≤ Real.exp (A * |s|) := by
  obtain ⟨F,hF,hFbound,hFeq⟩ := signedSpeed_extension hJ isCompact_uIcc htJ hsmooth C hC hbound
  obtain ⟨u,hu,huinit,huode,hud⟩ := completeScalarFlow hF 0 (fun T _ =>
    ⟨C, fun s _ r => hFbound (s,r)⟩)
  let R (s r : ℝ) := u (r,s)
  let coeff (q : ℝ × ℝ) := fderiv ℝ F (q.2,u q) (0,1)
  let L (s r : ℝ) := ∫ v in 0..s, coeff (r,v)
  let p (s r : ℝ) := Real.exp (-(L s r))
  have hc : Continuous coeff :=
    ((hF.continuous_fderiv (by simp)).comp (continuous_snd.prodMk hu.continuous)).clm_apply
      continuous_const
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_uIcc :
      IsCompact (Icc a b ×ˢ uIcc 0 t)).bddAbove_image hc.norm.continuousOn
  let A := max B 0
  have hA : 0 ≤ A := le_max_right _ _
  have hL (r : ℝ) (hr : r ∈ Icc a b) (s : ℝ) (hs : s ∈ uIcc 0 t) : |L s r| ≤ A * |s| := by
    rw [← Real.norm_eq_abs]
    have hb (v : ℝ) (hv : v ∈ uIoc 0 s) : ‖coeff (r,v)‖ ≤ A :=
      (hB (mem_image_of_mem (fun q => ‖coeff q‖)
        (show (r,v) ∈ Icc a b ×ˢ uIcc 0 t from
          ⟨hr, uIcc_subset_uIcc (left_mem_uIcc) hs (uIoc_subset_uIcc hv)⟩))).trans (le_max_left _ _)
    simpa only [L, sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hder (s r : ℝ) : deriv (R s) r = Real.exp (L s r) := (hud r s).deriv
  have hp₀ (r : ℝ) : p 0 r = 1 := by simp [p,L]
  have hmov (r : ℝ) : p 0 r = 1 ∧ movingRadius g R p t r := by
    refine ⟨hp₀ r, huinit r, fun s hs => ⟨?_, ?_⟩⟩
    · have hd := (huode r s).hasDerivWithinAt (s := uIcc 0 t)
      have he := hFeq (show (s,R s r) ∈ uIcc 0 t ×ˢ univ from ⟨hs,mem_univ _⟩)
      rwa [he] at hd
    · rw [hder, hp₀]
      change Real.exp (-(L s r)) * Real.exp (L s r) = 1
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨R,p,A,hA,hu.comp (contDiff_snd.prodMk contDiff_fst),
    fun r _ => hmov r, fun r hr s hs => ?_⟩
  have hInt : IntervalIntegrable (fun v => F (v,u (r,v))) volume 0 s :=
    (hF.continuous.comp (continuous_id.prodMk
      (hu.continuous.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable 0 s
  have hdisp : |R s r - r| ≤ C * |s| := by
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => huode r v) hInt
    rw [huinit r] at hI
    change |u (r,s) - r| ≤ _
    rw [← hI, ← Real.norm_eq_abs]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (fun v (_ : v ∈ uIoc 0 s) => by simpa only [Real.norm_eq_abs] using hFbound (v,u (r,v)))
  obtain ⟨hlo,hhi⟩ := abs_le.mp (hL r hr s hs)
  rw [hder]
  refine ⟨hdisp, Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr hhi,
    Real.exp_le_exp.mpr ?_, Real.exp_le_exp.mpr ?_⟩
  · simpa only [neg_mul] using hlo
  · linarith
  · linarith

end QG.Scalar.Laboratory
