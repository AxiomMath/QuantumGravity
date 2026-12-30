import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth dependence of a signed compact-time integral on a real parameter. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff Interval ENNReal

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem waitIntegral_derivative {f : ℝ × ℝ → E} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ V)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) {p : ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x => ∫ t in a..b, f (x, t))
      (∫ t in a..b, fderiv ℝ f (p, t) (1, 0)) p := by
  let D (q : ℝ × ℝ) := fderiv ℝ f q (1, 0)
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ V) :=
    (hf.fderiv_of_isOpen hUV (by simp)).clm_apply contDiffOn_const
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let K := closedBall p (r / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hK : K ∈ 𝓝 p := closedBall_mem_nhds p (half_pos hr)
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hcompact : IsCompact (K ×ˢ Icc a b) := (isCompact_closedBall _ _).prod isCompact_Icc
  have hDc : ContinuousOn (fun q => ‖D q‖) (K ×ˢ Icc a b) :=
    hD.continuousOn.norm.mono (prod_mono hKU hI)
  obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn hDc).bddAbove
  have hbound (x : ℝ) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Ioc a b) : ‖D (x, t)‖ ≤ B :=
    hB ⟨(x,t), ⟨hx, Ioc_subset_Icc_self ht⟩, rfl⟩
  have hsection {g : ℝ × ℝ → E} (hg : ContinuousOn g (U ×ˢ V)) {x : ℝ} (hx : x ∈ U) :
      ContinuousOn (fun t => g (x, t)) (Ioc a b) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hx, hI (Ioc_subset_Icc_self ht)⟩)
  have hint : Integrable (fun t => f (p, t)) μ := by
    have hcont : ContinuousOn (fun t => f (p, t)) (Icc a b) :=
      hf.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hp, hI ht⟩)
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hdiff (x : ℝ) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Ioc a b) :
      HasDerivAt (fun x => f (x, t)) (D (x, t)) x := by
    have hpair := (hasDerivAt_id' x).prodMk (hasDerivAt_const x t)
    have hft := (hf (x,t) ⟨hKU hx, hI (Ioc_subset_Icc_self ht)⟩).contDiffAt
      (hUV.mem_nhds ⟨hKU hx, hI (Ioc_subset_Icc_self ht)⟩)
    exact (hft.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hpair
  have hat := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun x t => f (x,t)) (F' := fun x t => D (x,t)) (bound := fun _ => B)
    hK ((eventually_mem_set.mpr (hU.mem_nhds hp)).mono
      (fun _ hx => (hsection hf.continuousOn hx).aestronglyMeasurable measurableSet_Ioc))
    hint ((hsection hD.continuousOn hp).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx => hbound x hx t ht)
    (integrable_const B)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx => hdiff x hx t ht)).2
  simpa only [intervalIntegral.integral_of_le hab, μ, D] using hat

/-- A jointly smooth integrand on a neighbourhood of the full signed
integration segment has a smooth parameter integral. -/
theorem smooth_wait_integral {f : ℝ × ℝ → E} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) {a b : ℝ} (hI : [[a,b]] ⊆ V)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun x => ∫ t in a..b, f (x,t)) U := by
  have hmain (a b : ℝ) (hab : a ≤ b) (hI : Icc a b ⊆ V)
      {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f (U ×ˢ V)) (n : ℕ) :
      ContDiffOn ℝ n (fun x => ∫ t in a..b, f (x,t)) U := by
    induction n generalizing f with
    | zero =>
      exact contDiffOn_zero.mpr fun p hp =>
        (waitIntegral_derivative hU hV hab hI hf hp).continuousAt.continuousWithinAt
    | succ n ih =>
      have hUV : IsOpen (U ×ˢ V) := hU.prod hV
      have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ f q (1, 0)) (U ×ˢ V) :=
        (hf.fderiv_of_isOpen hUV (by simp)).clm_apply contDiffOn_const
      have hd (p : ℝ) (hp : p ∈ U) := waitIntegral_derivative hU hV hab hI hf hp
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
      exact ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp,
        (ih hD).congr fun p hp => (hd p hp).deriv⟩
  rw [contDiffOn_infty]
  intro n
  rcases le_total a b with hab | hba
  · exact hmain a b hab (by simpa only [uIcc_of_le hab] using hI) hf n
  · have hs := (hmain b a hba (by simpa only [uIcc_comm a b, uIcc_of_le hba] using hI) hf n).neg
    exact hs.congr fun x _ => intervalIntegral.integral_symm (f := fun t => f (x,t)) b a

end QG.Scalar.Fields
