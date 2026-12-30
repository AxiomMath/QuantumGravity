import QG.Scalar.Geometry.MassVariation.MassRayTimeDifference
import QG.Scalar.Geometry.MassVariation.MassRayValueSobolev
import QG.Scalar.Geometry.MassVariation.MassRayMixed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Pointwise bounds from the finite first and second time differences. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option maxHeartbeats 1200000

private theorem norm_le_of_near_witness {I : Set ℝ} {t R : ℝ} {f : ℝ → ℝ}
    (hI : IsOpen I) (ht : t ∈ I) (hf : ContinuousAt f t)
    (hnear : ∀ h > 0, Icc t (t + 2*h) ⊆ I → ∃ c ∈ Icc t (t + 2*h), ‖f c‖ ≤ R) :
    ‖f t‖ ≤ R := by
  by_contra! hR
  have hev : ∀ᶠ s in 𝓝 t, R < ‖f s‖ :=
    hf.norm.eventually (lt_mem_nhds hR)
  have heI : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds ht
  have hmem : {s | s ∈ I ∧ R < ‖f s‖} ∈ 𝓝 t := heI.and hev
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp hmem
  have hsub : Icc t (t + 2*(r/3)) ⊆ ball t r := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  obtain ⟨c, hc, hnorm⟩ := hnear (r/3) (by positivity) (fun _ hs => (hh (hsub hs)).1)
  exact (not_lt_of_ge hnorm) ((hh (hsub hc)).2)

private theorem timeQuotient_exists_sample {F D : ℝ → Space3 → ℝ}
    {I : Set ℝ} {t h : ℝ} {x : Space3} (hh : 0 < h) (ht : Icc t (t+h) ⊆ I)
    (hd : ∀ τ ∈ I, HasDerivAt (F · x) (D τ x) τ) :
    ∃ c ∈ Ioo t (t+h), D c x = timeQuotient F h t x := by
  have hder (s : ℝ) (hs : s ∈ Icc t (t+h)) := hd s (ht hs)
  have hc : ContinuousOn (F · x) (Icc t (t+h)) := fun s hs => (hder s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (F · x) (Ioo t (t+h)) :=
    fun s hs => (hder s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (F · x) (lt_add_of_pos_right t hh) hc hdiff
  refine ⟨c, hc, ?_⟩
  rw [(hder c (Ioo_subset_Icc_self hc)).deriv] at he
  simpa only [timeQuotient, add_sub_cancel_left] using he

/-- Uniform bounds for the first and second normalized time differences
give pointwise bounds for the first and second time derivatives. -/
theorem norm_value_timeJets_le_of_timeQuotient
    {F D E : ℝ → Space3 → ℝ} {I : Set ℝ} {R t : ℝ} {x : Space3}
    (hI : IsOpen I) (ht : t ∈ I)
    (hD : ∀ τ ∈ I, HasDerivAt (F · x) (D τ x) τ)
    (hE : ∀ τ ∈ I, HasDerivAt (D · x) (E τ x) τ)
    (hc : ContinuousAt (E · x) t)
    (hb₁ : ∀ h > 0, Icc t (t+h) ⊆ I → ‖timeQuotient F h t x‖ ≤ R)
    (hb₂ : ∀ h > 0, Icc t (t+2*h) ⊆ I → ‖timeQuotient (timeQuotient F h) h t x‖ ≤ R) :
    ‖D t x‖ ≤ R ∧ ‖E t x‖ ≤ R := by
  constructor
  · apply norm_le_of_near_witness hI ht (hE t ht).continuousAt
    intro h hh hs
    have hsub : Icc t (t+h) ⊆ Icc t (t+2*h) := fun _ hp => ⟨hp.1, by linarith [hp.2]⟩
    obtain ⟨c, hc, he⟩ := timeQuotient_exists_sample hh (hsub.trans hs) hD
    exact ⟨c, hsub (Ioo_subset_Icc_self hc), he ▸ hb₁ h hh (hsub.trans hs)⟩
  · apply norm_le_of_near_witness hI ht hc
    intro h hh hs
    have hs₀ : Icc t (t+h) ⊆ Icc t (t+2*h) := fun _ hp => ⟨hp.1, by linarith [hp.2]⟩
    have hs₁ (τ : ℝ) (hτ : τ ∈ Icc t (t+h)) : Icc τ (τ+h) ⊆ Icc t (t+2*h) :=
      fun _ hp => ⟨hτ.1.trans hp.1, by linarith [hτ.2, hp.2]⟩
    have hq (τ : ℝ) (hτ : τ ∈ Icc t (t+h)) :
        HasDerivAt (timeQuotient F h · x) (timeQuotient D h τ x) τ :=
      timeQuotient_hasDerivAt (hD τ (hs (hs₀ hτ)))
        (hD (τ+h) (hs (hs₁ τ hτ (right_mem_Icc.mpr (by linarith)))))
    obtain ⟨c, hc₀, he₀⟩ := timeQuotient_exists_sample (I := Icc t (t+h)) hh Subset.rfl hq
    obtain ⟨u, hu, he₁⟩ := timeQuotient_exists_sample hh
      ((hs₁ c (Ioo_subset_Icc_self hc₀)).trans hs) hE
    exact ⟨u, hs₁ c (Ioo_subset_Icc_self hc₀) (Ioo_subset_Icc_self hu), (he₁.trans he₀) ▸ hb₂ h hh hs⟩


/-- Jointly C² spatial fields whose first two time derivatives have
uniform spatial Lebesgue L² norms on the specified time set. -/
structure TimeL2JetsOn (I : Set ℝ) (C : ℝ) (F : ℝ → Space3 → ℝ) : Prop where
  joint : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ (univ : Set Space3))
  bound (k : ℕ) (hk₀ : 1 ≤ k) (hk₂ : k ≤ 2) (t : ℝ) (ht : t ∈ I) :
    MemLp (fun x => iteratedDeriv k (F · x) t) 2 volume ∧
      lpNorm (fun x => iteratedDeriv k (F · x) t) 2 volume ≤ C

private theorem joint_timeSlice_contDiffAt {I : Set ℝ} (hI : IsOpen I)
    {F : ℝ → Space3 → ℝ}
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ (univ : Set Space3)))
    {t : ℝ} (ht : t ∈ I) (x : Space3) : ContDiffAt ℝ 2 (F · x) t := by
  let E (s : ℝ) : ℝ × Space3 := (s,x)
  have hE : ContDiffAt ℝ 2 E t := (contDiff_id.prodMk contDiff_const).contDiffAt
  have hf' := hf.contDiffAt ((hI.prod isOpen_univ).mem_nhds (x := (t,x)) ⟨ht, mem_univ x⟩)
  have hc := hf'.comp t hE
  simpa only [Function.comp_def, E] using hc

private theorem continuousOn_timeJets {I : Set ℝ} (hI : IsOpen I) {F : ℝ → Space3 → ℝ}
    (hf : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ (univ : Set Space3)))
    (k : ℕ) (hk : k ≤ 2) :
    ContinuousOn (fun p : ℝ × Space3 => iteratedDeriv k (F · p.2) p.1) (I ×ˢ (univ : Set Space3)) := by
  have hle : ((0 + k : ℕ) : WithTop ℕ∞) ≤ 2 := by
    rw [Nat.zero_add]
    exact_mod_cast hk
  exact (contDiffOn_iterated_timeDeriv_of_joint hI (n := 0) (k := k) (hf.of_le hle)).continuousOn

private theorem TimeL2JetsOn.quot1 {I : Set ℝ} {C : ℝ} {F : ℝ → Space3 → ℝ}
    (hF : TimeL2JetsOn I C F) (hI : IsOpen I) (hC : 0 ≤ C)
    {t h : ℝ} (hh : 0 < h) (ht : Icc t (t+h) ⊆ I) :
    MemLp (timeQuotient F h t) 2 volume ∧ lpNorm (timeQuotient F h t) 2 volume ≤ C := by
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : t + h*s ∈ I :=
    ht ⟨by nlinarith [mul_nonneg hh.le hs.1], by nlinarith [mul_le_mul_of_nonneg_left hs.2 hh.le]⟩
  have hj (τ : ℝ) (hτ : τ ∈ I) (x : Space3) :=
    ((joint_timeSlice_contDiffAt hI hF.joint hτ x).differentiableAt (by norm_num)).hasDerivAt
  exact timeQuotient_memLp_bound hC hh.ne' hseg hj
    (by simpa only [iteratedDeriv_one] using continuousOn_timeJets hI hF.joint 1 (by decide))
    (fun τ hτ => by simpa only [iteratedDeriv_one] using hF.bound 1 (by decide) (by decide) τ hτ)

private theorem TimeL2JetsOn.quot2 {I : Set ℝ} {C : ℝ} {F : ℝ → Space3 → ℝ}
    (hF : TimeL2JetsOn I C F) (hI : IsOpen I) (hC : 0 ≤ C)
    {t h : ℝ} (hh : 0 < h) (ht : Icc t (t+2*h) ⊆ I) :
    MemLp (timeQuotient (timeQuotient F h) h t) 2 volume ∧
      lpNorm (timeQuotient (timeQuotient F h) h t) 2 volume ≤ C := by
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      t + h*s + h*u ∈ I :=
    ht ⟨by nlinarith [mul_nonneg hh.le hs.1, mul_nonneg hh.le hu.1],
      by nlinarith [mul_le_mul_of_nonneg_left hs.2 hh.le, mul_le_mul_of_nonneg_left hu.2 hh.le]⟩
  have hj (τ : ℝ) (hτ : τ ∈ I) (x : Space3) :=
    joint_timeSlice_contDiffAt hI hF.joint hτ x
  have hD (τ : ℝ) (hτ : τ ∈ I) (x : Space3) := ((hj τ hτ x).differentiableAt (by norm_num)).hasDerivAt
  have hE (τ : ℝ) (hτ : τ ∈ I) (x : Space3) :=
    ((hj τ hτ x).derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hiter : ∀ x τ, iteratedDeriv 2 (F · x) τ = deriv (deriv (F · x)) τ := by
    intro x τ
    rw [show (2 : ℕ) = 1+1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact timeQuotient_two_memLp_bound hC hh.ne' hseg hD hE
    (by simpa only [iteratedDeriv_one] using continuousOn_timeJets hI hF.joint 1 (by decide))
    (by simpa only [hiter] using continuousOn_timeJets hI hF.joint 2 (by decide))
    (fun τ hτ => by simpa only [hiter] using hF.bound 2 (by decide) (by decide) τ hτ)

private def RegularSpatialSlice (f : Space3 → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ MemLp f 6 volume

private theorem timeQuotient_regularSpatialSlice {F : ℝ → Space3 → ℝ} {t h : ℝ}
    (h₀ : RegularSpatialSlice (F t)) (h₁ : RegularSpatialSlice (F (t+h))) :
    RegularSpatialSlice (timeQuotient F h t) := by
  refine ⟨?_, ?_⟩
  · exact (h₁.1.sub h₀.1).div_const h
  · change MemLp (fun x => (F (t+h) x - F t x) / h) 6 volume
    simpa only [Pi.sub_apply, div_eq_mul_inv] using (h₁.2.sub h₀.2).mul_const h⁻¹

private theorem timeQuotient_partialD {F : ℝ → Space3 → ℝ} {t h : ℝ}
    (h₀ : Differentiable ℝ (F t)) (h₁ : Differentiable ℝ (F (t+h))) (i : Axis) :
    partialD (timeQuotient F h t) i = timeQuotient (fun s => partialD (F s) i) h t := by
  funext x
  let W := F (t+h) - F t
  have hW : DifferentiableAt ℝ W x := (h₁ x).sub (h₀ x)
  have he : timeQuotient F h t = fun z => W z * h⁻¹ := by
    funext z
    simp only [timeQuotient, W, Pi.sub_apply, div_eq_mul_inv]
  rw [he, partialD, fderiv_mul_const hW]
  dsimp only [W]
  rw [fderiv_sub (h₁ x) (h₀ x)]
  simp only [timeQuotient, partialD, div_eq_mul_inv, smul_apply, sub_apply, smul_eq_mul]
  ring

private theorem timeQuotient_partialD_two {F : ℝ → Space3 → ℝ} {t h : ℝ}
    (h₀ : ContDiff ℝ 2 (F t)) (h₁ : ContDiff ℝ 2 (F (t+h))) (i j : Axis) :
    partialD (partialD (timeQuotient F h t) i) j =
      timeQuotient (fun s => partialD (partialD (F s) i) j) h t := by
  rw [timeQuotient_partialD (h₀.differentiable (by norm_num)) (h₁.differentiable (by norm_num))]
  exact timeQuotient_partialD ((partialD_smooth (m := 1) h₀ i).differentiable (by norm_num))
    ((partialD_smooth (m := 1) h₁ i).differentiable (by norm_num)) j

private theorem timeQuotient_congr {F G : ℝ → Space3 → ℝ} {t h : ℝ}
    (h₀ : F t = G t) (h₁ : F (t+h) = G (t+h)) :
    timeQuotient F h t = timeQuotient G h t := by
  funext x
  rw [timeQuotient, timeQuotient, h₀, h₁]

private theorem norm_le_of_gradHessian_l2 {K C : ℝ}
    (hK : 0 ≤ K)
    (hSob : ∀ (f : Function3),
      ContDiff ℝ 2 f → MemLp f 6 volume →
      (∀ i, MemLp (partialD f i) 2 volume) →
      (∀ i j, MemLp (partialD (partialD f i) j) 2 volume) →
      ∀ x, ‖f x‖ ≤ K * ((∑ i, lpNorm (partialD f i) 2 volume) +
        ∑ i, ∑ j, lpNorm (partialD (partialD f i) j) 2 volume))
    {f : Space3 → ℝ} (hf : RegularSpatialSlice f)
    (hg : ∀ i, MemLp (partialD f i) 2 volume ∧ lpNorm (partialD f i) 2 volume ≤ C)
    (hh : ∀ i j, MemLp (partialD (partialD f i) j) 2 volume ∧
      lpNorm (partialD (partialD f i) j) 2 volume ≤ C) (x : Space3) :
    ‖f x‖ ≤ K * (12 * C) := by
  apply (hSob f hf.1 hf.2 (fun i => (hg i).1) (fun i j => (hh i j).1) x).trans
  apply mul_le_mul_of_nonneg_left _ hK
  calc
    _ ≤ (∑ _ : Axis, C) + ∑ _ : Axis, ∑ _ : Axis, C :=
      add_le_add (Finset.sum_le_sum fun i _ => (hg i).2)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hh i j).2)
    _ = _ := by simp [Fintype.card_fin, nsmul_eq_mul]; ring

/-- Uniform spatial L² bounds for the mixed time jets of the physical
gradient and Hessian give uniform pointwise first and second time-jet
bounds. Only the undifferentiated spatial slices need L⁶ membership. -/
theorem norm_value_timeJets_of_spatial_jets {I : Set ℝ} {C : ℝ} {F : ℝ → Space3 → ℝ}
    (hI : IsOpen I) (hC : 0 ≤ C)
    (hF : ContDiffOn ℝ 2 (fun p : ℝ × Space3 => F p.1 p.2) (I ×ˢ (univ : Set Space3)))
    (hslice : ∀ t ∈ I, ContDiff ℝ 2 (F t) ∧ MemLp (F t) 6 volume)
    (hg : ∀ i : Axis, TimeL2JetsOn I C (fun t => partialD (F t) i))
    (hh : ∀ i j : Axis, TimeL2JetsOn I C (fun t => partialD (partialD (F t) i) j)) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ I, ∀ x,
      ‖deriv (F · x) t‖ ≤ L ∧ ‖deriv (deriv (F · x)) t‖ ≤ L := by
  obtain ⟨K, hK, hSob⟩ := norm_le_homogeneous_spatial_jets
  let L := K * (12*C)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨L, hL, fun t ht x => ?_⟩
  have hD (τ : ℝ) (hτ : τ ∈ I) :=
    ((joint_timeSlice_contDiffAt hI hF hτ x).differentiableAt (by norm_num)).hasDerivAt
  have hE (τ : ℝ) (hτ : τ ∈ I) :=
    ((joint_timeSlice_contDiffAt hI hF hτ x).derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hc : ContinuousAt (fun τ => deriv (deriv (F · x)) τ) t := by
    have hf := (joint_timeSlice_contDiffAt hI hF ht x).derivWithin (m := 1) (by norm_num)
    exact (hf.derivWithin (m := 0) (by norm_num)).continuousAt
  refine norm_value_timeJets_le_of_timeQuotient (F := F) (x := x)
    (D := fun s z => deriv (F · z) s) (E := fun s z => deriv (deriv (F · z)) s)
    hI ht hD hE hc ?_ ?_
  · intro h hp hseg
    have h₀ := hslice t ht
    have h₁ := hslice (t+h) (hseg (right_mem_Icc.mpr (by linarith)))
    have hq := timeQuotient_regularSpatialSlice h₀ h₁
    apply norm_le_of_gradHessian_l2 hK.le hSob hq _ _ x
    · intro i
      rw [timeQuotient_partialD (h₀.1.differentiable (by norm_num)) (h₁.1.differentiable (by norm_num))]
      exact (hg i).quot1 hI hC hp hseg
    · intro i j
      rw [timeQuotient_partialD_two h₀.1 h₁.1]
      exact (hh i j).quot1 hI hC hp hseg
  · intro h hp hseg
    have h₀ := hslice t ht
    have h₁ := hslice (t+h) (hseg ⟨by linarith, by linarith⟩)
    have h₂ := hslice (t+h+h) (hseg ⟨by linarith, by linarith⟩)
    have hq₀ := timeQuotient_regularSpatialSlice h₀ h₁
    have hq₁ := timeQuotient_regularSpatialSlice h₁ h₂
    have hqq := timeQuotient_regularSpatialSlice hq₀ hq₁
    apply norm_le_of_gradHessian_l2 hK.le hSob hqq _ _ x
    · intro i
      rw [timeQuotient_partialD (hq₀.1.differentiable (by norm_num)) (hq₁.1.differentiable (by norm_num)),
        timeQuotient_congr
          (timeQuotient_partialD (h₀.1.differentiable (by norm_num)) (h₁.1.differentiable (by norm_num)) i)
          (timeQuotient_partialD (h₁.1.differentiable (by norm_num)) (h₂.1.differentiable (by norm_num)) i)]
      exact (hg i).quot2 hI hC hp hseg
    · intro i j
      rw [timeQuotient_partialD_two hq₀.1 hq₁.1,
        timeQuotient_congr (timeQuotient_partialD_two h₀.1 h₁.1 i j)
          (timeQuotient_partialD_two h₁.1 h₂.1 i j)]
      exact (hh i j).quot2 hI hC hp hseg


end QG.Scalar.Geometry.Dirichlet
