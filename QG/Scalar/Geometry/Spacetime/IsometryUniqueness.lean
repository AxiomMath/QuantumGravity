import QG.Scalar.Geometry.Spacetime.ExponentialChart
import QG.Scalar.Geometry.Spacetime.IsometryGeodesic

/-! Local isometry uniqueness from the value and differential. -/

noncomputable section
open Filter Matrix Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields

private def tangentLift {A B : Wait} (F : OpenComparison A B) (z : Four × Four) : Four × Four :=
  (F.toFun z.1, fderiv ℝ F.toFun z.1 z.2)

private theorem tangentLift_continuousAt {A B : Wait} (F : OpenComparison A B)
    {p : Four} (hp : p ∈ F.source) : ContinuousAt (tangentLift F) (p,(0 : Four)) := by
  have hf := ((F.smooth 2).1 p hp).contDiffAt (F.source_open.mem_nhds hp)
  have hd : ContinuousAt (fderiv ℝ F.toFun) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuousAt
  exact (hf.continuousAt.comp continuous_fst.continuousAt).prodMk
    ((hd.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt)

/-- Open Lorentz isometries with the same value and differential at a point
agree near the point. The endpoint chart uses source geodesics, and ODE
uniqueness identifies their transported target geodesics. -/
theorem OpenComparison.eventuallyEq_of_jet {A B : Wait} (F G : OpenComparison A B)
    (hA : ∀ x ∈ F.source ∪ G.source, (A.metric x).det ≠ 0)
    (hAg : ∀ i j, ContDiffOn ℝ 2 (fun x => A.metric x i j) (F.source ∩ G.source))
    (hB : ∀ y ∈ F.target ∪ G.target, (B.metric y).det ≠ 0)
    (hBs : ∀ y ∈ F.target ∪ G.target, (B.metric y)ᵀ = B.metric y)
    (hBg : ∀ i j, ContDiffOn ℝ 2 (fun y => B.metric y i j) (F.target ∪ G.target))
    {p : Four} (hp : p ∈ F.source ∩ G.source)
    (he : F.toFun p = G.toFun p) (hD : fderiv ℝ F.toFun p = fderiv ℝ G.toFun p) :
    F.toFun =ᶠ[𝓝 p] G.toFun := by
  let q := F.toFun p
  have hq : q ∈ F.target ∪ G.target := Or.inl (F.maps hp.1)
  have hOpen := F.target_open.union G.target_open
  have hSmooth : ContDiffAt ℝ 1 (geodesicSpray B.metric) (q,(0 : Four)) :=
    (geodesicSpray_contDiffOn hOpen hBg hB _ ⟨hq, mem_univ _⟩).contDiffAt
      ((hOpen.prod isOpen_univ).mem_nhds ⟨hq, mem_univ _⟩)
  obtain ⟨K, S, hS, hLip⟩ := (hSmooth.hasStrictFDerivAt one_ne_zero).exists_lipschitzOnWith
  let U : Set (Four × Four) := tangentLift F ⁻¹' S ∩ tangentLift G ⁻¹' S
  have hF₀ : tangentLift F (p,0) = (q,0) := by simp [tangentLift, q]
  have hG₀ : tangentLift G (p,0) = (q,0) := by simp [tangentLift, q, he]
  have hU : U ∈ 𝓝 (p,0) := inter_mem
    ((tangentLift_continuousAt F hp.1) (hF₀.symm ▸ hS))
    ((tangentLift_continuousAt G hp.2) (hG₀.symm ▸ hS))
  obtain ⟨r, hr, τ, hτ, Z, hZ, hZ₀, hnear, hDeriv⟩ := exists_geodesic_endpoint_hasStrictFDerivAt
    (F.source_open.inter G.source_open) hp hAg (fun x hx => hA x (Or.inl hx.1))
  obtain ⟨d, hd, hnear'⟩ := hnear U hU
  let E : Four → Four := fun v => (Z v τ).1
  let L := (LinearEquiv.smulOfNeZero ℝ Four τ hτ.ne').toContinuousLinearEquiv
  have hL : (L : Four →L[ℝ] Four) = τ • ContinuousLinearMap.id ℝ Four := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hM : map E (𝓝 0) = 𝓝 p := by
    have hE : HasStrictFDerivAt E (L : Four →L[ℝ] Four) 0 := hL.symm ▸ hDeriv
    exact hE.map_nhds_eq_of_equiv.trans (congrArg 𝓝 hZ₀)
  rw [← hM, Filter.eventuallyEq_map]
  filter_upwards [closedBall_mem_nhds (0 : Four) hr, closedBall_mem_nhds (0 : Four) hd] with v hv hdv
  have hZ := hZ v hv
  have hGeo (J : OpenComparison A B) (hJS : J.source ⊆ F.source ∪ G.source)
      (hJT : J.target ⊆ F.target ∪ G.target)
      (hDom : F.source ∩ G.source ⊆ J.source) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      HasDerivAt (tangentLift J ∘ Z v) (geodesicSpray B.metric (tangentLift J (Z v t))) t :=
    OpenComparison.transport_geodesicSpray J
      (fun x hx => hA x (hJS hx)) (fun y hy => hB y (hJT hy)) (fun y hy => hBs y (hJT hy))
      (fun i j => ((hBg i j).of_le (by norm_num)).mono hJT)
      (hDom (hZ.2 t ht).1) (hZ.2 t ht).2
  have hD₁ := hGeo F subset_union_left subset_union_left inter_subset_left
  have hD₂ := hGeo G subset_union_right subset_union_right inter_subset_right
  have hstart : (tangentLift F ∘ Z v) 0 = (tangentLift G ∘ Z v) 0 := by
    simp only [Function.comp_apply, hZ.1, tangentLift, he, hD]
  have heq := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => geodesicSpray B.metric) (s := fun _ => S) (a := 0) (b := τ)
    (fun _ _ => hLip)
    (HasDerivAt.continuousOn hD₁)
    (fun t ht => (hD₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hnear' v hdv t (Ico_subset_Icc_self ht)).1)
    (HasDerivAt.continuousOn hD₂)
    (fun t ht => (hD₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hnear' v hdv t (Ico_subset_Icc_self ht)).2) hstart
  exact congrArg Prod.fst (heq ⟨hτ.le,le_rfl⟩)

end QG.Scalar.Geometry
