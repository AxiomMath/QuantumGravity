import QG.Scalar.Fields.Reconstruction.WavePointwiseSolve

/-! The time derivatives of all spatial jets have continuous
representatives up to the endpoint of a smooth coefficient slab. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Geometry
open ScalarModel Fields

private def sliceD (j : Axis) (f : Four → ℂ) (p : Four) : ℂ :=
  fderiv ℝ (fun x => f (p.1,x)) p.2 (axis j)

private theorem sliceD_smooth {f : Four → ℂ} (h : ContDiff ℝ ∞ f) (j : Axis) :
    ContDiff ℝ ∞ (sliceD j f) := by
  have he : sliceD j f = fun p => fderiv ℝ f p (0,axis j) := by
    funext p
    let I : Space3 →L[ℝ] Four := (0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)
    have hI : HasFDerivAt (fun x : Space3 => (p.1,x)) I p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    exact DFunLike.congr_fun
      ((h.differentiable (by simp) p).hasFDerivAt.comp p.2 hI).fderiv (axis j)
  rw [he]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

private inductive JetExpression {ι : Type*} (v : List Axis → ι → Four → ℂ) :
    (Four → ℂ) → Prop
  | smooth (f) : ContDiff ℝ ∞ f → JetExpression v f
  | jet (w i) : JetExpression v (v w i)
  | add {f g} : JetExpression v f → JetExpression v g → JetExpression v (f + g)
  | mul {f g} : JetExpression v f → JetExpression v g → JetExpression v (f * g)

private theorem JetExpression.sum {ι σ : Type*} {v : List Axis → ι → Four → ℂ}
    (I : Finset σ) {f : σ → Four → ℂ} (h : ∀ i ∈ I, JetExpression v (f i)) :
    JetExpression v (fun p => ∑ i ∈ I, f i p) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using JetExpression.smooth (v := v) (fun _ => 0) contDiff_const
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact JetExpression.add (h i (Finset.mem_insert_self i I))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem JetExpression.continuousOn {ι : Type*} {v : List Axis → ι → Four → ℂ}
    {S : Set Four} (hv : ∀ w i, ContinuousOn (v w i) S) {f : Four → ℂ} (hf : JetExpression v f) :
    ContinuousOn f S := by
  induction hf with
  | smooth _ h => exact h.continuous.continuousOn
  | jet w i => exact hv w i
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

private theorem JetExpression.sliceDiff {ι : Type*} {v : List Axis → ι → Four → ℂ}
    {J : Set ℝ} (hv : ∀ t ∈ J, ∀ w i, Differentiable ℝ (fun x => v w i (t,x)))
    (hx : ∀ t ∈ J, ∀ w i j x, fderiv ℝ (fun y => v w i (t,y)) x (axis j) =
      v (w ++ [j]) i (t,x)) {f : Four → ℂ} (hf : JetExpression v f) (j : Axis) :
    (∀ t ∈ J, Differentiable ℝ (fun x => f (t,x))) ∧
      ∃ g, JetExpression v g ∧ EqOn (sliceD j f) g (J ×ˢ univ) := by
  induction hf with
  | smooth f h =>
    exact ⟨fun t _ => (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp),
      sliceD j f, .smooth _ (sliceD_smooth h j), fun _ _ => rfl⟩
  | jet w i =>
    exact ⟨fun t ht => hv t ht w i, v (w ++ [j]) i, .jet _ _, fun p hp => hx p.1 hp.1 w i j p.2⟩
  | @add f g _ _ hf hg =>
    obtain ⟨hfd,F,hF,heF⟩ := hf
    obtain ⟨hgd,G,hG,heG⟩ := hg
    refine ⟨fun t ht => (hfd t ht).add (hgd t ht), F+G, .add hF hG, fun p hp => ?_⟩
    have he := ((hfd p.1 hp.1 p.2).hasFDerivAt.add (hgd p.1 hp.1 p.2).hasFDerivAt).fderiv
    change fderiv ℝ ((fun x => f (p.1,x)) + (fun x => g (p.1,x))) p.2 (axis j) = F p + G p
    rw [he, add_apply, ← heF hp, ← heG hp]
    rfl
  | @mul f g hf hg ihf ihg =>
    obtain ⟨hfd,F,hF,heF⟩ := ihf
    obtain ⟨hgd,G,hG,heG⟩ := ihg
    refine ⟨fun t ht => (hfd t ht).mul (hgd t ht), F*g+f*G,
      .add (.mul hF hg) (.mul hf hG), fun p hp => ?_⟩
    have he := ((hfd p.1 hp.1 p.2).hasFDerivAt.mul (hgd p.1 hp.1 p.2).hasFDerivAt).fderiv
    change fderiv ℝ ((fun x => f (p.1,x)) * (fun x => g (p.1,x))) p.2 (axis j) =
      F p * g p + f p * G p
    rw [he, ← heF hp, ← heG hp]
    simp only [add_apply, smul_apply, smul_eq_mul, sliceD]
    ring

theorem wave_timeJets_continuousOn {ι : Type*} [Fintype ι] {J : Set ℝ}
    (s : WaveSmoothSystem ι) (f : ι → Four → ℂ) (v r : List Axis → ι → Four → ℂ)
    (hA : ∀ k i j, ContDiff ℝ ∞ (fun p : Four => ((s.principal k i j).point [] p.1 p.2 : ℂ)))
    (hB : ∀ i j, ContDiff ℝ ∞ (fun p : Four => ((s.lower i j).point [] p.1 p.2 : ℂ)))
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hc : ∀ w i, ContinuousOn (v w i) (J ×ˢ univ))
    (hv : ∀ t ∈ J, ∀ w i, Differentiable ℝ (fun x => v w i (t,x)))
    (hx : ∀ t ∈ J, ∀ w i j x, fderiv ℝ (fun y => v w i (t,y)) x (axis j) = v (w ++ [j]) i (t,x))
    (hr : ∀ t ∈ J, ∀ w i j x, fderiv ℝ (fun y => r w i (t,y)) x (axis j) = r (w ++ [j]) i (t,x))
    (he : ∀ t ∈ J, ∀ i x, r [] i (t,x) = s.pointRhs f v i (t,x)) :
    ∀ w i, ContinuousOn (r w i) (J ×ˢ univ) := by
  have hExpr (w : List Axis) (i : ι) : ∃ g, JetExpression v g ∧ EqOn g (r w i) (J ×ˢ univ) := by
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨s.pointRhs f v i, ?_, fun p hp => (he p.1 hp.1 i p.2).symm⟩
      exact .add (.add (JetExpression.sum Finset.univ fun k _ =>
        JetExpression.sum Finset.univ fun j _ => .mul (.smooth _ (hA k i j)) (.jet [k] j))
        (JetExpression.sum Finset.univ fun j _ => .mul (.smooth _ (hB i j)) (.jet [] j)))
        (.smooth _ (hf i))
    | append_singleton w j ih =>
      obtain ⟨g,hg,heq⟩ := ih
      obtain ⟨_,F,hF,hD⟩ := hg.sliceDiff hv hx j
      refine ⟨F,hF,fun p hp => (hD hp).symm.trans ?_⟩
      have hslice : (fun x => g (p.1,x)) = fun x => r w i (p.1,x) :=
        funext fun x => heq (show (p.1,x) ∈ J ×ˢ (univ : Set Space3) from ⟨hp.1,mem_univ _⟩)
      unfold sliceD
      rw [hslice, hr p.1 hp.1]
  intro w i
  obtain ⟨g,hg,heq⟩ := hExpr w i
  exact (hg.continuousOn hc).congr fun _ hp => (heq hp).symm

end QG.Scalar.Geometry
