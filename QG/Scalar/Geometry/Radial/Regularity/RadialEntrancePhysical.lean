import QG.Scalar.Geometry.Radial.Regularity.RadialRateZeroStress
import QG.Scalar.Geometry.Radial.Evolution.RadialAffinePlane
import QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance

/-! Differentiability in physical space on a fixed selected entrance ray. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet.EntrancePhysical

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Approximation

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

open private boundedFieldToLpTop from QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition

structure SmoothRay (integrable : Prop) (f : ℝ → Function3) : Prop where
  bounded : ∃ F : ℝ → BoundedField, ContDiffAt ℝ 1 F 0 ∧ ∀ᶠ s in 𝓝 0, ⇑(F s) = f s
  squareIntegrable : integrable →
    ∃ F : ℝ → RealL2, ContDiffAt ℝ 1 F 0 ∧ ∀ᶠ s in 𝓝 0, ⇑(F s) =ᵐ[volume] f s

abbrev Coeff := SmoothRay False
abbrev Rate := SmoothRay True

namespace SmoothRay

variable {p q : Prop} {f g : ℝ → Function3}

theorem eventuallyEq (h : SmoothRay p f) (he : ∀ᶠ s in 𝓝 0, ∀ x, f s x = g s x) :
    SmoothRay p g := by
  have he' : f =ᶠ[𝓝 0] g := he.mono fun _ hs => funext hs
  obtain ⟨⟨B,hB,hBE⟩,hL⟩ := h
  refine ⟨⟨B,hB,(hBE.and he').mono fun _ h => h.1.trans h.2⟩,fun hp => ?_⟩
  obtain ⟨L,hL,hLE⟩ := hL hp
  exact ⟨L,hL,(hLE.and he').mono fun _ h => h.1.trans (.of_forall (congrFun h.2))⟩

protected theorem const (c : ℝ) : Coeff (fun _ _ => c) :=
  ⟨⟨fun _ => BoundedContinuousFunction.const Space3 c,contDiffAt_const,.of_forall fun _ => rfl⟩,
    False.elim⟩

protected theorem zero : SmoothRay p 0 :=
  ⟨⟨0,contDiffAt_const,.of_forall fun _ => rfl⟩,
    fun _ => ⟨0,contDiffAt_const,.of_forall fun _ => Lp.coeFn_zero ..⟩⟩

protected theorem add (hf : SmoothRay p f) (hg : SmoothRay p g) : SmoothRay p (f+g) := by
  obtain ⟨F,hF,heF⟩ := hf.bounded
  obtain ⟨G,hG,heG⟩ := hg.bounded
  refine ⟨⟨F+G,hF.add hG,?_⟩,fun hp => ?_⟩
  · filter_upwards [heF,heG] with s h₁ h₂
    exact funext fun x => by simp [h₁,h₂]
  · obtain ⟨L,hL,heL⟩ := hf.squareIntegrable hp
    obtain ⟨M,hM,heM⟩ := hg.squareIntegrable hp
    exact ⟨L+M,hL.add hM,(heL.and heM).mono fun s h => (Lp.coeFn_add (L s) (M s)).trans
      (h.1.add h.2)⟩

protected theorem scale (hf : SmoothRay p f) (c : ℝ) : SmoothRay p (c • f) := by
  obtain ⟨F,hF,heF⟩ := hf.bounded
  refine ⟨⟨c • F,hF.const_smul c,?_⟩,fun hp => ?_⟩
  · filter_upwards [heF] with s hs
    exact funext fun x => by simp [hs]
  · obtain ⟨L,hL,heL⟩ := hf.squareIntegrable hp
    exact ⟨c • L,hL.const_smul c,heL.mono fun s hs =>
      (Lp.coeFn_smul c (L s)).trans (hs.const_smul c)⟩

protected theorem sub (hf : SmoothRay p f) (hg : SmoothRay p g) : SmoothRay p (f-g) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using hf.add (hg.scale (-1))

private theorem holder_rep
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderTriple p q 2]
    {f g : ℝ → Function3}
    (hf : ∃ F : ℝ → SpatialLp p, ContDiffAt ℝ 1 F 0 ∧ ∀ᶠ s in 𝓝 0, ⇑(F s) =ᵐ[volume] f s)
    (hg : ∃ G : ℝ → SpatialLp q, ContDiffAt ℝ 1 G 0 ∧ ∀ᶠ s in 𝓝 0, ⇑(G s) =ᵐ[volume] g s) :
    ∃ L : ℝ → RealL2, ContDiffAt ℝ 1 L 0 ∧ ∀ᶠ s in 𝓝 0, ⇑(L s) =ᵐ[volume] (f*g) s := by
  obtain ⟨F,hF,heF⟩ := hf
  obtain ⟨G,hG,heG⟩ := hg
  let B := ContinuousLinearMap.mul ℝ ℝ
  let L := B.holderL (volume : Measure Space3) p q 2
  refine ⟨fun s => L (F s) (G s),(L.contDiff.contDiffAt.comp 0 hF).clm_apply hG,?_⟩
  filter_upwards [heF,heG] with s hf hg
  filter_upwards [B.coeFn_holder (r := 2) (F s) (G s),hf,hg] with x hB hx hy
  simp only [L,ContinuousLinearMap.holderL_apply_apply,hB,hx,hy,B,
    ContinuousLinearMap.mul_apply',Pi.mul_apply]

private theorem top_rep (h : SmoothRay p f) :
    ∃ F : ℝ → SpatialLp ∞, ContDiffAt ℝ 1 F 0 ∧ ∀ᶠ s in 𝓝 0, ⇑(F s) =ᵐ[volume] f s := by
  obtain ⟨F,hF,heF⟩ := h.bounded
  exact ⟨boundedFieldToLpTop ∘ F,boundedFieldToLpTop.contDiff.contDiffAt.comp 0 hF,
    heF.mono fun s hs => ((F s).memLp_top.coeFn_toLp).trans (.of_forall (congrFun hs))⟩

theorem mul (hf : SmoothRay p f) (hg : SmoothRay q g)
    {b : Prop} (hb : b → p ∨ q) : SmoothRay b (f*g) := by
  obtain ⟨F,hF,heF⟩ := hf.bounded
  obtain ⟨G,hG,heG⟩ := hg.bounded
  refine ⟨⟨F*G,hF.mul hG,?_⟩,fun h => ?_⟩
  · filter_upwards [heF,heG] with s h₁ h₂
    exact funext fun x => by simp [h₁,h₂]
  · rcases hb h with hp | hq
    · exact holder_rep (hf.squareIntegrable hp) hg.top_rep
    · exact holder_rep hf.top_rep (hg.squareIntegrable hq)

theorem mul_rate (hf : Coeff f) (hg : Rate g) : Rate (f*g) := hf.mul hg Or.inr

theorem mul_coefficient (hf : Rate f) (hg : Coeff g) : Rate (f*g) := hf.mul hg Or.inl

theorem fun_sum {ι : Type*} (I : Finset ι) {F : ι → ℝ → Function3}
    (h : ∀ i ∈ I, SmoothRay p (F i)) : SmoothRay p (fun s x => ∑ i ∈ I, F i s x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact SmoothRay.zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp {u : ℝ → ℝ} (hu : ∀ n : ℕ, ContDiff ℝ n u)
    (hf : SmoothRay p f) : Coeff (fun s x => u (f s x)) := by
  obtain ⟨F,hF,heF⟩ := hf.bounded
  exact ⟨⟨fun s => boundedComposition u (hu 0).continuous (F s),
    (boundedComposition_contDiff (A := Space3) hu 1).contDiffAt.comp 0 hF,
    heF.mono fun _ hs => funext fun x => by simp [hs]⟩,False.elim⟩

theorem derivative (h : Rate f) :
    ∃ F : ℝ → RealL2, ∃ d : Function3, ∃ hd : MemLp d 2 volume,
      (∀ᶠ s in 𝓝 0, ⇑(F s) =ᵐ[volume] f s) ∧
      HasDerivAt F (hd.toLp d) 0 ∧
      ∀ x, HasDerivAt (fun s => f s x) (d x) 0 := by
  obtain ⟨B,hB,heB⟩ := h.bounded
  obtain ⟨L,hL,heL⟩ := h.squareIntegrable True.intro
  let G (s : ℝ) : ScalarReadout := (B s,L s)
  have hG : HasDerivAt G (deriv B 0,deriv L 0) 0 :=
    ((hB.differentiableAt_one).hasDerivAt).prodMk ((hL.differentiableAt_one).hasDerivAt)
  have hN : ∀ᶠ s in 𝓝 0, G s ∈ scalarReadoutAgreement := by
    filter_upwards [heB,heL] with s hb hl
    exact hl.trans (.of_forall (congrFun hb.symm))
  have hG₀ := hN.self_of_nhds
  have hAgree : (deriv B 0,deriv L 0) ∈ scalarReadoutAgreement := by
    apply scalarReadoutAgreement_closed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hG)
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds] with s hs
    rw [slope_def_module]
    exact scalarReadoutAgreement.smul_mem ((s-(0 : ℝ))⁻¹) (scalarReadoutAgreement.sub_mem hs hG₀)
  let d : Function3 := ⇑(deriv B 0)
  have he : ⇑(deriv L 0) =ᵐ[volume] d := hAgree
  have hd : MemLp d 2 volume := (Lp.memLp _).ae_eq he
  have hEq : hd.toLp d = deriv L 0 := by
    apply Lp.ext
    exact hd.coeFn_toLp.trans he.symm
  refine ⟨L,d,hd,heL,hEq ▸ hL.differentiableAt_one.hasDerivAt,fun x => ?_⟩
  let E : BoundedField →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have hEval := E.hasFDerivAt.comp_hasDerivAt 0 hB.differentiableAt_one.hasDerivAt
  exact hEval.congr_of_eventuallyEq (heB.mono fun _ hs => congrFun hs.symm x)

end SmoothRay

end QG.Scalar.Geometry.Dirichlet.EntrancePhysical
