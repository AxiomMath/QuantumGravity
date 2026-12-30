import QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual
import QG.Scalar.Geometry.MassVariation.MassRayEntranceImplicit

/-! Recover joint physical regularity of the affine weak-stationary germ
from the implicit equation with translated entrance data. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open private nativeAuxiliaryIncrement_test from QG.Scalar.Geometry.MassVariation.MassRayEntranceImplicit
open private testSlot_value from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit

@[reducible] private local instance translatedImplicitWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance translatedImplicitWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)
local notation "ShiftRay" => (Space3 × ℝ)

/-- Any continuous strong ray germ solving the exact original weak
equation has a smooth germ of strong spatial translations. -/
theorem continuation_stationary_germ_smooth_strongShift
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    (v : Amp) (hv : SmoothEnergy v)
    (Z : ℝ → StrongAux) (hZ₀ : Z 0 = 0) (hZ : ContinuousAt Z 0)
    (hstat : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, QG.ScalarModel.variation w →
      weakVariation units (A.y t + s • v) (strongRayAuxiliary (A.a t) (s,Z s)) w = 0) :
    ∃ ρ > (0 : ℝ), ContDiffOn ℝ ∞
      (fun p : ShiftRay => strongAuxiliaryShift p.1 (Z p.2)) (Metric.ball 0 ρ) := by
  obtain ⟨r,hr,F,hF,hF₀,hpair,hzero⟩ := continuationCentre_translatedStrongResidual_smooth A t v hv
  let G (p : ShiftRay × StrongAux) := F (p.1.1,(p.1.2,p.2))
  let R : (ShiftRay × StrongAux) ≃L[ℝ] StrongTranslatedRayParameter :=
    ContinuousLinearEquiv.prodAssoc ℝ _ _ _
  let U := R ⁻¹' ((univ : Set Space3) ×ˢ Metric.ball (0 : StrongRayParameter) r)
  have hU : IsOpen U := (isOpen_univ.prod Metric.isOpen_ball).preimage R.continuous
  have hU₀ : (0,0) ∈ U := ⟨mem_univ _, Metric.mem_ball_self hr⟩
  have hGU : ContDiffOn ℝ ∞ G U := hF.comp R.contDiff.contDiffOn (fun _ hz => hz)
  have hG : ContDiffAt ℝ ∞ G (0,0) := hGU.contDiffAt (hU.mem_nhds hU₀)
  have hG₀ : G (0,0) = 0 := hF₀
  let ι : StrongRayParameter →L[ℝ] (ShiftRay × StrongAux) :=
    ((0 : StrongRayParameter →L[ℝ] Space3).prod (ContinuousLinearMap.fst ℝ ℝ StrongAux)).prod
      (ContinuousLinearMap.snd ℝ ℝ StrongAux)
  let F₀ := G ∘ ι
  have hn' : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hι : ι (0,0) = (0,0) := rfl
  have hGd := hG.differentiableAt hn'
  have hF₀d := (hι.symm ▸ hGd.hasFDerivAt).comp (0,0) ι.hasFDerivAt
  have hD := continuation_strongResidual_partialDerivative A t F₀ 0 hF₀d.differentiableAt
    (fun u w _ hw => by
      let d := fun q => includeScalar 6 (testSlot q u)
      let line (s : ℝ) : StrongRayParameter := (0,0 + s • d)
      have hline₀ : line 0 = (0,0) := by simp [line]
      have hline : Continuous line := continuous_const.prodMk (continuous_const.add
        (continuous_id.smul continuous_const))
      have hm : Metric.ball (0 : StrongRayParameter) r ∈ 𝓝 (line 0) := by
        rw [hline₀]
        exact Metric.ball_mem_nhds _ hr
      filter_upwards [hline.continuousAt.eventually hm] with s hs
      have H := hpair (0,line s) hs w hw
      change ⟪strongAuxiliaryForget (F (0,(0,0+s • d))), includeWeakAux w⟫_ℝ = _
      simpa only [
        translatedStrongRayFree_at_zero, translatedStrongRayAuxiliary_at_zero, line, Prod.fst,
        Prod.snd, zero_smul, add_zero, zero_add, strongRayAuxiliary, d,
        nativeAuxiliaryIncrement_test] using H)
  let D (p : ShiftRay × StrongAux) :=
    (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ShiftRay StrongAux)
  have hDweak (u : StrongAux) : strongAuxiliaryForget (D (0,0) u) =
      weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget u) := by
    have H := hD u
    rw [show fderiv ℝ F₀ (0,0) = (fderiv ℝ G (0,0)).comp ι from hF₀d.fderiv] at H
    exact H
  obtain ⟨T₀,hT₀,_,T₆,hT₆,_,_⟩ := continuation_centre_hessian_strong_linear_inverse A t hC
  have hD₀ : (D (0,0)).IsInvertible := by
    have he : D (0,0) = T₆.toContinuousLinearMap := by
      ext u : 1
      apply strongAuxiliaryForget_injective
      rw [hDweak u, ContinuousLinearEquiv.coe_coe, hT₆ u, ← hT₀, ContinuousLinearEquiv.coe_coe]
    exact he.symm ▸ ⟨T₆, rfl⟩
  let W := hG.implicitFunction hn' hD₀
  have hW : ContDiffAt ℝ ∞ W 0 := hG.contDiffAt_implicitFunction hn' hD₀
  have hUnique : ∀ᶠ p in 𝓝 ((0 : ShiftRay),(0 : StrongAux)), G p = 0 ↔ W p.1 = p.2 := by
    simpa only [hG₀] using hG.eventually_apply_eq_iff_implicitFunction hn' hD₀
  let T (p : ShiftRay) := strongAuxiliaryShift p.1 (Z p.2)
  have hT : Tendsto T (𝓝 (0 : ShiftRay)) (𝓝 (0 : StrongAux)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hZ' : Tendsto Z (𝓝 0) (𝓝 (0 : StrongAux)) := by
      rw [← hZ₀]
      exact hZ
    have h : Tendsto (fun p : ShiftRay => Z p.2) (𝓝 (0 : ShiftRay)) (𝓝 (0 : StrongAux)) :=
      hZ'.comp continuous_snd.continuousAt
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with p hp
    simpa only [dist_zero_right, T, norm_strongAuxiliaryShift] using hp
  have hGerm : Tendsto (fun p : ShiftRay => (p,T p)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds hT
  have hRay : Tendsto (fun p : ShiftRay => (p.2,T p)) (𝓝 0) (𝓝 (0 : StrongRayParameter)) :=
    continuous_snd.continuousAt.tendsto.prodMk_nhds hT
  have hTzero : ∀ᶠ p in 𝓝 (0 : ShiftRay), G (p,T p) = 0 := by
    filter_upwards [hRay.eventually (Metric.ball_mem_nhds 0 hr),
      continuous_snd.continuousAt.eventually hstat] with p hball hcrit
    change F (p.1,(p.2,T p)) = 0
    apply (hzero (p.1,(p.2,T p)) hball).mpr
    have hpush : translatedStrongRayAuxiliary (A.a t) (p.1,(p.2,T p)) =
        shiftAuxFields p.1 (strongRayAuxiliary (A.a t) (p.2,Z p.2)) :=
      translatedStrongRayAuxiliary_push (A.a t) p.1 (p.2,Z p.2)
    rw [translatedStrongRayFree_shift, hpush]
    exact (weakVariation_stationary_shift_iff units _ _ p.1).mpr hcrit
  have hTW : T =ᶠ[𝓝 0] W := by
    filter_upwards [hTzero, hGerm.eventually hUnique] with p hz hu
    exact (hu.mp hz).symm
  have hTc : ContDiffAt ℝ 1 T 0 := (hW.of_le (by simp)).congr_of_eventuallyEq hTW
  obtain ⟨V,hV,hTV⟩ := hTc.contDiffOn (le_refl (1 : ℕ∞ω)) (by simp)
  have hDc : ContinuousAt D (0,0) :=
    ((hG.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  have hInv : ∀ᶠ p in 𝓝 (0 : ShiftRay), (D (p,T p)).IsInvertible :=
    hGerm.eventually (hDc.eventually hD₀.eventually_nhds)
  have hnear : ∀ᶠ p in 𝓝 (0 : ShiftRay),
      p ∈ V ∧ (p,T p) ∈ U ∧ G (p,T p) = 0 ∧ (D (p,T p)).IsInvertible := by
    filter_upwards [hV, hGerm.eventually (hU.mem_nhds hU₀), hTzero, hInv]
      with p hp hu hz hi
    exact ⟨hp,hu,hz,hi⟩
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  have hTV' := hTV.mono (fun p hp => (hsub hp).1)
  refine ⟨ρ,hρ,Metric.isOpen_ball.contDiffOn_iff.mpr fun p hp => ?_⟩
  obtain ⟨_,hUp,hZp,hIp⟩ := hsub hp
  have hGp := hGU.contDiffAt (hU.mem_nhds hUp)
  have hTp := (hTV'.contDiffAt (Metric.isOpen_ball.mem_nhds hp)).continuousAt
  have hgraph : Tendsto (fun p => (p,T p)) (𝓝 p) (𝓝 (p,T p)) :=
    tendsto_id.prodMk_nhds hTp.tendsto
  have he := hgraph.eventually (hGp.eventually_apply_eq_iff_implicitFunction hn' hIp)
  apply (hGp.contDiffAt_implicitFunction hn' hIp).congr_of_eventuallyEq
  filter_upwards [he, Metric.isOpen_ball.mem_nhds hp] with q hq hqB
  exact (hq.mp ((hsub hqB).2.2.1.trans hZp.symm)).symm

/-- Each finite strong translation order is attained by the same local germ. -/
theorem continuation_stationary_germ_contDiff_strongShift
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    (v : Amp) (hv : SmoothEnergy v) (n : ℕ) (_hn : n ≠ 0)
    (Z : ℝ → StrongAux) (hZ₀ : Z 0 = 0) (hZ : ContinuousAt Z 0)
    (hstat : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, QG.ScalarModel.variation w →
      weakVariation units (A.y t + s • v) (strongRayAuxiliary (A.a t) (s,Z s)) w = 0) :
    ContDiffAt ℝ n (fun p : ShiftRay => strongAuxiliaryShift p.1 (Z p.2)) 0 := by
  obtain ⟨ρ,hρ,h⟩ := continuation_stationary_germ_smooth_strongShift A t hC v hv Z hZ₀ hZ hstat
  exact (contDiffAt_infty.mp (h.contDiffAt (Metric.ball_mem_nhds 0 hρ))) n

/-- All eight physical auxiliary slots of the same weak-stationary germ
are smooth on a signed time interval and the full spatial domain. -/
theorem continuation_stationary_germ_smooth_auxiliary
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    (v : Amp) (hv : SmoothEnergy v)
    (Z : ℝ → StrongAux) (hZ₀ : Z 0 = 0) (hZ : ContinuousAt Z 0)
    (hstat : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, QG.ScalarModel.variation w →
      weakVariation units (A.y t + s • v) (strongRayAuxiliary (A.a t) (s,Z s)) w = 0) :
    ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot, ContDiffOn ℝ ∞
      (fun p : ℝ × Space3 =>
        auxiliarySlot (strongRayAuxiliary (A.a t) (p.1, Z p.1)) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨ρ,hρ,hCsmooth⟩ := continuation_stationary_germ_smooth_strongShift A t hC v hv Z hZ₀ hZ hstat
  refine ⟨ρ,hρ,fun q => (Metric.isOpen_ball.prod isOpen_univ).contDiffOn_iff.mpr ?_⟩
  intro p hp
  let x := p.2
  let shift (p : ℝ × Space3) : ShiftRay := (p.2-x,p.1)
  let ev : StrongAux →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x ∘L
    dirichletValue 4 ∘L ContinuousLinearMap.proj q
  have hs : ContDiffAt ℝ ∞ shift p :=
    ((contDiff_snd.sub contDiff_const).prodMk contDiff_fst).contDiffAt
  have hshift :
      ContDiffAt ℝ ∞ (fun p : ShiftRay => strongAuxiliaryShift p.1 (Z p.2)) (shift p) := by
    rw [show shift p = (0,p.1) by simp [shift,x]]
    apply hCsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds ?_)
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _)] using hp.1
  have he : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => ev
      (strongAuxiliaryShift ((shift p).1) (Z ((shift p).2)))) p :=
    (ev.contDiff.contDiffAt.comp _ hshift).comp _ hs
  obtain ⟨_,_,_,_,_,hcentre,_⟩ := A.lift t
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × Space3 => auxiliarySlot (A.a t) q p.2) p :=
    (((contDiff_infty.mpr (hcentre.regular _ (auxiliarySlot_mem (A.a t) q)).1).comp
      contDiff_snd)).contDiffAt
  convert hc.add he using 1
  funext r
  have heval (u : StrongAux) : ev u = auxiliarySlot (nativeAuxiliaryIncrement u) q x := by
    rw [nativeAuxiliaryIncrement_slot]
    rfl
  rw [auxiliarySlot_strongRayAuxiliary, Pi.add_apply, heval]
  change auxiliarySlot (A.a t) q r.2 + auxiliarySlot (nativeAuxiliaryIncrement (Z r.1)) q r.2 =
    auxiliarySlot (A.a t) q r.2 + auxiliarySlot
      (nativeAuxiliaryIncrement (strongAuxiliaryShift (r.2-x) (Z r.1))) q x
  rw [nativeAuxiliaryIncrement_shift, auxiliarySlot_shiftAuxFields]
  simp only [add_comm x, sub_add_cancel]

/-- Every physical auxiliary slot attains any prescribed finite order
at every entrance spacetime point. -/
theorem continuation_stationary_germ_contDiffAt_auxiliary
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    (v : Amp) (hv : SmoothEnergy v) (n : ℕ) (_hn : n ≠ 0)
    (Z : ℝ → StrongAux) (hZ₀ : Z 0 = 0) (hZ : ContinuousAt Z 0)
    (hstat : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, QG.ScalarModel.variation w →
      weakVariation units (A.y t + s • v) (strongRayAuxiliary (A.a t) (s,Z s)) w = 0)
    (q : AuxiliarySlot) (x : Space3) :
    ContDiffAt ℝ n (fun p : ℝ × Space3 =>
      auxiliarySlot (strongRayAuxiliary (A.a t) (p.1, Z p.1)) q p.2) (0,x) := by
  obtain ⟨ρ,hρ,h⟩ := continuation_stationary_germ_smooth_auxiliary A t hC v hv Z hZ₀ hZ hstat
  exact (contDiffAt_infty.mp ((h q).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
    ⟨Metric.mem_ball_self hρ,mem_univ x⟩))) n

/-- Every auxiliary field of the local weak-stationary ray is spatially
smooth throughout one signed time interval. -/
theorem continuation_stationary_germ_eventually_auxFields_smooth
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    (v : Amp) (hv : SmoothEnergy v)
    (Z : ℝ → StrongAux) (hZ₀ : Z 0 = 0) (hZ : ContinuousAt Z 0)
    (hstat : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, QG.ScalarModel.variation w →
      weakVariation units (A.y t + s • v) (strongRayAuxiliary (A.a t) (s,Z s)) w = 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      ∀ f ∈ auxFields (strongRayAuxiliary (A.a t) (s,Z s)), ∀ n : ℕ, ContDiff ℝ n f := by
  obtain ⟨ρ,hρ,h⟩ := continuation_stationary_germ_smooth_auxiliary A t hC v hv Z hZ₀ hZ hstat
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
  have hslots (q : AuxiliarySlot) : ContDiff ℝ ∞
      (auxiliarySlot (strongRayAuxiliary (A.a t) (s,Z s)) q) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hp : (s,x) ∈ Metric.ball (0 : ℝ) ρ ×ˢ (univ : Set Space3) := ⟨hs, mem_univ x⟩
    have hx := (h q).contDiffAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hp)
    exact hx.comp x (contDiffAt_const.prodMk contDiffAt_id)
  intro f hf n
  simp only [auxFields, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
  rcases hf with ((rfl | rfl) | ⟨i,rfl⟩) | ⟨i,rfl⟩
  · exact contDiff_infty.mp (hslots (false,none)) n
  · exact contDiff_infty.mp (hslots (true,none)) n
  · exact contDiff_infty.mp (hslots (false,some i)) n
  · exact contDiff_infty.mp (hslots (true,some i)) n

end QG.Scalar.Geometry.Dirichlet
