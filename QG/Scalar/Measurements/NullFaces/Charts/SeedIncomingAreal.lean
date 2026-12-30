import QG.Scalar.Geometry.Spacetime.SmoothLocalFlow
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadiusInverse
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Incoming radial characteristics in the raw signed spherical ADM slab. -/

noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry
open private fiberEquiv fiber_deriv from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadiusInverse

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem incoming_constant_of_deriv_zero {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {I : Set ℝ} (hI : IsOpen I)
    (hC : Convex ℝ I) {f : ℝ → Y} (hf : ∀ x ∈ I, HasDerivAt f 0 x)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : f a = f b :=
  hC.is_const_of_fderivWithin_eq_zero
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (hI.uniqueDiffWithinAt hx) |>.trans (by simp)) ha hb

/-- One smooth local inverse for a scalar fibre of a smooth map. -/
private theorem incoming_fibre_chart [CompleteSpace X]
    {O : Set (X × ℝ)} (hO : IsOpen O) {R : X × ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ R O) {a : X × ℝ} (ha : a ∈ O)
    (hDer : deriv (fun s => R (a.1,s)) a.2 ≠ 0) :
    ∃ H : OpenPartialHomeomorph (X × ℝ) (X × ℝ),
      a ∈ H.source ∧ H.source ⊆ O ∧ (∀ p, H p = (p.1,R p)) ∧
      ContDiffOn ℝ ∞ H.symm H.target := by
  let F (p : X × ℝ) := (p.1,R p)
  have hSmooth : ContDiffOn ℝ ∞ F O := contDiffOn_fst.prodMk hR
  have hRAt (p : X × ℝ) (hp : p ∈ O) := hR.contDiffAt (hO.mem_nhds hp)
  let L (p : X × ℝ) := fderiv ℝ R p
  have hDerL : L a (0,1) ≠ 0 := by
    rw [← (fiber_deriv ((hRAt a ha).differentiableAt (by simp))).deriv]
    exact hDer
  let V := O ∩ {p | L p (0,1) ≠ 0}
  have hLC : ContinuousOn (fun p => L p (0,1)) O :=
    (hR.fderiv_of_isOpen hO (m := 0) (by simp)).continuousOn.clm_apply
      continuousOn_const
  have hV : IsOpen V := by
    exact hLC.isOpen_inter_preimage hO (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
  have hFDer (p : X × ℝ) (hp : p ∈ V) :
      HasFDerivAt F (fiberEquiv (L p) hp.2 : (X × ℝ) →L[ℝ] (X × ℝ)) p := by
    simp only [fiberEquiv, ContinuousLinearEquiv.coe_ofBijective]
    exact (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.prodMk
      ((hRAt p hp.1).differentiableAt (by simp)).hasFDerivAt
  let hFa := hSmooth.contDiffAt (hO.mem_nhds ha)
  let H₀ := hFa.toOpenPartialHomeomorph F (hFDer a ⟨ha,hDerL⟩) (by simp)
  let H := H₀.restrOpen V hV
  have hSrc : H.source = H₀.source ∩ V := OpenPartialHomeomorph.restrOpen_source _ _ _
  have hH₀ : a ∈ H₀.source := hFa.mem_toOpenPartialHomeomorph_source _ _
  refine ⟨H,by rw [hSrc]; exact ⟨hH₀,ha,hDerL⟩,
    fun p hp => ((hSrc ▸ hp).2).1,fun _ => rfl,?_⟩
  intro p hp
  have hP : H.symm p ∈ V := (hSrc ▸ H.map_target hp).2
  exact (H.contDiffAt_symm hp (hFDer _ hP)
    (hSmooth.contDiffAt (hO.mem_nhds hP.1))).contDiffWithinAt

/-- The same signed characteristic flow for an open parameter family.
The elapsed variable increases to the past from the chosen centre date. -/
theorem seedIncoming_signedFamily [FiniteDimensional ℝ X]
    {O : Set (X × ℝ × ℝ)} (hO : IsOpen O) {v : X × ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) {p₀ : X} (h₀ : (p₀,0,0) ∈ O) :
    ∃ ε > 0, ∃ ρ : (X × ℝ) × ℝ → ℝ,
      let P := ball p₀ ε ×ˢ Ioo (-ε) ε
      let J := Ioo (-ε) ε
      ContDiffOn ℝ ∞ ρ (P ×ˢ J) ∧
      (∀ a ∈ P, ρ (a,0) = 0) ∧
      ∀ a ∈ P, ∀ s ∈ J, (a.1,a.2-s,ρ (a,s)) ∈ O ∧
        HasDerivAt (fun w => ρ (a,w)) (v (a.1,a.2-s,ρ (a,s))) s := by
  let field (a : X × ℝ × ℝ) := ((0 : X),(-1 : ℝ),v a)
  have hField : ContDiffOn ℝ ∞ field O :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk hv)
  obtain ⟨ε,hε,Φ,hΦ,hInit,hFlow⟩ := exists_smooth_local_flow hO hField h₀
  let J := Ioo (-ε) ε
  let P := ball p₀ ε ×ˢ J
  let initial (a : X × ℝ) : X × ℝ × ℝ := (a.1,a.2,0)
  have hInitial (a : X × ℝ) (ha : a ∈ P) : initial a ∈ ball (p₀,0,0) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
    exact ⟨ha.1,by simpa only [Real.dist_eq,sub_zero] using abs_lt.mpr ha.2,
      by simpa [initial] using hε⟩
  let arg (p : (X × ℝ) × ℝ) := (initial p.1,p.2)
  let ρ (p : (X × ℝ) × ℝ) := (Φ (arg p)).2.2
  have hArg : ContDiff ℝ ∞ arg := by dsimp [arg,initial]; fun_prop
  have h0J : (0 : ℝ) ∈ J := ⟨neg_lt_zero.mpr hε,hε⟩
  refine ⟨ε,hε,ρ,(hΦ.comp hArg.contDiffOn
    (fun p hp => ⟨hInitial p.1 hp.1,hp.2⟩)).snd.snd,?_ ,?_⟩
  · intro a ha
    exact congrArg (fun w => w.2.2) (hInit _ (hInitial a ha))
  · intro a ha s hs
    have hΦa (w : ℝ) (hw : w ∈ J) := hFlow _ (hInitial a ha) w hw
    have hΦa0 : Φ (initial a,0) = initial a := hInit _ (hInitial a ha)
    have hFixed : (Φ (initial a,s)).1 = a.1 := by
      have h := incoming_constant_of_deriv_zero isOpen_Ioo (convex_Ioo _ _)
        (f := fun w => (Φ (initial a,w)).1)
        (fun w hw => by simpa [field] using (hΦa w hw).2.hasFDerivAt.fst.hasDerivAt) hs h0J
      exact h.trans (congrArg Prod.fst hΦa0)
    have hDate : (Φ (initial a,s)).2.1 = a.2-s := by
      have h := incoming_constant_of_deriv_zero isOpen_Ioo (convex_Ioo _ _)
        (f := fun w => (Φ (initial a,w)).2.1 + w)
        (fun w hw => by
          have hd : HasDerivAt (fun w => (Φ (initial a,w)).2.1) (-1) w :=
            by simpa [field] using (hΦa w hw).2.hasFDerivAt.snd.fst.hasDerivAt
          have hAdd := hd.add (hasDerivAt_id w)
          change HasDerivAt (fun u => (Φ (initial a,u)).2.1 + u) ((-1 : ℝ) + 1) w at hAdd
          rwa [neg_add_cancel] at hAdd) hs h0J
      rw [hΦa0,add_zero] at h
      exact eq_sub_of_add_eq h
    have hState : Φ (initial a,s) = (a.1,a.2-s,ρ (a,s)) :=
      Prod.ext hFixed (Prod.ext hDate rfl)
    have hd : HasDerivAt (fun w => (Φ (initial a,w)).2.2) (v (Φ (initial a,s))) s :=
      by simpa [field] using (hΦa s hs).2.hasFDerivAt.snd.snd.hasDerivAt
    rw [hState] at hd
    exact ⟨hState ▸ (hΦa s hs).1,hd⟩

/-- The incoming characteristic radius in date coordinates, with the centre
date retained as its third argument. -/
def seedIncoming_radius {X : Type*} (ρ : (X × ℝ) × ℝ → ℝ)
    (p : (X × ℝ) × ℝ) : ℝ := ρ ((p.1.1,p.2),p.2-p.1.2)

/-- At the central equatorial datum, increasing the tip date increases
the radius of its incoming ray at date zero with the actual cone speed. -/
theorem seedIncoming_tipDerivative {v : X × ℝ × ℝ → ℝ} {p₀ : X}
    {ρ : (X × ℝ) × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hρ : ContDiffOn ℝ ∞ ρ ((ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε))
    (hInit : ∀ a ∈ ball p₀ ε ×ˢ Ioo (-ε) ε, ρ (a,0) = 0)
    (hODE : HasDerivAt (fun s => ρ ((p₀,0),s)) (v (p₀,0,0)) 0) :
    HasDerivAt (fun a => seedIncoming_radius ρ ((p₀,0),a)) (v (p₀,0,0)) 0 := by
  let a₀ : (X × ℝ) × ℝ := ((p₀,0),0)
  let L := fderiv ℝ ρ a₀
  have hZero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hMem : a₀ ∈ (ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε :=
    ⟨⟨mem_ball_self hε,hZero⟩,hZero⟩
  have hD : HasFDerivAt ρ L a₀ := ((hρ.contDiffAt
    (((isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioo).mem_nhds hMem)).differentiableAt
      (by simp)).hasFDerivAt
  have hA : HasDerivAt (fun a : ℝ => ρ ((p₀,a),0)) (L ((0,1),0)) 0 := by
    have hd : HasDerivAt (fun a : ℝ => ((p₀,a),(0 : ℝ))) ((0,1),0) 0 :=
      ((hasDerivAt_const (0 : ℝ) p₀).prodMk (hasDerivAt_id' (0 : ℝ))).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    exact hD.comp_hasDerivAt_of_eq 0 hd rfl
  have hZ : HasDerivAt (fun a : ℝ => ρ ((p₀,a),0)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds hZero] with a ha
      exact hInit (p₀,a) ⟨mem_ball_self hε,ha⟩)
  have hS : HasDerivAt (fun s : ℝ => ρ ((p₀,0),s)) (L (0,1)) 0 :=
    hD.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) (p₀,(0 : ℝ))).prodMk (hasDerivAt_id' (0 : ℝ)))
  have hLine : HasDerivAt (fun a : ℝ => ρ ((p₀,a),a)) (L ((0,1),1)) 0 := by
    have hd : HasDerivAt (fun a : ℝ => ((p₀,a),a)) ((0,1),1) 0 :=
      ((hasDerivAt_const (0 : ℝ) p₀).prodMk (hasDerivAt_id' (0 : ℝ))).prodMk
        (hasDerivAt_id' (0 : ℝ))
    exact hD.comp_hasDerivAt_of_eq 0 hd rfl
  have hSplit : (((0,1),1) : (X × ℝ) × ℝ) = ((0,1),0) + (0,1) := by simp
  rw [hSplit,map_add,hA.unique hZ,hS.unique hODE,zero_add] at hLine
  simpa only [seedIncoming_radius,sub_zero] using hLine

/-- An increasing radius fibre admits a smooth signed inverse with positive
derivative throughout the inverse chart. Its parameter is held fixed. -/
theorem seedIncoming_positiveFibreInverse [CompleteSpace X]
    {O : Set (X × ℝ)} (hO : IsOpen O) {R : X × ℝ → ℝ}
    (hR : ContDiffOn ℝ ∞ R O) {a : X × ℝ} (ha : a ∈ O)
    (hAt : 0 < deriv (fun s => R (a.1,s)) a.2) :
    ∃ H : OpenPartialHomeomorph (X × ℝ) (X × ℝ),
      a ∈ H.source ∧ H.source ⊆ O ∧ (∀ p, H p = (p.1,R p)) ∧
      ContDiffOn ℝ ∞ H.symm H.target ∧
      ∀ p ∈ H.target,
        (H.symm p).1 = p.1 ∧ R (H.symm p) = p.2 ∧
        ∃ d > 0, HasDerivAt (fun s => R (p.1,s)) d (H.symm p).2 ∧
          HasDerivAt (fun r => (H.symm (p.1,r)).2) d⁻¹ p.2 := by
  let L (p : X × ℝ) := fderiv ℝ R p (0,1)
  have hLC : ContinuousOn L O :=
    (hR.fderiv_of_isOpen hO (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const
  let V := O ∩ L ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := hLC.isOpen_inter_preimage hO isOpen_Ioi
  have hDer (p : X × ℝ) (hp : p ∈ O) : HasDerivAt (fun s => R (p.1,s)) (L p) p.2 :=
    fiber_deriv ((hR.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
  have haV : a ∈ V := ⟨ha,by change 0 < L a; rw [← (hDer a ha).deriv]; exact hAt⟩
  obtain ⟨H,hA,hIn,hEq,hC⟩ := incoming_fibre_chart hV (hR.mono inter_subset_left) haV hAt.ne'
  have hMap (p : X × ℝ) (hp : p ∈ H.target) : ((H.symm p).1,R (H.symm p)) = p :=
    (hEq (H.symm p)).symm.trans (H.right_inv hp)
  refine ⟨H,hA,hIn.trans inter_subset_left,hEq,hC,?_⟩
  intro p hp
  have hQ := hIn (H.map_target hp)
  have hEqP := Prod.mk.inj (hMap p hp)
  have hD := hDer (H.symm p) hQ.1
  rw [hEqP.1] at hD
  refine ⟨hEqP.1,hEqP.2,L (H.symm p),hQ.2,hD,?_⟩
  have hLine : ContinuousAt (fun r => (p.1,r)) p.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hInvCont : ContinuousAt (fun r => (H.symm (p.1,r)).2) p.2 :=
    ((hC.contDiffAt (H.open_target.mem_nhds hp)).continuousAt.comp hLine).snd
  apply HasDerivAt.of_local_left_inverse hInvCont hD (show L (H.symm p) ≠ 0 from hQ.2.ne')
  filter_upwards [hLine.preimage_mem_nhds (H.open_target.mem_nhds hp)] with s hs
  have hm := Prod.mk.inj (hMap (p.1,s) hs)
  exact (congrArg (fun x => R (x,(H.symm (p.1,s)).2)) hm.1).symm.trans hm.2

/-- Recover the tip date from a spacetime point near the axis. The source
coordinate is `(seed, date, tip)` and the target records `(seed, date, ρ)`. -/
theorem seedIncoming_coordinateChart [CompleteSpace X]
    {v : X × ℝ × ℝ → ℝ} {p₀ : X} {ρ : (X × ℝ) × ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hv : 0 < v (p₀,0,0))
    (hρ : ContDiffOn ℝ ∞ ρ ((ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε))
    (hInit : ∀ a ∈ ball p₀ ε ×ˢ Ioo (-ε) ε, ρ (a,0) = 0)
    (hODE : HasDerivAt (fun s => ρ ((p₀,0),s)) (v (p₀,0,0)) 0) :
    ∃ H : OpenPartialHomeomorph ((X × ℝ) × ℝ) ((X × ℝ) × ℝ),
      ((p₀,0),0) ∈ H.source ∧
      (∀ a ∈ H.source, ((a.1.1,a.2),a.2-a.1.2) ∈
        (ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε) ∧
      (∀ a, H a = (a.1,seedIncoming_radius ρ a)) ∧
      ContDiffOn ℝ ∞ H.symm H.target ∧
      ∀ a ∈ H.target, ∃ d > 0, HasDerivAt (fun b => (H.symm (a.1,b)).2) d a.2 := by
  let arg (a : (X × ℝ) × ℝ) := ((a.1.1,a.2),a.2-a.1.2)
  let B := (ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε
  have hArg : ContDiff ℝ ∞ arg := by unfold arg; fun_prop
  have hV : IsOpen (arg ⁻¹' B) :=
    ((isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioo).preimage hArg.continuous
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hAt : ((p₀,0),0) ∈ arg ⁻¹' B := by
    change ((p₀,(0 : ℝ)),(0 : ℝ)-0) ∈ B
    rw [sub_zero]
    exact ⟨⟨mem_ball_self hε,hz⟩,hz⟩
  have hR : ContDiffOn ℝ ∞ (seedIncoming_radius ρ) (arg ⁻¹' B) :=
    hρ.comp hArg.contDiffOn (fun _ h => h)
  have hSlope : 0 < deriv (fun a => seedIncoming_radius ρ ((p₀,0),a)) 0 :=
    (seedIncoming_tipDerivative hε hρ hInit hODE).deriv.symm ▸ hv
  obtain ⟨H,hH,hIn,hMap,hC,hInv⟩ := seedIncoming_positiveFibreInverse hV hR hAt hSlope
  refine ⟨H,hH,hIn,hMap,hC,fun a ha => ?_⟩
  obtain ⟨_,_,d,hd,_,hD⟩ := hInv a ha
  exact ⟨d⁻¹,inv_pos.mpr hd,hD⟩

/-- Invert the physical areal radius in signed elapsed time. The inverse
retains the seed and centre date, and the ADM date decreases with radius. -/
theorem seedIncoming_arealChart [CompleteSpace X]
    {O : Set (X × ℝ × ℝ)} {ψ : X × ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ O) {p₀ : X} (hψ₀ : ψ (p₀,0,0) ≠ 0)
    {v : X × ℝ × ℝ → ℝ} (hv : 0 < v (p₀,0,0))
    {ρ : (X × ℝ) × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hρ : ContDiffOn ℝ ∞ ρ ((ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε))
    (hInit : ∀ a ∈ ball p₀ ε ×ˢ Ioo (-ε) ε, ρ (a,0) = 0)
    (hODE : ∀ a ∈ ball p₀ ε ×ˢ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε,
      (a.1,a.2-s,ρ (a,s)) ∈ O ∧ HasDerivAt (fun w => ρ (a,w)) (v (a.1,a.2-s,ρ (a,s))) s)
    {W : Set ((X × ℝ) × ℝ)} (hW : IsOpen W) (hW₀ : ((p₀,0),0) ∈ W) :
    let B := (ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε
    let state (a : (X × ℝ) × ℝ) := (a.1.1,a.1.2-a.2,ρ a)
    let R (a : (X × ℝ) × ℝ) := ψ (state a)^2 * ρ a
    ∃ H : OpenPartialHomeomorph ((X × ℝ) × ℝ) ((X × ℝ) × ℝ),
      ((p₀,0),0) ∈ H.source ∧ H.source ⊆ B ∩ W ∧
      (∀ a, H a = (a.1,R a)) ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      ∀ a ∈ H.target, (H.symm a).1 = a.1 ∧ R (H.symm a) = a.2 ∧
        ∃ d > 0, HasDerivAt (fun s => R (a.1,s)) d (H.symm a).2 ∧
          HasDerivAt (fun r => a.1.2-(H.symm (a.1,r)).2) (-d⁻¹) a.2 := by
  dsimp only
  let B := (ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε
  let state (a : (X × ℝ) × ℝ) := (a.1.1,a.1.2-a.2,ρ a)
  let R (a : (X × ℝ) × ℝ) := ψ (state a)^2 * ρ a
  have hB : IsOpen B := (isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioo
  have hState : ContDiffOn ℝ ∞ state B :=
    contDiffOn_fst.fst.prodMk ((contDiffOn_fst.snd.sub contDiffOn_snd).prodMk hρ)
  have hPsi : ContDiffOn ℝ ∞ (ψ ∘ state) B :=
    hψ.comp hState (fun a ha => (hODE a.1 ha.1 a.2 ha.2).1)
  have hR : ContDiffOn ℝ ∞ R B := (hPsi.pow 2).mul hρ
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hzB : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ B := ⟨⟨mem_ball_self hε,hz⟩,hz⟩
  have hρ₀ : ρ ((p₀,0),0) = 0 := hInit _ hzB.1
  have hV : HasDerivAt (fun s => ρ ((p₀,0),s)) (v (p₀,0,0)) 0 := by
    simpa only [sub_zero,hρ₀] using (hODE _ hzB.1 _ hz).2
  have hC : DifferentiableAt ℝ (fun s => ψ (p₀,0-s,ρ ((p₀,0),s))) 0 :=
    ((hPsi.contDiffAt (hB.mem_nhds hzB)).comp (0 : ℝ)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hD : HasDerivAt (fun s => R ((p₀,0),s)) (ψ (p₀,0,0)^2 * v (p₀,0,0)) 0 := by
    have hp := (hC.hasDerivAt.pow 2).mul hV
    change HasDerivAt (fun s => R ((p₀,0),s)) (_ * ρ ((p₀,0),0) +
      ψ (p₀,0-0,ρ ((p₀,0),0))^2 * v (p₀,0,0)) 0 at hp
    simpa only [sub_zero,hρ₀,mul_zero,zero_add] using hp
  have hSlope : 0 < deriv (fun s => R ((p₀,0),s)) 0 := by
    rw [hD.deriv]
    exact mul_pos (sq_pos_of_ne_zero hψ₀) hv
  obtain ⟨H,hH,hSub,hMap,hC,hInv⟩ := seedIncoming_positiveFibreInverse
    (hB.inter hW) (hR.mono inter_subset_left) ⟨hzB,hW₀⟩ hSlope
  refine ⟨H,hH,hSub,hMap,hC,fun a ha => ?_⟩
  obtain ⟨h₁,h₂,d,hd,hRD,hID⟩ := hInv a ha
  exact ⟨h₁,h₂,d,hd,hRD,hID.const_sub _⟩

omit [NormedSpace ℝ X] in
/-- The two raw inverse charts agree at the literal equatorial point of
coordinate radius `b`. The same signed areal chart contains both the rim
and the axis point of the corresponding incoming characteristic. -/
theorem seedIncoming_markedRim {p₀ : X} {ε : ℝ} (hε : 0 < ε)
    {ρ : (X × ℝ) × ℝ → ℝ} (hInit : ∀ a ∈ ball p₀ ε ×ˢ Ioo (-ε) ε, ρ (a,0) = 0)
    {ψ : X × ℝ × ℝ → ℝ} (hψ : ContinuousAt ψ (p₀,0,0)) (hψ₀ : ψ (p₀,0,0) ≠ 0)
    (F H : OpenPartialHomeomorph ((X × ℝ) × ℝ) ((X × ℝ) × ℝ))
    (hF₀ : ((p₀,0),0) ∈ F.source) (hH₀ : ((p₀,0),0) ∈ H.source)
    (hF : ∀ a, F a = (a.1,seedIncoming_radius ρ a))
    (hH : ∀ a, H a = (a.1,ψ (a.1.1,a.1.2-a.2,ρ a)^2 * ρ a))
    (hDer : ∀ a ∈ F.target, ∃ d > 0, HasDerivAt (fun b => (F.symm (a.1,b)).2) d a.2) :
    ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), 0 < z.2 →
      let tip := (F.symm ((z.1,0),z.2)).2
      let rim := ψ (z.1,0,z.2)^2 * z.2
      0 < tip ∧ 0 < rim ∧
      (((z.1,tip),rim) ∈ H.target ∧ H.symm ((z.1,tip),rim) = ((z.1,tip),tip)) ∧
      (((z.1,tip),0) ∈ H.target ∧ H.symm ((z.1,tip),0) = ((z.1,tip),0)) ∧
      ρ ((z.1,tip),tip) = z.2 := by
  let a₀ : (X × ℝ) × ℝ := ((p₀,0),0)
  let frame (z : X × ℝ) : (X × ℝ) × ℝ := ((z.1,0),z.2)
  let T (z : X × ℝ) := (F.symm (frame z)).2
  have hzε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hInit₀ : ρ a₀ = 0 := hInit _ ⟨mem_ball_self hε,hzε⟩
  have hFa₀ : F a₀ = a₀ := by simp [hF,a₀,seedIncoming_radius,hInit₀]
  have hFT : a₀ ∈ F.target := hFa₀ ▸ F.map_source hF₀
  have hT₀ : T (p₀,0) = 0 := by
    change (F.symm a₀).2 = 0
    rw [← hFa₀,F.left_inv hF₀]
  have hFrame : Continuous frame :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hC : ContinuousAt T (p₀,0) :=
    ((show ContinuousAt F.symm (frame (p₀,0)) from F.continuousAt_symm hFT).comp
      (show ContinuousAt frame (p₀,0) from hFrame.continuousAt)).snd
  obtain ⟨δ,hδ,hBox⟩ := Metric.mem_nhds_iff.mp
    (hFrame.continuousAt.preimage_mem_nhds (F.open_target.mem_nhds hFT) :
      frame ⁻¹' F.target ∈ 𝓝 (p₀,(0 : ℝ)))
  have hFTarget (p : X) (hp : p ∈ ball p₀ δ) (b : ℝ) (hb : b ∈ Ioo (-δ) δ) :
      frame (p,b) ∈ F.target := by
    apply hBox
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hp,by simpa only [Real.dist_eq,sub_zero] using abs_lt.mpr hb⟩
  have hMono (p : X) (hp : p ∈ ball p₀ δ) :
      StrictMonoOn (fun b => T (p,b)) (Ioo (-δ) δ) := by
    have hD (b : ℝ) (hb : b ∈ Ioo (-δ) δ) :
        ∃ d > 0, HasDerivAt (fun s => T (p,s)) d b := hDer _ (hFTarget p hp b hb)
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro b hb
      obtain ⟨_,_,h⟩ := hD b hb
      exact h.continuousAt.continuousWithinAt
    · intro b hb
      rw [isOpen_Ioo.interior_eq] at hb
      obtain ⟨_,hd,h⟩ := hD b hb
      exact h.deriv.symm ▸ hd
  have hCSource : ContinuousAt (fun z : X × ℝ => ((z.1,(0 : ℝ)),(0 : ℝ))) (p₀,0) :=
    (continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_const
  have hPast : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), ((z.1,0),0) ∈ F.source :=
    hCSource.preimage_mem_nhds (F.open_source.mem_nhds hF₀)
  have hTipIn : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), (z.1,T z) ∈ ball p₀ ε ×ˢ Ioo (-ε) ε := by
    have h := continuousAt_fst.prodMk hC
    apply h.preimage_mem_nhds
    rw [show ((p₀,0) : X × ℝ).1 = p₀ from rfl,hT₀]
    exact (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self hε,hzε⟩
  have hSeedIn : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), z.1 ∈ ball p₀ ε :=
    continuousAt_fst.preimage_mem_nhds (ball_mem_nhds p₀ hε)
  have hCS := (continuousAt_fst.prodMk hC).prodMk hC
  have hCA := (continuousAt_fst.prodMk hC).prodMk (continuousAt_const (y := (0 : ℝ)))
  have hRimIn : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), ((z.1,T z),T z) ∈ H.source :=
    hCS.preimage_mem_nhds (by rw [hT₀]; exact H.open_source.mem_nhds hH₀)
  have hAxisIn : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), ((z.1,T z),0) ∈ H.source :=
    hCA.preimage_mem_nhds (by rw [hT₀]; exact H.open_source.mem_nhds hH₀)
  have hPsiNear : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), ψ (z.1,0,z.2) ≠ 0 := by
    have hc : ContinuousAt (fun z : X × ℝ => (z.1,(0 : ℝ),z.2)) (p₀,0) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    have hRead : ContinuousAt (fun z : X × ℝ => ψ (z.1,0,z.2)) (p₀,0) :=
      hψ.comp_of_eq hc rfl
    exact hRead.eventually_ne hψ₀
  filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds
    (show (p₀,(0 : ℝ)) ∈ ball p₀ δ ×ˢ Ioo (-δ) δ from ⟨mem_ball_self hδ,neg_lt_zero.mpr hδ,hδ⟩),
    hPast,hTipIn,hSeedIn,hRimIn,hAxisIn,hPsiNear] with z hz hPastZ hTipZ hSeedZ hRimZ hAxisZ hψZ
  intro hb
  have hZero : T (z.1,0) = 0 := by
    have hEq : F ((z.1,0),0) = frame (z.1,0) := by
      rw [hF]
      simp [frame,seedIncoming_radius,hInit (z.1,0) ⟨hSeedZ,hzε⟩]
    exact congrArg Prod.snd (hEq ▸ F.left_inv hPastZ)
  have hPos : 0 < T z := by
    have hh := hMono z.1 hz.1 ⟨neg_lt_zero.mpr hδ,hδ⟩ hz.2 hb
    change T (z.1,0) < T (z.1,z.2) at hh
    exact hZero ▸ hh
  have hRho : ρ ((z.1,T z),T z) = z.2 := by
    have he := F.right_inv (hFTarget z.1 hz.1 z.2 hz.2)
    change F (F.symm (frame z)) = frame z at he
    rw [hF] at he
    have he₁ := (Prod.mk.inj he).1
    have he₂ := (Prod.mk.inj he).2
    unfold seedIncoming_radius at he₂
    rw [he₁] at he₂
    simpa only [frame,sub_zero,T] using he₂
  have hREq : H ((z.1,T z),T z) = ((z.1,T z),ψ (z.1,0,z.2)^2 * z.2) := by
    rw [hH]
    simp only [sub_self,hRho]
  have hAEq : H ((z.1,T z),0) = ((z.1,T z),0) := by
    rw [hH]
    simp only [hInit _ hTipZ,mul_zero]
  exact ⟨hPos,mul_pos (sq_pos_of_ne_zero hψZ) hb,
    ⟨hREq ▸ H.map_source hRimZ,hREq ▸ H.left_inv hRimZ⟩,
    ⟨hAEq ▸ H.map_source hAxisZ,(congrArg H.symm hAEq).symm.trans (H.left_inv hAxisZ)⟩,hRho⟩

/-- The upper tip label increases with minus elapsed central proper time.
Its smooth inverse is defined on a common signed interval of labels. -/
theorem seedIncoming_properTime {α : ℝ → ℝ} {l h f : ℝ} (hf : f ∈ Ioo l h)
    (hα : ContDiffOn ℝ ∞ α (Ioo l h)) (hPos : ∀ t ∈ Ioo l h, 0 < α t) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ ∃ T : ℝ → ℝ,
      ContDiffOn ℝ ∞ T U ∧ T 0 = f ∧
      ∀ u ∈ U, T u ∈ Ioo l h ∧ -(∫ s in f..T u, α s) = u ∧
        HasDerivAt T (-(α (T u))⁻¹) u := by
  let J := Ioo l h
  let g (t : ℝ) := -(∫ s in f..t, α s)
  have hg (t : ℝ) (ht : t ∈ J) : HasDerivAt g (-α t) t := by
    have hin : Set.uIcc f t ⊆ J := ordConnected_Ioo.uIcc_subset hf ht
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hα.continuousOn.mono hin).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hα.continuousOn t ht)
      (hα.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht))).neg
  have hC : ContDiffOn ℝ ∞ g J := by
    apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mpr
    exact ⟨fun t ht => (hg t ht).differentiableAt.differentiableWithinAt,
      hα.neg.congr (fun t ht => (hg t ht).deriv)⟩
  have hg₀ : g f = 0 := by simp [g]
  have hFD (t : ℝ) (ht : t ∈ J) := by
    have h := (hC.contDiffAt (isOpen_Ioo.mem_nhds ht)).hasStrictDerivAt' (hg t ht) (by simp)
    exact h.hasStrictFDerivAt_equiv (neg_ne_zero.mpr (hPos t ht).ne')
  let H := (hFD f hf).toOpenPartialHomeomorph g
  let T := H.symm
  let U := H.target ∩ T ⁻¹' J
  have hU : IsOpen U := H.continuousOn_symm.isOpen_inter_preimage H.open_target isOpen_Ioo
  have hTar : (0 : ℝ) ∈ H.target := hg₀ ▸ (hFD f hf).image_mem_toOpenPartialHomeomorph_target
  have hT₀ : T 0 = f := hg₀ ▸ (hFD f hf).localInverse_apply_image
  have hU₀ : (0 : ℝ) ∈ U := ⟨hTar,by simpa only [mem_preimage,hT₀] using hf⟩
  have hEq (u : ℝ) (hu : u ∈ U) : g (T u) = u := H.right_inv hu.1
  refine ⟨U,hU,hU₀,T,?_,hT₀,?_⟩
  · intro u hu
    exact (H.contDiffAt_symm hu.1 (hFD (T u) hu.2).hasFDerivAt
      (hC.contDiffAt (isOpen_Ioo.mem_nhds hu.2))).contDiffWithinAt
  · intro u hu
    refine ⟨hu.2,hEq u hu,?_⟩
    have hInv := HasDerivAt.of_local_left_inverse (H.continuousAt_symm hu.1)
      (hg (T u) hu.2) (neg_ne_zero.mpr (hPos (T u) hu.2).ne')
      (by filter_upwards [hU.mem_nhds hu] with s hs; exact hEq s hs)
    simpa only [inv_neg] using hInv

/-- Read the signed incoming chart using the normalized central clock.
The positive-radius part is injective, and the same smooth map covers
negative radii and the whole closed reference arc. -/
theorem seedIncoming_readChart {p : X} {tip rim b : ℝ} (hRim : 0 < rim)
    {ρ : (X × ℝ) × ℝ → ℝ} {ψ v : X × ℝ × ℝ → ℝ}
    {O : Set (X × ℝ × ℝ)} {B : Set ((X × ℝ) × ℝ)} (hρ : ContDiffOn ℝ ∞ ρ B)
    (hInit : ∀ a : X × ℝ, (a,0) ∈ B → ρ (a,0) = 0)
    (hODE : ∀ a ∈ B, (a.1.1,a.1.2-a.2,ρ a) ∈ O ∧
      HasDerivAt (fun s => ρ (a.1,s)) (v (a.1.1,a.1.2-a.2,ρ a)) a.2)
    (F H : OpenPartialHomeomorph ((X × ℝ) × ℝ) ((X × ℝ) × ℝ))
    (hF : ∀ a, F a = (a.1,seedIncoming_radius ρ a))
    (hB : H.source ⊆ B)
    (hFSource : ∀ a ∈ H.source, ((a.1.1,a.1.2-a.2),a.1.2) ∈ F.source)
    (hH : ∀ a, H a = (a.1,ψ (a.1.1,a.1.2-a.2,ρ a)^2 * ρ a))
    (hHSmooth : ContDiffOn ℝ ∞ H.symm H.target)
    (hInv : ∀ a ∈ H.target, ∃ d > 0, HasDerivAt (fun r => a.1.2-(H.symm (a.1,r)).2) (-d⁻¹) a.2)
    (hArc : ∀ r ∈ Icc 0 rim, ((p,tip),r) ∈ H.target)
    (hAxis : ((p,tip),0) ∈ H.source) (hRimEnd : H.symm ((p,tip),rim) = ((p,tip),tip))
    (hHit : ρ ((p,tip),tip) = b)
    {U₀ : Set ℝ} (hU₀ : IsOpen U₀) (hU₀₀ : 0 ∈ U₀)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ ∞ T U₀) (hT₀ : T 0 = tip) (hTI : InjOn T U₀) :
    ∃ U S : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ U ⊆ U₀ ∧ IsOpen S ∧ Icc 0 rim ⊆ S ∧
      ∃ q : ℝ × ℝ → ℝ × ℝ,
        ContDiffOn ℝ ∞ q (U ×ˢ S) ∧ InjOn q (U ×ˢ S) ∧
        (∀ u ∈ U, q (u,0) = (T u,0)) ∧ q (0,rim) = (0,b) ∧
        ∀ a ∈ U ×ˢ S, (p,(q a).1,(q a).2) ∈ O ∧ ψ (p,(q a).1,(q a).2)^2 * (q a).2 = a.2 ∧
          (0 < a.2 → 0 < (q a).2) ∧ ∃ d > 0,
          HasDerivAt (fun r => q (a.1,r)) (-d,v (p,(q a).1,(q a).2)*d) a.2 := by
  let arg (a : ℝ × ℝ) : (X × ℝ) × ℝ := ((p,T a.1),a.2)
  let axisArg (u : ℝ) : (X × ℝ) × ℝ := ((p,T u),0)
  have hAxisArg : ContDiffOn ℝ ∞ axisArg U₀ :=
    (contDiffOn_const.prodMk hT).prodMk contDiffOn_const
  let U₁ := U₀ ∩ axisArg ⁻¹' H.source
  have hU₁ : IsOpen U₁ := hAxisArg.continuousOn.isOpen_inter_preimage hU₀ H.open_source
  have hU₁₀ : (0 : ℝ) ∈ U₁ := ⟨hU₀₀,by simpa [axisArg,hT₀] using hAxis⟩
  have hArg : ContDiffOn ℝ ∞ arg (U₁ ×ˢ (univ : Set ℝ)) :=
    (contDiffOn_const.prodMk (hT.comp contDiffOn_fst (fun _ h => h.1.1))).prodMk contDiffOn_snd
  let V := (U₁ ×ˢ (univ : Set ℝ)) ∩ arg ⁻¹' H.target
  have hV : IsOpen V := hArg.continuousOn.isOpen_inter_preimage (hU₁.prod isOpen_univ) H.open_target
  have hCore : ({0} : Set ℝ) ×ˢ Icc 0 rim ⊆ V := by
    rintro ⟨u,r⟩ ⟨hu,hr⟩
    change u = 0 at hu
    subst u
    exact ⟨⟨hU₁₀,mem_univ r⟩,by simpa [arg,hT₀] using hArc r hr⟩
  obtain ⟨U,S,hU,hS,h0U,hRS,hBox⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hV hCore
  have hU0 : (0 : ℝ) ∈ U := h0U rfl
  have hS0 : (0 : ℝ) ∈ S := hRS ⟨le_rfl,hRim.le⟩
  have hUsub (u : ℝ) (hu : u ∈ U) : u ∈ U₁ :=
    (hBox (show (u,(0 : ℝ)) ∈ U ×ˢ S from ⟨hu,hS0⟩)).1.1
  let inv (a : ℝ × ℝ) := H.symm (arg a)
  let q (a : ℝ × ℝ) := ((inv a).1.2-(inv a).2,ρ (inv a))
  have hIn (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) : inv a ∈ H.source := H.map_target (hBox ha).2
  have hMap (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) :
      ((inv a).1,ψ ((inv a).1.1,(q a).1,(q a).2)^2 * (q a).2) = arg a :=
    (hH (inv a)).symm.trans (H.right_inv (hBox ha).2)
  have hP (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) : (inv a).1 = (p,T a.1) :=
    (Prod.mk.inj (hMap a ha)).1
  have hArea (a : ℝ × ℝ) (ha : a ∈ U ×ˢ S) : ψ (p,(q a).1,(q a).2)^2 * (q a).2 = a.2 := by
    have hr := (Prod.mk.inj (hMap a ha)).2
    rwa [hP a ha] at hr
  have hInvC : ContDiffOn ℝ ∞ inv (U ×ˢ S) :=
    hHSmooth.comp (hArg.mono fun a ha => (hBox ha).1) (fun a ha => (hBox ha).2)
  have hq : ContDiffOn ℝ ∞ q (U ×ˢ S) :=
    (hInvC.fst.snd.sub hInvC.snd).prodMk (hρ.comp hInvC (fun a ha => hB (hIn a ha)))
  refine ⟨U,S,hU,hU0,fun u hu => (hUsub u hu).1,hS,hRS,q,hq,?_,?_,?_,?_⟩
  · intro a ha a' ha' he
    let rearrange (z : (X × ℝ) × ℝ) := ((z.1.1,z.1.2-z.2),z.1.2)
    have hFq (s : ℝ × ℝ) (hs : s ∈ U ×ˢ S) :
        F (rearrange (inv s)) = ((p,(q s).1),(q s).2) := by
      rw [hF]
      simp only [rearrange,seedIncoming_radius,sub_sub_cancel]
      change (((inv s).1.1,(q s).1),(q s).2) = ((p,(q s).1),(q s).2)
      rw [show (inv s).1.1 = p from congrArg Prod.fst (hP s hs)]
    have hInvEq := F.injOn (hFSource _ (hIn a ha)) (hFSource _ (hIn a' ha')) <|
      (hFq a ha).trans ((congrArg (fun w : ℝ × ℝ => ((p,w.1),w.2)) he).trans (hFq a' ha').symm)
    have hTEq : T a.1 = T a'.1 := by
      have ht := congrArg Prod.snd hInvEq
      change (inv a).1.2 = (inv a').1.2 at ht
      rw [hP a ha,hP a' ha'] at ht
      exact ht
    have hrEq : a.2 = a'.2 := by
      rw [← hArea a ha,← hArea a' ha',he]
    exact Prod.ext (hTI (hUsub _ ha.1).1 (hUsub _ ha'.1).1 hTEq) hrEq
  · intro u hu
    have hSource := (hUsub u hu).2
    have hZero : ρ (axisArg u) = 0 := hInit (p,T u) (hB hSource)
    have he : H (axisArg u) = axisArg u := by rw [hH,hZero]; simp [axisArg]
    have hi : inv (u,0) = axisArg u := by
      change H.symm (axisArg u) = axisArg u
      exact (congrArg H.symm he).symm.trans (H.left_inv hSource)
    simp only [q,hi,hZero,axisArg,sub_zero]
  · have hi : inv (0,rim) = ((p,tip),tip) := by simpa [inv,arg,hT₀] using hRimEnd
    simp only [q,hi,sub_self,hHit]
  · intro a ha
    have hSeed : (inv a).1.1 = p := congrArg Prod.fst (hP a ha)
    have hState : ((inv a).1.1,(inv a).1.2-(inv a).2,ρ (inv a)) = (p,(q a).1,(q a).2) :=
      Prod.ext hSeed rfl
    have hSol := hODE _ (hB (hIn a ha))
    rw [hState] at hSol
    refine ⟨hSol.1,hArea a ha,fun h => ?_,?_⟩
    · by_contra! h
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h))
        ((hArea a ha).symm ▸ ‹0 < a.2›)
    obtain ⟨d,hd,hDate⟩ := hInv _ (hBox ha).2
    let s (r : ℝ) := (H.symm ((p,T a.1),r)).2
    change HasDerivAt (fun r => T a.1-s r) (-d⁻¹) a.2 at hDate
    have hs : HasDerivAt s d⁻¹ a.2 := by
      have hh := hDate.const_sub (T a.1)
      simpa only [sub_sub_cancel,neg_neg] using hh
    have hRay := hSol.2
    rw [hP a ha] at hRay
    change HasDerivAt (fun r => ρ ((p,T a.1),r)) (v (p,(q a).1,(q a).2)) (s a.2) at hRay
    have hRad := hRay.comp a.2 hs
    have hBoth := hDate.prodMk hRad
    refine ⟨d⁻¹, inv_pos.mpr hd,hBoth.congr_of_eventuallyEq ?_⟩
    filter_upwards [hS.mem_nhds ha.2] with r hr
    have hp := hP (a.1,r) ⟨ha.1,hr⟩
    symm
    change (T a.1 - s r,ρ ((p,T a.1),s r)) = q (a.1,r)
    change (inv (a.1,r)).1 = (p,T a.1) at hp
    exact Prod.ext (congrArg (fun t => t-s r) (congrArg Prod.snd hp).symm)
      (congrArg (fun x => ρ (x,s r)) hp.symm)

/-- For a smooth raw spherical slab around the equatorial centre, one
neighbourhood of the base seed and zero coordinate radius supplies incoming
charts for every positive coordinate radius in that neighbourhood. The
clock starts at the central future tip picked by the equatorial hit. -/
theorem seedIncoming_rawTube [FiniteDimensional ℝ X]
    {O : Set (X × ℝ × ℝ)} (hO : IsOpen O) {p₀ : X} (h₀ : (p₀,0,0) ∈ O)
    (ψ α β : X × ℝ × ℝ → ℝ) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O)
    (hψPos : ∀ a ∈ O, 0 < ψ a) (hαPos : ∀ a ∈ O, 0 < α a) (hβ₀ : β (p₀,0,0) = 0) :
    let v (a : X × ℝ × ℝ) := α a / ψ a^2 + β a
    ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), 0 < z.2 →
      ∃ tip > 0, ∃ rim > 0, rim = ψ (z.1,0,z.2)^2 * z.2 ∧
        ∃ U S : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ IsOpen S ∧ Icc 0 rim ⊆ S ∧
          ∃ T : ℝ → ℝ, ∃ q : ℝ × ℝ → ℝ × ℝ,
            ContDiffOn ℝ ∞ T U ∧ T 0 = tip ∧
            (∀ u ∈ U, q (u,0) = (T u,0) ∧ -(∫ s in tip..T u, α (z.1,s,0)) = u ∧
              HasDerivAt T (-(α (z.1,T u,0))⁻¹) u) ∧
            ContDiffOn ℝ ∞ q (U ×ˢ S) ∧ InjOn q (U ×ˢ S) ∧ q (0,rim) = (0,z.2) ∧
            ∀ a ∈ U ×ˢ S, (z.1,(q a).1,(q a).2) ∈ O ∧
              0 < v (z.1,(q a).1,(q a).2) ∧
              ψ (z.1,(q a).1,(q a).2)^2 * (q a).2 = a.2 ∧
              (0 < a.2 → 0 < (q a).2) ∧ ∃ d > 0,
              HasDerivAt (fun r => q (a.1,r)) (-d,v (z.1,(q a).1,(q a).2)*d) a.2 := by
  dsimp only
  let v (a : X × ℝ × ℝ) := α a / ψ a^2 + β a
  have hv : ContDiffOn ℝ ∞ v O :=
    (hα.div (hψ.pow 2) (fun a ha => pow_ne_zero 2 (hψPos a ha).ne')).add hβ
  have hv₀ : 0 < v (p₀,0,0) := by
    simp only [v,hβ₀,add_zero]
    exact div_pos (hαPos _ h₀) (sq_pos_of_pos (hψPos _ h₀))
  let V := O ∩ v ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := hv.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨ε,hε,ρ,hρ,hInit,hODE⟩ := seedIncoming_signedFamily hV
    (hv.mono inter_subset_left) (show (p₀,0,0) ∈ V from ⟨h₀,hv₀⟩)
  let B := (ball p₀ ε ×ˢ Ioo (-ε) ε) ×ˢ Ioo (-ε) ε
  have hz : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have haB : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ B := ⟨⟨mem_ball_self hε,hz⟩,hz⟩
  have hzρ : ρ ((p₀,0),0) = 0 := hInit _ haB.1
  have hd₀ : HasDerivAt (fun s => ρ ((p₀,0),s)) (v (p₀,0,0)) 0 := by
    simpa only [sub_zero,hzρ] using (hODE _ haB.1 _ hz).2
  obtain ⟨F,hF₀,_,hF,_,hFDer⟩ := seedIncoming_coordinateChart hε hv₀ hρ hInit hd₀
  let reframe (a : (X × ℝ) × ℝ) : (X × ℝ) × ℝ := ((a.1.1,a.1.2-a.2),a.1.2)
  let W := reframe ⁻¹' F.source
  have hFrame : Continuous reframe := by unfold reframe; fun_prop
  have hW : IsOpen W := F.open_source.preimage hFrame
  have hW₀ : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ W := by simpa [W,reframe] using hF₀
  obtain ⟨H,hH₀,hHSub,hH,hHC,hHDer⟩ := seedIncoming_arealChart
    (hψ.mono inter_subset_left : ContDiffOn ℝ ∞ ψ V) (hψPos _ h₀).ne'
    hv₀ hε hρ hInit hODE hW hW₀
  have hψ₀ : ContinuousAt ψ (p₀,0,0) := (hψ.contDiffAt (hO.mem_nhds h₀)).continuousAt
  have hRims := seedIncoming_markedRim hε hInit hψ₀ (hψPos _ h₀).ne' F H hF₀ hH₀ hF hH hFDer
  let tipOf (z : X × ℝ) := (F.symm ((z.1,0),z.2)).2
  let rimOf (z : X × ℝ) := ψ (z.1,0,z.2)^2 * z.2
  have hFT : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ F.target := by
    have h := F.map_source hF₀
    rwa [hF,seedIncoming_radius,sub_zero,hzρ] at h
  have hHT : ((p₀,(0 : ℝ)),(0 : ℝ)) ∈ H.target := by
    have h := H.map_source hH₀
    rw [hH] at h
    change ((p₀,(0 : ℝ)),ψ (p₀,0-0,ρ ((p₀,0),0))^2 * ρ ((p₀,0),0)) ∈ H.target at h
    simpa only [hzρ,mul_zero] using h
  have hTip₀ : tipOf (p₀,0) = 0 := by
    have h := F.left_inv hF₀
    rw [hF,seedIncoming_radius,sub_zero,hzρ] at h
    exact congrArg Prod.snd h
  have hTipC : ContinuousAt tipOf (p₀,0) := by
    have hc : ContinuousAt (fun z : X × ℝ => ((z.1,(0 : ℝ)),z.2)) (p₀,0) :=
      (continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd
    exact ((F.continuousAt_symm hFT).comp_of_eq hc rfl).snd
  have hRimC : ContinuousAt rimOf (p₀,0) := by
    have hc : ContinuousAt (fun z : X × ℝ => (z.1,(0 : ℝ),z.2)) (p₀,0) :=
      continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)
    exact ((hψ₀.comp_of_eq hc rfl).pow 2).mul continuousAt_snd
  obtain ⟨δ,hδ,hLarge⟩ := Metric.mem_nhds_iff.mp (H.open_target.mem_nhds hHT)
  have hNow : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), (z.1,tipOf z) ∈ ball (p₀,0) δ :=
    (continuousAt_fst.prodMk hTipC).preimage_mem_nhds (by rw [hTip₀]; exact ball_mem_nhds _ hδ)
  have hSmall : ∀ᶠ z : X × ℝ in 𝓝 (p₀,0), rimOf z < δ := by
    have hZero : rimOf (p₀,0) = 0 := by simp [rimOf]
    exact hRimC.preimage_mem_nhds (hZero.symm ▸ Iio_mem_nhds hδ)
  filter_upwards [hRims,hNow,hSmall] with z hRimZ hTipNear hRimNear
  intro hb
  let tip := tipOf z
  let rim := rimOf z
  obtain ⟨hTip,hRim,⟨_,hEnd⟩,⟨hAxisTar,hAxisEq⟩,hHit⟩ := hRimZ hb
  have hArc (r : ℝ) (hr : r ∈ Icc 0 rim) : ((z.1,tip),r) ∈ H.target := by
    apply hLarge
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hTipNear,by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hr.1] using hr.2.trans_lt hRimNear⟩
  have hAxis : ((z.1,tip),0) ∈ H.source := hAxisEq ▸ H.map_target hAxisTar
  have hAxisB := (hHSub hAxis).1
  have hAxisV : (z.1,tip,0) ∈ V := by
    simpa only [sub_zero,hInit _ hAxisB.1] using (hODE _ hAxisB.1 _ hAxisB.2).1
  let central (t : ℝ) := (z.1,t,(0 : ℝ))
  have hCent : ContDiff ℝ ∞ central := by unfold central; fun_prop
  obtain ⟨l,h,hTipInt,hInt⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hV.preimage hCent.continuous).mem_nhds hAxisV)
  obtain ⟨U₀,hU₀,hU₀₀,T,hT,hT₀,hClock⟩ := seedIncoming_properTime hTipInt
    ((hα.mono inter_subset_left : ContDiffOn ℝ ∞ α V).comp hCent.contDiffOn hInt)
    (fun t ht => hαPos _ (hInt ht).1)
  have hTI : InjOn T U₀ := by
    intro u hu u' hu' he
    rw [← (hClock u hu).2.1,← (hClock u' hu').2.1,he]
  obtain ⟨U,S,hU,hUzero,hUin,hS,hSin,q,hq,hqInj,hqAxis,hqRim,hqLaw⟩ :=
    seedIncoming_readChart hRim hρ (fun a ha => hInit a ha.1)
      (fun a ha => hODE a.1 ha.1 a.2 ha.2) F H hF
      (hHSub.trans inter_subset_left) (fun a ha => (hHSub ha).2) hH hHC
      (fun a ha => by
        obtain ⟨_,_,d,hd,_,hD⟩ := hHDer a ha
        exact ⟨d,hd,hD⟩)
      hArc hAxis hEnd hHit hU₀ hU₀₀ hT hT₀ hTI
  refine ⟨tip,hTip,rim,hRim,rfl,U,S,hU,hUzero,hS,hSin,T,q,hT.mono hUin,hT₀,
    fun u hu => ⟨hqAxis u hu,(hClock u (hUin hu)).2⟩,hq,hqInj,hqRim,?_⟩
  intro a ha
  exact ⟨(hqLaw a ha).1.1,(hqLaw a ha).1.2,(hqLaw a ha).2⟩

end QG.Scalar.Laboratory
