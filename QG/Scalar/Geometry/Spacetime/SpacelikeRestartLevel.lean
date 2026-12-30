import QG.Scalar.Geometry.Spacetime.BoundaryRestartMatch
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The compact exterior maximum and the resulting spacelike graph.
The local time-separation function is an explicit geometric premise. -/

noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

/-- Maximizing a positive smooth function on the trapped exterior set
produces a boundary point and a whole level in the comparison closure.
Nonvanishing differential prevents any local maximum in the open exterior. -/
theorem exterior_maximum_level_in_closure_of_continuous {U K W : Set Four} (hU : IsOpen U)
    (hK : IsCompact K) (hKW : K ⊆ W) (hW : IsOpen W)
    {τ : Four → ℝ} (hτ : ContinuousOn τ W)
    (hRegular : ∀ q ∈ W, 0 < τ q → fderiv ℝ τ q ≠ 0)
    (hTrap : ∀ q ∈ W, q ∉ U → 0 < τ q → q ∈ K)
    {p : Four} (hpW : p ∈ W) (hpU : p ∉ U) (hpτ : 0 < τ p) :
    ∃ z ∈ W, z ∉ U ∧ 0 < τ z ∧ IsMaxOn τ (K ∩ Uᶜ) z ∧
      ∀ q ∈ W, τ q = τ z → q ∈ closure U := by
  let E := K ∩ Uᶜ
  have hE : IsCompact E := hK.inter_right hU.isClosed_compl
  have hp : p ∈ E := ⟨hTrap p hpW hpU hpτ,hpU⟩
  obtain ⟨z,hz,hMax⟩ := hE.exists_isMaxOn ⟨p,hp⟩ (hτ.mono (inter_subset_left.trans hKW))
  have hPos := hpτ.trans_le (hMax hp)
  refine ⟨z,hKW hz.1,hz.2,hPos,hMax,fun q hqW hqLevel => ?_⟩
  by_contra hqOut
  have hqPos : 0 < τ q := hqLevel.symm ▸ hPos
  have hN : W ∩ (closure U)ᶜ ∈ 𝓝 q :=
    (hW.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hqW,hqOut⟩
  have hLocal : IsLocalMax τ q := by
    filter_upwards [hN] with y hy
    by_cases hyPos : 0 < τ y
    · have hyU : y ∉ U := fun h => hy.2 (subset_closure h)
      exact (hMax ⟨hTrap y hy.1 hyU hyPos,hyU⟩).trans_eq hqLevel.symm
    · exact (le_of_not_gt hyPos).trans hqPos.le
  exact hRegular q hqW hqPos hLocal.fderiv_eq_zero

/-- A positive regular level achieving the exterior maximum lies in the
comparison closure. -/
theorem exterior_maximum_level_in_closure {U K W : Set Four} (hU : IsOpen U)
    (hK : IsCompact K) (hKW : K ⊆ W) (hW : IsOpen W)
    {τ : Four → ℝ} (hτ : ContDiffOn ℝ 1 τ W)
    (hRegular : ∀ q ∈ W, 0 < τ q → fderiv ℝ τ q ≠ 0)
    (hTrap : ∀ q ∈ W, q ∉ U → 0 < τ q → q ∈ K)
    {p : Four} (hpW : p ∈ W) (hpU : p ∉ U) (hpτ : 0 < τ p) :
    ∃ z ∈ W, z ∉ U ∧ 0 < τ z ∧ ∀ q ∈ W, τ q = τ z → q ∈ closure U := by
  obtain ⟨z,hzW,hzOut,hzPos,_,hLevel⟩ := exterior_maximum_level_in_closure_of_continuous
    hU hK hKW hW hτ.continuousOn hRegular hTrap hpW hpU hpτ
  exact ⟨z,hzW,hzOut,hzPos,hLevel⟩

private theorem exists_level_map_derivative_equiv {τ : Four → ℝ} {z : Four}
    (hτ : DifferentiableAt ℝ τ z) (hVertical : fderiv ℝ τ z (1,0) ≠ 0) :
    ∃ E : Four ≃L[ℝ] Four, HasFDerivAt (fun p : Four => (τ p,p.2))
      (E : Four →L[ℝ] Four) z := by
  let D := fderiv ℝ τ z
  let L : Four →L[ℝ] Four := D.prod (ContinuousLinearMap.snd ℝ ℝ Space3)
  have hInj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L.toLinearMap).mpr
    intro v hv
    have hvS : v.2 = 0 := congrArg Prod.snd hv
    have hvT : D v = 0 := congrArg Prod.fst hv
    have he : v = v.1 • ((1,0) : Four) := by
      apply Prod.ext
      · simp
      · simpa only [Prod.smul_snd,smul_zero] using hvS
    have hZero : v.1 * D (1,0) = 0 := by
      have h := (congrArg D he).symm.trans hvT
      simpa only [map_smul,smul_eq_mul] using h
    exact Prod.ext ((mul_eq_zero.mp hZero).resolve_right hVertical) hvS
  let E : Four ≃L[ℝ] Four :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective L.toLinearMap ⟨hInj,LinearMap.injective_iff_surjective.mp hInj⟩)
  have hSnd : HasFDerivAt (fun p : Four => p.2) (ContinuousLinearMap.snd ℝ ℝ Space3) z :=
    (ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt
  exact ⟨E,hτ.hasFDerivAt.prodMk hSnd⟩

/-- A regular level of a smooth function with nonzero vertical derivative
is a graph over an open spatial neighborhood of the given point. -/
theorem exists_level_graph {W : Set Four} (hW : IsOpen W) {τ : Four → ℝ}
    {n : ℕ∞ω} (hn : n ≠ 0) (hτ : ContDiffOn ℝ n τ W)
    {z : Four} (hz : z ∈ W) (hVertical : fderiv ℝ τ z (1,0) ≠ 0) :
    ∃ (S : Set Space3) (f : Space3 → ℝ),
      IsOpen S ∧ z.2 ∈ S ∧ ContDiffOn ℝ n f S ∧ f z.2 = z.1 ∧
      ∀ x ∈ S, (f x,x) ∈ W ∧ τ (f x,x) = τ z := by
  let Q (p : Four) : Four := (τ p,p.2)
  have hAt (p : Four) (hp : p ∈ W) : ContDiffAt ℝ n τ p := hτ.contDiffAt (hW.mem_nhds hp)
  have hQ (p : Four) (hp : p ∈ W) : ContDiffAt ℝ n Q p :=
    (hAt p hp).prodMk contDiff_snd.contDiffAt
  obtain ⟨E,hD⟩ := exists_level_map_derivative_equiv ((hAt z hz).differentiableAt hn) hVertical
  let C := (hQ z hz).toOpenPartialHomeomorph Q hD hn
  have hzC : z ∈ C.source := (hQ z hz).mem_toOpenPartialHomeomorph_source hD hn
  have hC1 : Q z ∈ C.target := C.map_source hzC
  have hC0 : C.symm (Q z) = z := C.left_inv hzC
  let V := W ∩ (fun p => fderiv ℝ τ p (1,0)) ⁻¹' ({0}ᶜ : Set ℝ)
  have hCont : ContinuousOn (fun p => fderiv ℝ τ p (1,0)) W := fun p hp =>
    (((hAt p hp).continuousAt_fderiv hn).clm_apply continuousAt_const).continuousWithinAt
  have hV : IsOpen V := hCont.isOpen_inter_preimage hW isClosed_singleton.isOpen_compl
  have hzV : z ∈ V := ⟨hz,hVertical⟩
  let T := C.target ∩ C.symm ⁻¹' V
  have hT : IsOpen T := C.continuousOn_symm.isOpen_inter_preimage C.open_target hV
  have hInv : ContDiffOn ℝ n C.symm T := by
    intro q hq
    have hp : C.symm q ∈ V := hq.2
    obtain ⟨E',hD'⟩ :=
      exists_level_map_derivative_equiv ((hAt _ hp.1).differentiableAt hn) hp.2
    exact (C.contDiffAt_symm hq.1 hD' (hQ _ hp.1)).contDiffWithinAt
  let J (x : Space3) : Four := (τ z,x)
  have hJ : ContDiff ℝ n J := contDiff_const.prodMk contDiff_id
  let S := J ⁻¹' T
  let f (x : Space3) := (C.symm (J x)).1
  have hS : IsOpen S := hT.preimage hJ.continuous
  have hzS : z.2 ∈ S := by
    refine ⟨hC1,?_⟩
    change C.symm (Q z) ∈ V
    rwa [hC0]
  have hValue : f z.2 = z.1 := congrArg Prod.fst hC0
  have hf : ContDiffOn ℝ n f S := (hInv.comp hJ.contDiffOn (fun _ h => h)).fst
  refine ⟨S,f,hS,hzS,hf,hValue,fun x hx => ?_⟩
  obtain ⟨hxC,hxV⟩ : J x ∈ C.target ∧ C.symm (J x) ∈ V := hx
  have hq : C.symm (J x) ∈ W := hxV.1
  have hEq : Q (C.symm (J x)) = J x := C.right_inv hxC
  have hSecond : (C.symm (J x)).2 = x := congrArg Prod.snd hEq
  have hPoint : C.symm (J x) = (f x,x) := Prod.ext rfl hSecond
  rw [hPoint] at hq hEq
  exact ⟨hq,congrArg Prod.fst hEq⟩

/-- A smooth time-separation function with positive spacelike level
tangents and a compact exterior trapping property supplies a spacelike
restart graph in the closure, touching the exterior. -/
theorem exists_spacelike_restart_level_of_positive_smooth {U K W : Set Four} (hU : IsOpen U)
    (hK : IsCompact K) (hKW : K ⊆ W) (hW : IsOpen W)
    {g : Metric4} {τ : Four → ℝ} {n : ℕ∞ω} (hn : (1 : ℕ∞ω) ≤ n)
    (hτ : ContinuousOn τ W) (hSmooth : ContDiffOn ℝ n τ (W ∩ τ ⁻¹' Ioi 0))
    (hVertical : ∀ q ∈ W, 0 < τ q → fderiv ℝ τ q (1,0) ≠ 0)
    (hSpacelike : ∀ q ∈ W, 0 < τ q → ∀ w : Four, w ≠ 0 →
      fderiv ℝ τ q w = 0 → 0 < metricPair (g q) w w)
    (hTrap : ∀ q ∈ W, q ∉ U → 0 < τ q → q ∈ K)
    {p : Four} (hpW : p ∈ W) (hpU : p ∉ U) (hpτ : 0 < τ p) :
    ∃ (z : Four) (S : Set Space3) (f : Space3 → ℝ),
      z ∈ W ∧ z ∉ U ∧ 0 < τ z ∧ IsMaxOn τ (K ∩ Uᶜ) z ∧
      IsOpen S ∧ z.2 ∈ S ∧ ContDiffOn ℝ n f S ∧ f z.2 = z.1 ∧
      ∀ x ∈ S, (f x,x) ∈ W ∩ closure U ∧
        ∀ v : Space3, v ≠ 0 →
          0 < metricPair (g (f x,x)) (fderiv ℝ f x v,v) (fderiv ℝ f x v,v) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  obtain ⟨z,hzW,hzOut,hzPos,hMax,hLevel⟩ := exterior_maximum_level_in_closure_of_continuous
    hU hK hKW hW hτ
    (fun q hq hPos he => hVertical q hq hPos (by rw [he]; rfl)) hTrap hpW hpU hpτ
  have hP : IsOpen (W ∩ τ ⁻¹' Ioi 0) := hτ.isOpen_inter_preimage hW isOpen_Ioi
  obtain ⟨S,f,hS,hzS,hf,hzEq,hGraph⟩ := exists_level_graph hP hn0 hSmooth ⟨hzW,hzPos⟩
    (hVertical z hzW hzPos)
  refine ⟨z,S,f,hzW,hzOut,hzPos,hMax,hS,hzS,hf,hzEq,fun x hx => ?_⟩
  obtain ⟨⟨hxW,hxPos⟩,hxEq⟩ := hGraph x hx
  refine ⟨⟨hxW,hLevel (f x,x) hxW hxEq⟩,fun v hv => ?_⟩
  let G (y : Space3) : Four := (f y,y)
  let L := (fderiv ℝ f x).prod (ContinuousLinearMap.id ℝ Space3)
  have hG : HasFDerivAt G L x :=
    ((hf.contDiffAt (hS.mem_nhds hx)).differentiableAt hn0).hasFDerivAt.prodMk (hasFDerivAt_id x)
  have hAt : HasFDerivAt τ (fderiv ℝ τ (G x)) (G x) :=
    ((hSmooth.contDiffAt (hP.mem_nhds ⟨hxW,hxPos⟩)).differentiableAt hn0).hasFDerivAt
  have he : (τ ∘ G) =ᶠ[𝓝 x] fun _ => τ z :=
    Filter.mem_of_superset (hS.mem_nhds hx) fun y hy => (hGraph y hy).2
  have hD : (fderiv ℝ τ (G x)).comp L = 0 :=
    ((hAt.comp x hG).congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (τ z) x)
  exact hSpacelike (G x) hxW (hxEq.symm ▸ hzPos) (L v)
    (fun h => hv (congrArg Prod.snd h)) (DFunLike.congr_fun hD v)

/-- A smooth time-separation function supplies a spacelike restart level. -/
theorem exists_spacelike_restart_level {U K W : Set Four} (hU : IsOpen U)
    (hK : IsCompact K) (hKW : K ⊆ W) (hW : IsOpen W)
    {g : Metric4} {τ : Four → ℝ} {n : ℕ∞ω} (hn : (1 : ℕ∞ω) ≤ n)
    (hτ : ContDiffOn ℝ n τ W)
    (hVertical : ∀ q ∈ W, 0 < τ q → fderiv ℝ τ q (1,0) ≠ 0)
    (hSpacelike : ∀ q ∈ W, 0 < τ q → ∀ w : Four, w ≠ 0 →
      fderiv ℝ τ q w = 0 → 0 < metricPair (g q) w w)
    (hTrap : ∀ q ∈ W, q ∉ U → 0 < τ q → q ∈ K)
    {p : Four} (hpW : p ∈ W) (hpU : p ∉ U) (hpτ : 0 < τ p) :
    ∃ (z : Four) (S : Set Space3) (f : Space3 → ℝ),
      z ∈ W ∧ z ∉ U ∧ IsOpen S ∧ z.2 ∈ S ∧ ContDiffOn ℝ n f S ∧ f z.2 = z.1 ∧
      ∀ x ∈ S, (f x,x) ∈ W ∩ closure U ∧
        ∀ v : Space3, v ≠ 0 →
          0 < metricPair (g (f x,x)) (fderiv ℝ f x v,v) (fderiv ℝ f x v,v) := by
  obtain ⟨z,S,f,hzW,hzOut,_,_,hS,hzS,hf,hzEq,hGraph⟩ :=
    exists_spacelike_restart_level_of_positive_smooth hU hK hKW hW hn hτ.continuousOn
      (hτ.mono inter_subset_left) hVertical hSpacelike hTrap hpW hpU hpτ
  exact ⟨z,S,f,hzW,hzOut,hS,hzS,hf,hzEq,hGraph⟩

end QG.Scalar.Geometry
