import QG.Scalar.Geometry.Spacetime.ExponentialChart
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Lorentzian Gauss identity for a supplied smooth affine-geodesic
variation. Joint regularity of the local spray flow is a separate input. -/

noncomputable section
open Set Filter Matrix
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Fields Gauge

set_option maxHeartbeats 800000

private theorem connectionAlong_comm {g : Metric4} {p : Four}
    (hg : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (v w : Four) :
    connectionAlong g p v w = connectionAlong g p w v := by
  have hTorsion (a i j : Index) : connection g p a i j = connection g p a j i := by
    have he : (fun x => g x i j) =ᶠ[𝓝 p] fun x => g x j i := hg.mono fun x hx => hx.apply j i
    have hD (b : Index) : d4 (fun x => g x i j) b p = d4 (fun x => g x j i) b p :=
      congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 b)) (he.fderiv_eq (𝕜 := ℝ))
    simp only [connection,hD,add_comm]
  rw [← unit_expansion (connectionAlong g p v w), ← unit_expansion (connectionAlong g p w v)]
  apply Finset.sum_congr rfl
  intro i _
  rw [connectionAlong_entries,connectionAlong_entries,Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [hTorsion i k j]
    ring

private theorem metricPair_comm {g : Tensor} (hg : g.IsSymm) (v w : Four) :
    metricPair g v w = metricPair g w v := by
  unfold metricPair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg.apply j i]; ring

/-- Mixed partials of a smooth family commute on the open parameter set.
The time derivative of its positional variation is its velocity variation. -/
theorem hasDerivAt_positionVariation {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {X V : ℝ × ℝ → Four} (hX : ContDiffOn ℝ 2 X (I ×ˢ J))
    (hV : ∀ s ∈ I, ∀ t ∈ J, HasDerivAt (fun t' => X (s,t')) (V (s,t)) t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ J) :
    HasDerivAt (fun t' => fderiv ℝ X (s,t') (1,0)) (fderiv ℝ V (s,t) (1,0)) t := by
  have hAt := hX.contDiffAt ((hI.prod hJ).mem_nhds (show (s,t) ∈ I ×ˢ J from ⟨hs,ht⟩))
  have hDX : DifferentiableAt ℝ (fderiv ℝ X) (s,t) :=
    (hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hTime : HasDerivAt (fun t' : ℝ => (s,t')) ((0,1) : ℝ × ℝ) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hE : V =ᶠ[𝓝 (s,t)] fun z => fderiv ℝ X z (0,1) := by
    filter_upwards [(hI.prod hJ).mem_nhds (show (s,t) ∈ I ×ˢ J from ⟨hs,ht⟩)] with z hz
    have hAt' := hX.contDiffAt ((hI.prod hJ).mem_nhds hz)
    have hDiff := hAt'.differentiableAt (by norm_num)
    have hLine : HasDerivAt (fun t' : ℝ => (z.1,t')) ((0,1) : ℝ × ℝ) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hV z.1 hz.1 z.2 hz.2).unique (hDiff.hasFDerivAt.comp_hasDerivAt z.2 hLine)
  have hComp' := ((ContinuousLinearMap.apply ℝ Four ((0,1) : ℝ × ℝ)).hasFDerivAt
    (x := fderiv ℝ X (s,t))).comp (s,t) hDX.hasFDerivAt
  have hMixed : fderiv ℝ V (s,t) (1,0) = fderiv ℝ (fderiv ℝ X) (s,t) (0,1) (1,0) := by
    rw [hE.fderiv_eq]
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ Four ((0,1) : ℝ × ℝ)) ∘ fderiv ℝ X) (s,t)
      (1,0) = _
    rw [hComp'.fderiv]
    exact hAt.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)
  have h := (hDX.hasFDerivAt.comp_hasDerivAt t hTime).clm_apply
    (hasDerivAt_const t ((1,0) : ℝ × ℝ))
  simpa only [hMixed, Function.comp_def, smul_zero, map_zero, add_zero] using h

/-- Gauss's first variation along a smooth family of affinely parameterized
geodesics based at one point. The parameter interval is open and connected,
contains zero, and the identity holds at every time in it. -/
theorem geodesic_gauss_variation {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hSym : ∀ x ∈ U, (g x)ᵀ = g x) (hDet : ∀ x ∈ U, IsUnit (g x).det)
    (hG : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun q => g q i j) x)
    {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J) (hConn : IsPreconnected J)
    (hI0 : (0 : ℝ) ∈ I) (hJ0 : (0 : ℝ) ∈ J) {Z : ℝ × ℝ → Four × Four}
    (hZ : ContDiffOn ℝ 2 Z (I ×ˢ J))
    (hIn : ∀ s ∈ I, ∀ t ∈ J, (Z (s,t)).1 ∈ U)
    (hGeod : ∀ s ∈ I, ∀ t ∈ J, HasDerivAt (fun t' => Z (s,t')) (geodesicSpray g (Z (s,t))) t)
    {p v w : Four} (hInit : ∀ s ∈ I, Z (s,0) = (p,v + s • w))
    {t : ℝ} (ht : t ∈ J) :
    metricPair (g (Z (0,t)).1) (Z (0,t)).2 (deriv (fun s => (Z (s,t)).1) 0) =
      t * metricPair (g p) v w := by
  let X (z : ℝ × ℝ) := (Z z).1
  let V (z : ℝ × ℝ) := (Z z).2
  let Y (t : ℝ) := fderiv ℝ X (0,t) (1,0)
  let D (t : ℝ) := fderiv ℝ V (0,t) (1,0)
  have hX : ContDiffOn ℝ 2 X (I ×ˢ J) := hZ.fst
  have hV : ContDiffOn ℝ 2 V (I ×ˢ J) := hZ.snd
  have hXtime {s u : ℝ} (hs : s ∈ I) (hu : u ∈ J) :
      HasDerivAt (fun a => X (s,a)) (V (s,u)) u := (hGeod s hs u hu).fst
  have hXvar (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun s => X (s,u)) (Y u) 0 := by
    have hAt := hX.contDiffAt ((hI.prod hJ).mem_nhds (show ((0 : ℝ),u) ∈ I ×ˢ J from ⟨hI0,hu⟩))
    exact (hAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))
  have hVvar (u : ℝ) (hu : u ∈ J) : HasDerivAt (fun s => V (s,u)) (D u) 0 := by
    have hAt := hV.contDiffAt ((hI.prod hJ).mem_nhds (show ((0 : ℝ),u) ∈ I ×ˢ J from ⟨hI0,hu⟩))
    exact (hAt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) u))
  have hY0 : Y 0 = 0 := (hXvar 0 hJ0).unique ((hasDerivAt_const 0 p).congr_of_eventuallyEq
    (Filter.mem_of_superset (hI.mem_nhds hI0) fun s hs => congrArg Prod.fst (hInit s hs)))
  have hZero : Z (0,0) = (p,v) := by simpa using hInit 0 hI0
  have hp : p ∈ U := by simpa only [hZero] using hIn 0 hI0 0 hJ0
  have hsG (q : Four) (hq : q ∈ U) : (g q).IsSymm := hSym q hq
  let E (s u : ℝ) := metricPair (g (X (s,u))) (V (s,u)) (V (s,u))
  have hE (s : ℝ) (hs : s ∈ I) (u : ℝ) (hu : u ∈ J) : HasDerivAt (E s) 0 u :=
    geodesicSpray_metric_derivative_zero hU hSym (hIn s hs u hu) (hDet _ (hIn s hs u hu))
      (hG _ (hIn s hs u hu)) (hGeod s hs u hu)
  have hEnergy (u : ℝ) (hu : u ∈ J) : (fun s => E s u) =ᶠ[𝓝 0]
      fun s => metricPair (g p) (v + s • w) (v + s • w) := by
    filter_upwards [hI.mem_nhds hI0] with s hs
    have he := hJ.is_const_of_deriv_eq_zero hConn
      (fun u hu => (hE s hs u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hE s hs u hu).deriv) hu hJ0
    exact he.trans (by simp only [E,X,V,hInit s hs])
  let C := metricPair (g p) v w
  have hAff : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa only [id_eq,one_smul,zero_add] using
      (hasDerivAt_const (0 : ℝ) v).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
  have hInitD : HasDerivAt (fun s : ℝ => metricPair (g p) (v+s • w) (v+s • w)) (C+C) 0 := by
    have he := hasDerivAt_metricPair_covariant hU hSym hp (hDet p hp) (hG p hp)
      (hasDerivAt_const 0 p) hAff hAff
    have hΓ : connectionAlong g p (0 : Four) v = 0 := by
      have hAt0 : at4 (0 : Four) = 0 := funext (Fin.cases rfl fun _ => rfl)
      have hγ : gammaAlong g p 0 = 0 := by simp [gammaAlong,hAt0]
      simp [connectionAlong,hγ]
    simpa only [zero_smul,add_zero,hΓ,metricPair_comm (hsG p hp) w v,C] using he
  let M (u : ℝ) := metricPair (g (X (0,u))) (V (0,u)) (Y u)
  have hM (u : ℝ) (hu : u ∈ J) : HasDerivAt M C u := by
    have hx := hIn 0 hI0 u hu
    have hSwap := connectionAlong_comm (Filter.mem_of_superset (hU.mem_nhds hx) fun q hq => hsG q hq)
      (Y u) (V (0,u))
    let a := D u + connectionAlong g (X (0,u)) (Y u) (V (0,u))
    have hEnergyD := hasDerivAt_metricPair_covariant hU hSym hx (hDet _ hx) (hG _ hx)
      (hXvar u hu) (hVvar u hu) (hVvar u hu)
    have hConst : metricPair (g (X (0,u))) (V (0,u)) a = C := by
      have h := hEnergyD.unique (hInitD.congr_of_eventuallyEq (hEnergy u hu))
      change metricPair (g (X (0,u))) a (V (0,u)) +
        metricPair (g (X (0,u))) (V (0,u)) a = C+C at h
      rw [metricPair_comm (hsG _ hx) a (V (0,u))] at h
      linarith only [h]
    have hVar := hasDerivAt_positionVariation hI hJ hX (fun s hs t ht => hXtime hs ht) hI0 hu
    have hVel := (hGeod 0 hI0 u hu).snd
    have he := hasDerivAt_metricPair_covariant hU hSym hx (hDet _ hx) (hG _ hx)
      (hXtime hI0 hu) hVel hVar
    have hΓ : metricPair (g (X (0,u))) 0 (Y u) = 0 := by
      simp [metricPair, show at4 (0 : Four) = 0 from funext (Fin.cases rfl fun _ => rfl)]
    change HasDerivAt M (metricPair (g (X (0,u)))
      (-connectionAlong g (X (0,u)) (V (0,u)) (V (0,u)) +
        connectionAlong g (X (0,u)) (V (0,u)) (V (0,u))) (Y u) +
      metricPair (g (X (0,u))) (V (0,u))
        (D u + connectionAlong g (X (0,u)) (V (0,u)) (Y u))) u at he
    rw [neg_add_cancel,hΓ,zero_add,← hSwap] at he
    exact hConst ▸ he
  have hM0 : M 0 = 0 := by
    simp [M,hY0,metricPair, show at4 (0 : Four) = 0 from funext (Fin.cases rfl fun _ => rfl)]
  let L (a : ℝ) := a*C
  have hL (u : ℝ) : HasDerivAt L C u := by
    simpa only [L,id_eq,one_mul] using (hasDerivAt_id u).mul_const C
  have hEqual := hJ.eqOn_of_deriv_eq hConn
    (fun u hu => (hM u hu).differentiableAt.differentiableWithinAt)
    (fun u _ => (hL u).differentiableAt.differentiableWithinAt)
    (fun u hu => (hM u hu).deriv.trans (hL u).deriv.symm) hJ0 (by simp [hM0,L]) ht
  simpa only [M,X,V,Y,L,C,(hXvar t ht).deriv] using hEqual

/-- For a smooth geodesic flow from one base point, the derivative of its
endpoint map has Gauss's radial pairing, and the radial velocity retains
its initial metric norm. -/
theorem geodesic_endpoint_gauss {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hSym : ∀ x ∈ U, (g x)ᵀ = g x) (hDet : ∀ x ∈ U, IsUnit (g x).det)
    (hG : ∀ x ∈ U, ∀ i j, DifferentiableAt ℝ (fun q => g q i j) x)
    {V : Set Four} {J : Set ℝ} (hV : IsOpen V) (hJ : IsOpen J) (hConn : IsPreconnected J)
    (hJ0 : (0 : ℝ) ∈ J) {Z : Four × ℝ → Four × Four}
    (hZ : ContDiffOn ℝ 2 Z (V ×ˢ J))
    (hIn : ∀ v ∈ V, ∀ t ∈ J, (Z (v,t)).1 ∈ U)
    (hGeod : ∀ v ∈ V, ∀ t ∈ J, HasDerivAt (fun t' => Z (v,t')) (geodesicSpray g (Z (v,t))) t)
    {p : Four} (hInit : ∀ v ∈ V, Z (v,0) = (p,v))
    {v : Four} (hv : v ∈ V) {t : ℝ} (ht : t ∈ J) :
    let E := fun w : Four => (Z (w,t)).1
    let u := (Z (v,t)).2
    metricPair (g (E v)) u u = metricPair (g p) v v ∧
      ∀ w : Four, metricPair (g (E v)) u (fderiv ℝ E v w) = t * metricPair (g p) v w := by
  intro E u
  let energy (s : ℝ) := metricPair (g (Z (v,s)).1) (Z (v,s)).2 (Z (v,s)).2
  have hEnergy (s : ℝ) (hs : s ∈ J) : HasDerivAt energy 0 s :=
    geodesicSpray_metric_derivative_zero hU hSym (hIn v hv s hs) (hDet _ (hIn v hv s hs))
      (hG _ (hIn v hv s hs)) (hGeod v hv s hs)
  have hFixed := hJ.is_const_of_deriv_eq_zero hConn
    (fun s hs => (hEnergy s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hEnergy s hs).deriv) ht hJ0
  refine ⟨by simpa only [energy,hInit v hv] using hFixed,fun w => ?_⟩
  let a (s : ℝ) := v + s • w
  let I := a ⁻¹' V
  have hA : ContDiff ℝ 2 a := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hI : IsOpen I := hV.preimage hA.continuous
  have hZero : a 0 = v := by simp [a]
  have hI0 : (0 : ℝ) ∈ I := by
    change a 0 ∈ V
    rwa [hZero]
  let Q (z : ℝ × ℝ) := Z (a z.1,z.2)
  have hQ : ContDiffOn ℝ 2 Q (I ×ˢ J) :=
    hZ.comp ((hA.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ hz => ⟨hz.1,hz.2⟩
  have h := geodesic_gauss_variation hU hSym hDet hG hI hJ hConn hI0 hJ0 hQ
    (fun s hs t ht => hIn (a s) hs t ht) (fun s hs t ht => hGeod (a s) hs t ht)
    (fun s hs => hInit (a s) hs) ht
  have hE : ContDiffOn ℝ 2 E V := hZ.fst.comp
    (contDiff_id.prodMk (contDiff_const (c := t))).contDiffOn fun q hq => ⟨hq,ht⟩
  have hAff : HasDerivAt a w 0 := by
    simpa only [a,id_eq,one_smul,zero_add] using
      (hasDerivAt_const (0 : ℝ) v).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const w)
  have hd := ((hE.contDiffAt (hV.mem_nhds hv)).differentiableAt (by norm_num)).hasFDerivAt
  have hd' : HasFDerivAt E (fderiv ℝ E v) (a 0) := by rwa [hZero]
  have hVar : HasDerivAt (fun s => (Q (s,t)).1) (fderiv ℝ E v w) 0 :=
    hd'.comp_hasDerivAt 0 hAff
  have hEq : Q (0,t) = Z (v,t) := by simp only [Q,hZero]
  rw [hEq,hVar.deriv] at h
  exact h

end QG.Scalar.Geometry
