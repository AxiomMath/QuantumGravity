import QG.Scalar.Geometry.Spacetime.NormalGaussVariation
import QG.Scalar.Geometry.Spacetime.ConnectedODEUniqueness

/-! Joint initial-state derivatives of the geodesic endpoint at rest,
conditional on a smooth local spray flow. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Scalar.Fields Gauge

set_option maxHeartbeats 1000000

/-- In a local flow of the geodesic spray, the zero-velocity solutions
stay fixed throughout the connected parameter interval. -/
theorem geodesic_flow_at_rest_eq {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hG : ∀ i j, ContDiffOn ℝ 2 (fun q => g q i j) U) (hDet : ∀ q ∈ U, (g q).det ≠ 0)
    {J : Set ℝ} (hJ : IsOpen J) (hConn : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J)
    {p : Four} (hp : p ∈ U) {Φ : ℝ → Four × Four}
    (hInit : Φ 0 = (p,0)) (hGeod : ∀ t ∈ J, HasDerivAt Φ (geodesicSpray g (Φ t)) t) :
    ∀ t ∈ J, Φ t = (p,0) := by
  have hAt : ContDiffAt ℝ 1 (geodesicSpray g) (p,0) :=
    (geodesicSpray_contDiffOn hU hG hDet).contDiffAt
      ((hU.prod isOpen_univ).mem_nhds (show (p,(0 : Four)) ∈ U ×ˢ univ from ⟨hp,mem_univ _⟩))
  exact ode_eqOn_of_preconnected hConn
    (fun t ht => Filter.mem_of_superset (hJ.mem_nhds ht) hGeod)
    (fun _ _ => Eventually.of_forall fun t => by
      simpa only [geodesicSpray_zero_velocity] using hasDerivAt_const t (p,(0 : Four)))
    (fun _ _ he => he.symm ▸ hAt) hJ0 hInit

/-- The joint derivative of the positional endpoint at zero velocity is
initial displacement plus elapsed parameter times initial velocity. -/
theorem geodesic_position_at_rest_fderiv {U : Set Four} (hU : IsOpen U) {g : Metric4}
    (hG : ∀ i j, ContDiffOn ℝ 2 (fun q => g q i j) U) (hDet : ∀ q ∈ U, (g q).det ≠ 0)
    {S : Set (Four × Four)} {J : Set ℝ} (hS : IsOpen S) (hJ : IsOpen J)
    (hConn : IsPreconnected J) (hJ0 : (0 : ℝ) ∈ J)
    {p : Four} (hp : p ∈ U) (hpS : (p,(0 : Four)) ∈ S)
    {Φ : (Four × Four) × ℝ → Four × Four}
    (hΦ : ContDiffOn ℝ 2 Φ (S ×ˢ J)) (hInit : ∀ z ∈ S, Φ (z,0) = z)
    (hGeod : ∀ z ∈ S, ∀ t ∈ J, HasDerivAt (fun t' => Φ (z,t')) (geodesicSpray g (Φ (z,t))) t)
    {T : ℝ} (hTJ : T ∈ J) (u w : Four) :
    fderiv ℝ (fun z : Four × Four => (Φ (z,T)).1) (p,0) (u,w) = u+T • w := by
  let b (s : ℝ) := (p,(0 : Four)) + s • (u,w)
  let I := b ⁻¹' S
  have hb : ContDiff ℝ 2 b := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hI : IsOpen I := hS.preimage hb.continuous
  have hb0 : b 0 = (p,0) := by simp [b]
  have hI0 : (0 : ℝ) ∈ I := by change b 0 ∈ S; rwa [hb0]
  let Z (z : ℝ × ℝ) := Φ (b z.1,z.2)
  let X (z : ℝ × ℝ) := (Z z).1
  let V (z : ℝ × ℝ) := (Z z).2
  let Acc (z : ℝ × ℝ) := (geodesicSpray g (Z z)).2
  let Xvar (t : ℝ) := fderiv ℝ X (0,t) (1,0)
  let Vvar (t : ℝ) := fderiv ℝ V (0,t) (1,0)
  have hZ : ContDiffOn ℝ 2 Z (I ×ˢ J) := hΦ.comp
    ((hb.comp contDiff_fst).prodMk contDiff_snd).contDiffOn (fun _ hz => ⟨hz.1,hz.2⟩)
  have hRest (t : ℝ) (ht : t ∈ J) : Z (0,t) = (p,0) := by
    simpa only [Z,hb0] using geodesic_flow_at_rest_eq hU hG hDet hJ hConn hJ0 hp
      (hInit (p,0) hpS) (hGeod (p,0) hpS) t ht
  have hDer (t : ℝ) (ht : t ∈ J) : HasDerivAt Xvar (Vvar t) t :=
    hasDerivAt_positionVariation hI hJ hZ.fst (V := V)
      (fun s hs t ht => (ContinuousLinearMap.fst ℝ Four Four).hasFDerivAt.comp_hasDerivAt t (hGeod (b s) hs t ht)) hI0 ht
  have hDerV (t : ℝ) (ht : t ∈ J) : HasDerivAt Vvar 0 t := by
    have hv := hasDerivAt_positionVariation hI hJ hZ.snd
      (V := Acc) (fun s hs t ht => (ContinuousLinearMap.snd ℝ Four Four).hasFDerivAt.comp_hasDerivAt t (hGeod (b s) hs t ht)) hI0 ht
    have hZA := (hZ.contDiffAt ((hI.prod hJ).mem_nhds
      (show ((0 : ℝ),t) ∈ I ×ˢ J from ⟨hI0,ht⟩))).differentiableAt (by norm_num)
    have ha := (geodesicSpray_acceleration_hasStrictFDerivAt_zero hU hp hG hDet).hasFDerivAt
    have ha' : HasFDerivAt (fun z => (geodesicSpray g z).2) (0 : Four × Four →L[ℝ] Four) (Z (0,t)) := by
      rw [hRest t ht]
      exact ha
    have hz := ha'.comp (0,t) hZA.hasFDerivAt
    change HasFDerivAt Acc _ (0,t) at hz
    rw [ContinuousLinearMap.zero_comp] at hz
    rw [hz.fderiv] at hv
    exact hv
  have hLine (t : ℝ) : HasDerivAt (fun s : ℝ => (s,t)) ((1,0) : ℝ × ℝ) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t)
  have hVarX (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun s : ℝ => X (s,t)) (Xvar t) 0 := by
    have hD := (hZ.contDiffAt ((hI.prod hJ).mem_nhds
      (show ((0 : ℝ),t) ∈ I ×ˢ J from ⟨hI0,ht⟩))).differentiableAt (by norm_num)
    exact hD.fst.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hLine t)
  have hVarV (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun s : ℝ => V (s,t)) (Vvar t) 0 := by
    have hD := (hZ.contDiffAt ((hI.prod hJ).mem_nhds
      (show ((0 : ℝ),t) ∈ I ×ˢ J from ⟨hI0,ht⟩))).differentiableAt (by norm_num)
    exact hD.snd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hLine t)
  have hbD : HasDerivAt b (u,w) 0 := by
    simpa only [b,id_eq,one_smul,zero_add] using
      (hasDerivAt_const (0 : ℝ) (p,(0 : Four))).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (u,w))
  have hInitEv : (fun s : ℝ => Z (s,0)) =ᶠ[𝓝 0] b :=
    Filter.mem_of_superset (hI.mem_nhds hI0) fun s hs => hInit (b s) hs
  have hInitD := hbD.congr_of_eventuallyEq hInitEv
  have hX0 : Xvar 0 = u := (hVarX 0 hJ0).unique hInitD.fst
  have hV0 : Vvar 0 = w := (hVarV 0 hJ0).unique hInitD.snd
  have hVel (t : ℝ) (ht : t ∈ J) : Vvar t = w := by
    rw [← hV0]
    exact hJ.is_const_of_deriv_eq_zero hConn
      (fun s hs => (hDerV s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hDerV s hs).deriv) ht hJ0
  let lin (t : ℝ) := u+t • w
  have hLin (t : ℝ) : HasDerivAt lin w t := by
    simpa only [lin,id_eq,one_smul,zero_add] using
      (hasDerivAt_const t u).fun_add ((hasDerivAt_id t).smul_const w)
  have hXEnd := hJ.eqOn_of_deriv_eq hConn
    (fun s hs => (hDer s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hLin s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hDer s hs).deriv,(hLin s).deriv,hVel s hs]) hJ0 (by simp [lin,hX0]) hTJ
  let E (z : Four × Four) := (Φ (z,T)).1
  have hE : ContDiffOn ℝ 2 E S := hΦ.fst.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hz => ⟨hz,hTJ⟩)
  have hED : HasFDerivAt E (fderiv ℝ E (p,0)) (b 0) := by
    rw [hb0]
    exact ((hE.contDiffAt (hS.mem_nhds hpS)).differentiableAt (by norm_num)).hasFDerivAt
  exact ((hED.comp_hasDerivAt 0 hbD).unique (hVarX T hTJ)).trans hXEnd

end QG.Scalar.Geometry
