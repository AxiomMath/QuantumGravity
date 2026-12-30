import QG.Scalar.Measurements.Stations.Optics.StationLowRank
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {τ a b : ℝ}

open MeasureTheory
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

theorem flight_frame_ward_optical_radius (D : StationLowDomain e χ τ a) (b : ℝ) :
    let U := D.O ×ˢ stationOpticalSquare D.ε
    let r := fun p : Param × QuotientPoint => (D.bondi p.1 b p.2).2
    ContDiffOn ℝ ∞ r U ∧
    (∀ p ∈ U, fderiv ℝ (fun q => r (p.1,q)) p.2 (1,-1) < 0) ∧
    ∃ d : Param × QuotientPoint → ℝ, ContDiffOn ℝ ∞ d U ∧
      ∀ p ∈ U, r p = p.2.2 * d p ∧ (0 ≤ p.2.2 → 0 < d p) := by
  intro U r
  let I := stationOpticalInterval D.ε
  have hI : IsOpen I := isOpen_Ioo
  have hZero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr D.patch.width, D.patch.width⟩
  have hSquare : IsOpen (stationOpticalSquare D.ε) := hI.prod hI
  have hRadius (θ : Param) (hθ : θ ∈ D.O) :
      (fun q => r (θ,q)) = stationOpticalRadius e (seedLabel c χ θ) (fun q => D.F (θ,q)) := by
    obtain ⟨_, _, _, hR⟩ := D.slice θ hθ
    exact funext fun q => (hR q).symm
  have hSmooth : ContDiffOn ℝ ∞ r U := by
    refine ((D.patch.conformal.pow 2).mul D.patch.smooth.snd).congr ?_
    intro p hp
    exact congrFun (hRadius p.1 hp.1) p.2
  have hGeometry (θ : Param) (hθ : θ ∈ D.O) :
      (∀ q ∈ stationOpticalSquare D.ε, fderiv ℝ (fun q => r (θ,q)) q (1,-1) < 0) ∧
      (∀ t ∈ I, r (θ,(t,0)) = 0) ∧
      (∀ q ∈ stationOpticalSquare D.ε, 0 < q.2 → 0 < r (θ,q)) := by
    obtain ⟨A, _, _, _⟩ := D.slice θ hθ
    let F (q : QuotientPoint) := D.F (θ,q)
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      have hAt := (A.smooth.contDiffAt (hSquare.mem_nhds hq)).differentiableAt (by simp)
      obtain ⟨_, hPsi, _, hSlope⟩ := A.slope (F q) (A.image q hq)
      have hJets := A.jets q hq
      rw [hRadius θ hθ]
      exact stationOpticalIncreasing hAt hPsi hSlope ⟨hJets.2.1, hJets.2.2.2⟩
    · intro t ht
      have hMem : (t,0) ∈ stationOpticalSquare D.ε := ⟨ht, hZero⟩
      have hReflect := congrArg Prod.snd (A.reflect (t,0) hMem)
      change (F (t,-(0 : ℝ))).2 = -(F (t,0)).2 at hReflect
      rw [neg_zero] at hReflect
      have hFzero : (F (t,0)).2 = 0 := by linarith only [hReflect]
      rw [show r (θ,(t,0)) = stationOpticalRadius e (seedLabel c χ θ) F (t,0) from
        congrFun (hRadius θ hθ) (t,0)]
      simp only [stationOpticalRadius, hFzero, mul_zero]
    · intro q hq hPos
      rw [show r (θ,q) = stationOpticalRadius e (seedLabel c χ θ) F q from
        congrFun (hRadius θ hθ) q]
      exact mul_pos (pow_pos (A.pos (F q) (A.image q hq)).1 2) (A.radius q hq hPos)
  have hIncoming (p : Param × QuotientPoint) (hp : p ∈ U) :
      fderiv ℝ (fun q => r (p.1,q)) p.2 (1,-1) < 0 :=
    (hGeometry p.1 hp.1).1 p.2 hp.2
  let O := D.O ×ˢ I
  let restore (p : (Param × ℝ) × ℝ) : Param × QuotientPoint :=
    (p.1.1,(p.1.2,p.2))
  let reorder (p : Param × QuotientPoint) : (Param × ℝ) × ℝ :=
    ((p.1,p.2.1),p.2.2)
  let L := r ∘ restore
  let K := seedFibreMean (seedFibreDerivative L)
  let d := K ∘ reorder
  have hO : IsOpen O := D.patch.opened.prod hI
  have hRestore : ContDiff ℝ ∞ restore := by unfold restore; fun_prop
  have hReorder : ContDiff ℝ ∞ reorder := by unfold reorder; fun_prop
  have hL : ContDiffOn ℝ ∞ L (O ×ˢ I) :=
    hSmooth.comp hRestore.contDiffOn (fun _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩)
  have hK : ContDiffOn ℝ ∞ K (O ×ˢ I) :=
    seedFibreMean_smooth hO hI (convex_Ioo _ _) hZero (seedFibreDerivative_smooth hO hI hL)
  have hAxisPositive (θ : Param) (hθ : θ ∈ D.O) (t : ℝ) (ht : t ∈ I) :
      0 < d (θ,(t,0)) := by
    let q : QuotientPoint := (t,0)
    let R (q : QuotientPoint) := r (θ,q)
    have hMem : q ∈ stationOpticalSquare D.ε := ⟨ht,hZero⟩
    have hR : ContDiffOn ℝ ∞ R (stationOpticalSquare D.ε) :=
      hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hp => ⟨hθ,hp⟩)
    have hAt := (hR.contDiffAt (hSquare.mem_nhds hMem)).differentiableAt (by simp)
    have hTime : fderiv ℝ R q (1,0) = 0 := by
      have hDeriv : HasDerivAt (fun s => r (θ,(s,0))) (fderiv ℝ R q (1,0)) t :=
        hAt.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,(0 : ℝ))) t
          ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
      have hEq : (fun s => r (θ,(s,0))) =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [hI.mem_nhds ht] with s hs
        exact (hGeometry θ hθ).2.1 s hs
      exact hDeriv.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEq)
    have hRadial : 0 < fderiv ℝ R q (0,1) := by
      have hNeg : fderiv ℝ R q (1,-1) < 0 := (hGeometry θ hθ).1 q hMem
      have hDir : ((1,-1) : QuotientPoint) = (1,0) - (0,1) := by
        apply Prod.ext <;> norm_num
      rw [hDir, map_sub, hTime, zero_sub] at hNeg
      exact neg_lt_zero.mp hNeg
    have hAtFibre := (hL.contDiffAt ((hO.prod hI).mem_nhds
      (show ((θ,t),0) ∈ O ×ˢ I from ⟨⟨hθ,ht⟩,hZero⟩))).differentiableAt (by simp)
    have hFibre : seedFibreDerivative L ((θ,t),0) = fderiv ℝ R q (0,1) := by
      have hLeft : HasDerivAt (fun s => L ((θ,t),s)) (seedFibreDerivative L ((θ,t),0)) 0 :=
        hAtFibre.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((θ,t),s)) 0
          ((hasDerivAt_const 0 (θ,t)).prodMk (hasDerivAt_id' 0))
      have hRight : HasDerivAt (fun s => R (t,s)) (fderiv ℝ R q (0,1)) 0 :=
        hAt.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t,s)) 0
          ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id' 0))
      exact hLeft.unique hRight
    have hMean : d (θ,(t,0)) = seedFibreDerivative L ((θ,t),0) := by
      change (∫ s in (0 : ℝ)..1, seedFibreDerivative L ((θ,t),s*0)) = _
      simp
    rw [hMean, hFibre]
    exact hRadial
  refine ⟨hSmooth, hIncoming, d,
    hK.comp hReorder.contDiffOn (fun _ hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩), ?_⟩
  intro p hp
  have hFactor : r p = p.2.2 * d p := by
    have h := seedFibreTaylor_one hO hI (convex_Ioo _ _) hZero hL
      (p := (p.1,p.2.1)) ⟨hp.1,hp.2.1⟩ hp.2.2
    change r p = r (p.1,(p.2.1,0)) + p.2.2 * d p at h
    simpa only [(hGeometry p.1 hp.1).2.1 p.2.1 hp.2.1, zero_add] using h
  refine ⟨hFactor, fun hr => ?_⟩
  rcases eq_or_lt_of_le hr with hAxis | hPos
  · rcases p with ⟨θ,t,s⟩
    change 0 = s at hAxis
    subst s
    exact hAxisPositive θ hp.1 t hp.2.1
  · exact pos_of_mul_pos_right (hFactor ▸ (hGeometry p.1 hp.1).2.2 p.2 hp.2 hPos) hPos.le

end QG.Scalar.Fields
