import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.ScalarModel.NullFace

/-! Signed optical rays with a variable radius at the equator. -/

noncomputable section

open Filter Set Metric
open QG.ScalarModel.Null (Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Incoming rays depend smoothly and monotonically on their equatorial radius near the centre. -/
theorem stationOpticalFlow {θ : Param} {O : Set (Param × ℝ × ℝ)}
    (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O) {v : Param × ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) (hp : 0 < v (θ,0,0)) :
    ∃ ε > (0:ℝ), ∃ R : Param × ℝ × ℝ → ℝ,
      let I := Ioo (-ε) ε
      let U := ball θ ε ×ˢ I ×ˢ I
      ContDiffOn ℝ ∞ R U ∧
      (∀ p ∈ U, R (p.1,p.2.1,0) = p.2.1 ∧ (p.1,p.2.2,R p) ∈ O ∧
        0 < v (p.1,p.2.2,R p) ∧
        HasDerivAt (fun s => R (p.1,p.2.1,s)) (-v (p.1,p.2.2,R p)) p.2.2 ∧
        0 < deriv (fun s => R (p.1,s,p.2.2)) p.2.1) := by
  let V := O ∩ v ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := hv.continuousOn.isOpen_inter_preimage ho isOpen_Ioi
  -- The flow starts at zero displacement from its initial radius.
  let read (p : (Param × ℝ) × ℝ × ℝ) : Param × ℝ × ℝ :=
    (p.1.1,-p.2.1,p.1.2+p.2.2)
  have hRead : ContDiff ℝ ∞ read := by dsimp [read]; fun_prop
  have hStart : ((θ,(0 : ℝ)),0,0) ∈ read ⁻¹' V := by
    change (θ,-(0 : ℝ),0+0) ∈ V
    simpa only [neg_zero, zero_add] using (show (θ,0,0) ∈ V from ⟨h₀,hp⟩)
  have hSpeed : ContDiffOn ℝ ∞ (fun a => -v (read a)) (read ⁻¹' V) :=
    (hv.comp hRead.contDiffOn (fun _ ha => ha.1)).neg
  obtain ⟨δ,hδ,ρ,hρ,hInit,hODE⟩ := QG.Scalar.Laboratory.seedIncoming_signedFamily
    (hV.preimage hRead.continuous) hSpeed hStart
  let I := Ioo (-δ) δ
  let B := ball θ δ ×ˢ I ×ˢ I
  have hB : IsOpen B := isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hZero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hBase : (θ,0,0) ∈ B := ⟨mem_ball_self hδ,hZero,hZero⟩
  let arg (p : Param × ℝ × ℝ) : ((Param × ℝ) × ℝ) × ℝ := (((p.1,p.2.1),0),p.2.2)
  have hArg : ContDiff ℝ ∞ arg := by dsimp [arg]; fun_prop
  have hArgMem (p : Param × ℝ × ℝ) (h : p ∈ B) :
      arg p ∈ (ball (θ,0) δ ×ˢ I) ×ˢ I := by
    refine ⟨⟨?_,hZero⟩,h.2.2⟩
    change (p.1,p.2.1) ∈ ball (θ,0) δ
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.mp h.1,by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr h.2.1⟩
  let R (p : Param × ℝ × ℝ) := p.2.1 + ρ (arg p)
  have hR : ContDiffOn ℝ ∞ R B :=
    contDiffOn_snd.fst.add (hρ.comp hArg.contDiffOn hArgMem)
  have hEquator (p : Param × ℝ × ℝ) (h : p ∈ B) : R (p.1,p.2.1,0) = p.2.1 := by
    change p.2.1 + ρ (((p.1,p.2.1),0),0) = p.2.1
    rw [hInit _ (hArgMem p h).1, add_zero]
  have hLaw (p : Param × ℝ × ℝ) (h : p ∈ B) :
      (p.1,p.2.2,R p) ∈ V ∧
        HasDerivAt (fun s => R (p.1,p.2.1,s)) (-v (p.1,p.2.2,R p)) p.2.2 := by
    have hArg' := hArgMem p h
    have hSol := hODE _ hArg'.1 p.2.2 hArg'.2
    have hState : read ((p.1,p.2.1),0-p.2.2,ρ (arg p)) = (p.1,p.2.2,R p) := by
      simp only [read, R, zero_sub, neg_neg]
    change read ((p.1,p.2.1),0-p.2.2,ρ (arg p)) ∈ V ∧
      HasDerivAt (fun s => ρ (((p.1,p.2.1),0),s))
        (-v (read ((p.1,p.2.1),0-p.2.2,ρ (arg p)))) p.2.2 at hSol
    rw [hState] at hSol
    exact ⟨hSol.1,hSol.2.const_add p.2.1⟩
  let L (p : Param × ℝ × ℝ) := fderiv ℝ R p (0,(1,0))
  have hSlope (p : Param × ℝ × ℝ) (h : p ∈ B) :
      HasDerivAt (fun s => R (p.1,s,p.2.2)) (L p) p.2.1 := by
    have hLine : HasDerivAt (fun s : ℝ => (p.1,s,p.2.2)) (0,(1,0)) p.2.1 :=
      (hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id' p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
    exact ((hR.contDiffAt (hB.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq p.2.1 hLine rfl
  have hL₀ : L (θ,0,0) = 1 := by
    have hIdentity : HasDerivAt (fun s => R (θ,s,0)) 1 0 :=
      (hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hZero] with s hs
        exact hEquator (θ,s,0) ⟨mem_ball_self hδ,hs,hZero⟩)
    exact (hSlope (θ,0,0) hBase).unique hIdentity
  have hL : ContinuousOn L B :=
    (hR.fderiv_of_isOpen hB (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const
  let W := B ∩ L ⁻¹' Ioi (0 : ℝ)
  have hW : IsOpen W := hL.isOpen_inter_preimage hB isOpen_Ioi
  have hW₀ : (θ,0,0) ∈ W := ⟨hBase,by change 0 < L (θ,0,0); rw [hL₀]; exact zero_lt_one⟩
  obtain ⟨ε,hε,hSmall⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hW₀)
  let U := ball θ ε ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε
  have hBox : U ⊆ W := by
    intro p h
    apply hSmall
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨mem_ball.mp h.1,?_⟩
    change dist p.2 ((0 : ℝ),(0 : ℝ)) < ε
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr h.2.1,
      by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr h.2.2⟩
  refine ⟨ε,hε,R,hR.mono (hBox.trans inter_subset_left),fun p h => ?_⟩
  have hP := hBox h
  have hF := hLaw p hP.1
  exact ⟨hEquator p hP.1,hF.1.1,hF.1.2,hF.2,(hSlope p hP.1).deriv.symm ▸ hP.2⟩

end QG.Scalar.Measurements.Stations
