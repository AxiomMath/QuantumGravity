import QG.Scalar.Measurements.Stations.Optics.StationOpticalFlow
import QG.Scalar.Measurements.Stations.Optics.StationOpticalMeet
import QG.Scalar.Measurements.Stations.Optics.StationOpticalJet

/-! Conformal coordinates from the two signed radial rays through the equator. -/

noncomputable section

open Filter Set Metric QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The parameter is the signed scalar amplitude and shape. The date and
isotropic radius are functions of conformal time and signed radius. -/
structure StationOpticalChart (θ : Param) (O : Set (Param × QuotientPoint))
    (v : Param × QuotientPoint → ℝ) (ε : ℝ)
    (F : Param × QuotientPoint → QuotientPoint) : Prop where
  positive : 0 < ε
  smooth : ContDiffOn ℝ ∞ F (ball θ ε ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
  image : ∀ p ∈ ball θ ε ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, (p.1,F p) ∈ O
  equator : ∀ y ∈ ball θ ε, ∀ x ∈ Ioo (-ε) ε, F (y,0,x) = (0,x)
  reflect : ∀ p ∈ ball θ ε ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
    F (p.1,p.2.1,-p.2.2) = ((F p).1,-(F p).2)
  radius : ∀ p ∈ ball θ ε ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε, 0 < p.2.2 → 0 < (F p).2
  jets : ∀ y ∈ ball θ ε, ∀ p ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
    let f := fun q => F (y,q)
    let A := fderiv ℝ f p (1,1)
    let B := fderiv ℝ f p (1,-1)
    0 < A.1 ∧ 0 < B.1 ∧ A.2 = v (y,(f p).1,-(f p).2)*A.1 ∧ B.2 = -v (y,f p)*B.1

/-- A single neighborhood works for both rays, including reflection at
the centre and the chart jets there. The characteristic radius R is kept
for inverting the incoming family. -/
theorem stationOpticalFamily {θ : Param} {O : Set (Param × QuotientPoint)}
    (ho : IsOpen O) (h₀ : (θ,0,0) ∈ O) {v : Param × QuotientPoint → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) (hp : 0 < v (θ,0,0)) :
    ∃ (ε : ℝ) (F : Param × QuotientPoint → QuotientPoint),
      StationOpticalChart θ O v ε F ∧ ∃ (U : Set (Param × QuotientPoint))
        (R : Param × QuotientPoint → ℝ),
        IsOpen U ∧ (θ,0,0) ∈ U ∧ ContDiffOn ℝ ∞ R U ∧
        (∀ p ∈ U, R (p.1,p.2.1,0) = p.2.1 ∧
          HasDerivAt (fun s => R (p.1,p.2.1,s)) (-v (p.1,p.2.2,R p)) p.2.2) ∧
        ∀ p ∈ ball θ ε ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε,
          R (p.1,p.2.1+p.2.2,(F p).1) = (F p).2 := by
  obtain ⟨δ,hδ,R,hR,hFlow⟩ := stationOpticalFlow ho h₀ hv hp
  let J := Ioo (-δ) δ
  let U := ball θ δ ×ˢ J ×ˢ J
  have hU : IsOpen U := isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)
  have h0 : (θ,0,0) ∈ U := ⟨mem_ball_self hδ,⟨by linarith,hδ⟩,by linarith,hδ⟩
  have hn : deriv (fun s => R (θ,0,s)) 0 < 0 :=
    (hFlow _ h0).2.2.2.1.deriv.trans_lt (neg_lt_zero.mpr (hFlow _ h0).2.2.1)
  obtain ⟨ε,hε,T,hT,hMeet⟩ := stationOpticalMeet hU h0 hR (fun p h => (hFlow p h).1) hn
  let I := Ioo (-ε) ε
  let V := ball θ ε ×ˢ I ×ˢ I
  let a := fun p : Param × QuotientPoint => (p.1,p.2.1+p.2.2,T p)
  let F := fun p => (T p,R (a p))
  have hA : ContDiffOn ℝ ∞ a V :=
    contDiffOn_fst.prodMk ((contDiffOn_snd.fst.add contDiffOn_snd.snd).prodMk hT)
  have hF : ContDiffOn ℝ ∞ F V := hT.prodMk (hR.comp hA (fun _ h => (hMeet _ h).1))
  have hB (p : Param × QuotientPoint) (h : p ∈ V) :
      R (p.1,p.2.1-p.2.2,T p) = -(F p).2 :=
    eq_neg_of_add_eq_zero_right (hMeet p h).2.2.1
  refine ⟨ε,F,⟨hε,hF,fun p h => (hFlow _ (hMeet p h).1).2.1,?_,?_,?_,?_⟩,
    U,R,hU,h0,hR,fun p h => ⟨(hFlow p h).1,(hFlow p h).2.2.2.1⟩,fun _ _ => rfl⟩
  · intro y hy x hx
    have he : (y,0,x) ∈ V := ⟨hy,⟨neg_lt_zero.mpr hε,hε⟩,hx⟩
    have ht : T (y,0,x) = 0 := (hMeet _ he).2.2.2.1
    have hr := (hFlow _ (hMeet _ he).1).1
    simpa only [F,a,ht,Prod.mk.injEq,true_and,zero_add] using hr
  · intro p h
    change F (p.1,p.2.1,-p.2.2) = ((F p).1,-(F p).2)
    simp only [F,a,(hMeet p h).2.2.2.2,← sub_eq_add_neg,Prod.mk.injEq,true_and]
    exact hB p h
  · intro p h hx
    obtain ⟨hl,hr,_⟩ := hMeet p h
    let f := fun r => R (p.1,r,T p)
    have hMono : StrictMonoOn f J := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · exact hR.continuousOn.comp (by fun_prop : Continuous (fun r => (p.1,r,T p))).continuousOn
          (fun _ h => ⟨hl.1,h,hl.2.2⟩)
      intro r h
      exact (hFlow (p.1,r,T p) ⟨hl.1,interior_subset h,hl.2.2⟩).2.2.2.2
    have hLt : R (p.1,p.2.1-p.2.2,T p) < (F p).2 :=
      hMono hr.2.1 hl.2.1 (by dsimp; linarith only [hx])
    rw [hB p h] at hLt
    exact neg_lt_self_iff.mp hLt
  · intro y hy p h
    let f := fun q => F (y,q)
    let g := fun q => R (y,q)
    let w := fun q => v (y,q)
    have he : (y,p) ∈ V := ⟨hy,h⟩
    have hSlice : ContDiff ℝ ∞ (fun q : QuotientPoint => (y,q)) := contDiff_const.prodMk contDiff_id
    have hf : DifferentiableAt ℝ f p :=
      ((hF.contDiffAt ((isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds he)).comp p
        hSlice.contDiffAt).differentiableAt (by simp)
    apply stationOpticalJet (R := g) (v := w) hf
    · filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).eventually_mem h] with q hq
      exact ⟨rfl,hB (y,q) ⟨hy,hq⟩⟩
    intro r hr
    have hAt : (y,r,T (y,p)) ∈ U := by
      rcases mem_insert_iff.mp hr with h'|h'
      · rw [h']
        exact (hMeet _ he).1
      · rw [mem_singleton_iff.mp h']
        exact (hMeet _ he).2.1
    obtain ⟨_,_,hPos,hD,hRise⟩ := hFlow _ hAt
    exact ⟨((hR.contDiffAt (hU.mem_nhds hAt)).comp (r,T (y,p)) hSlice.contDiffAt).differentiableAt
      (by simp),hRise,hPos,hD⟩

end QG.Scalar.Measurements.Stations
