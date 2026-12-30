import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointMonopole
import QG.Scalar.Measurements.NullFaces.MasterFields.StationJointDipole

/-! Joint smoothness of the low-mode remainders on the signed family. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

private theorem stationJointLow_slicesSmooth
    {Ω : Set ((Param × ℝ) × QuotientPoint)} (ho : IsOpen Ω)
    {f : (Param × ℝ) × QuotientPoint → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fun d => radialSliceDeriv (fun q => f (d.1,q)) d.2) Ω ∧
      ContDiffOn ℝ ∞ (fun d => angularSliceDeriv (fun q => f (d.1,q)) d.2) Ω := by
  have hD := hf.fderiv_of_isOpen ho (m := ∞) (by simp)
  have hd (d : (Param × ℝ) × QuotientPoint) (h : d ∈ Ω) : DifferentiableAt ℝ f d :=
    (hf.contDiffAt (ho.mem_nhds h)).differentiableAt (by simp)
  constructor
  · refine (hD.clm_apply (contDiffOn_const (c := (0,(0,1))))).congr fun d h => ?_
    have hLine : HasDerivAt (fun r : ℝ => (d.1,(d.2.1,r))) (0,(0,1)) d.2.2 :=
      (hasDerivAt_const d.2.2 d.1).prodMk
        ((hasDerivAt_const d.2.2 d.2.1).prodMk (hasDerivAt_id' d.2.2))
    exact ((hd d h).hasFDerivAt.comp_hasDerivAt d.2.2 hLine).deriv
  · refine (hD.clm_apply (contDiffOn_const (c := (0,(1,0))))).congr fun d h => ?_
    have hLine : HasDerivAt (fun u : ℝ => (d.1,(u,d.2.2))) (0,(1,0)) d.2.1 :=
      (hasDerivAt_const d.2.1 d.1).prodMk
        ((hasDerivAt_id' d.2.1).prodMk (hasDerivAt_const d.2.1 d.2.2))
    exact ((hd d h).hasFDerivAt.comp_hasDerivAt d.2.1 hLine).deriv

/-- The explicit monopole and dipole remainders vary jointly smoothly with the mark. -/
theorem stationJointLowSmooth (c : Constants)
    {Ω : Set ((Param × ℝ) × QuotientPoint)} (ho : IsOpen Ω)
    {k F U k₂ d₂ f₁ W : (Param × ℝ) × QuotientPoint → ℝ}
    (hk : ContDiffOn ℝ ∞ k Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (hU : ContDiffOn ℝ ∞ U Ω) (hk₂ : ContDiffOn ℝ ∞ k₂ Ω)
    (hd₂ : ContDiffOn ℝ ∞ d₂ Ω) (hf₁ : ContDiffOn ℝ ∞ f₁ Ω)
    (hW : ContDiffOn ℝ ∞ W Ω)
    (hne : ∀ d ∈ Ω, k d ≠ 0 ∧ U d ≠ 0 ∧ W d ≠ 0) :
    ContDiffOn ℝ ∞ (fun d : (Param × ℝ) × QuotientPoint =>
      stationJointMono c (fun r => k (d.1,r)) (fun r => F (d.1,r))
        (fun r => U (d.1,r)) (fun r => k₂ (d.1,r)) (fun r => d₂ (d.1,r))
        (fun r => f₁ (d.1,r)) d.2) Ω ∧
    ContDiffOn ℝ ∞ (fun d : (Param × ℝ) × QuotientPoint =>
      stationJointDip c (fun r => k (d.1,r)) (fun r => F (d.1,r))
        (fun r => U (d.1,r)) (fun r => k₂ (d.1,r)) (fun r => d₂ (d.1,r))
        (fun r => W (d.1,r)) d.2) Ω := by
  let radial (f : (Param × ℝ) × QuotientPoint → ℝ) (d : (Param × ℝ) × QuotientPoint) :=
    radialSliceDeriv (fun q => f (d.1,q)) d.2
  let angular (f : (Param × ℝ) × QuotientPoint → ℝ) (d : (Param × ℝ) × QuotientPoint) :=
    angularSliceDeriv (fun q => f (d.1,q)) d.2
  let r (d : (Param × ℝ) × QuotientPoint) := d.2.2
  let D (d : (Param × ℝ) × QuotientPoint) := 1 + r d^2 * d₂ d
  let base (d : (Param × ℝ) × QuotientPoint) :=
    -(k₂ d-d₂ d) + c.gamma/2 * (2*U d-D d*F d) * (r d * radial F d + F d)
  have hScale (a : ℝ) {f : (Param × ℝ) × QuotientPoint → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (fun d => a * f d) Ω := contDiffOn_const.mul hf
  have hr : ContDiffOn ℝ ∞ r Ω := contDiffOn_snd.snd
  have hD : ContDiffOn ℝ ∞ D Ω := contDiffOn_const.add ((hr.pow 2).mul hd₂)
  have hFr := (stationJointLow_slicesSmooth ho hF).1
  have hBase : ContDiffOn ℝ ∞ base Ω :=
    (hk₂.sub hd₂).neg.add
      ((hScale (c.gamma/2) ((hScale 2 hU).sub (hD.mul hF))).mul ((hr.mul hFr).add hF))
  have hkNe (d) (hd : d ∈ Ω) : k d ≠ 0 := (hne d hd).1
  have hUNe (d) (hd : d ∈ Ω) : U d ≠ 0 := (hne d hd).2.1
  have hWNe (d) (hd : d ∈ Ω) : W d ≠ 0 := (hne d hd).2.2
  constructor
  · let m (d : (Param × ℝ) × QuotientPoint) := radial U d / U d
    let cross (d : (Param × ℝ) × QuotientPoint) := r d * d₂ d * m d
    let b (d : (Param × ℝ) × QuotientPoint) :=
      c.gamma/2 * F d * U d - 2*r d * angular k₂ d / k d -
        2 * angular f₁ d / U d - cross d
    have hm : ContDiffOn ℝ ∞ m Ω := (stationJointLow_slicesSmooth ho hU).1.div hU hUNe
    have hCross : ContDiffOn ℝ ∞ cross Ω := (hr.mul hd₂).mul hm
    have hk₂u := (stationJointLow_slicesSmooth ho hk₂).2
    have hf₁u := (stationJointLow_slicesSmooth ho hf₁).2
    have hb : ContDiffOn ℝ ∞ b Ω :=
      ((((hScale (c.gamma/2) hF).mul hU).sub (((hScale 2 hr).mul hk₂u).div hk hkNe)).sub
        ((hScale 2 hf₁u).div hU hUNe)).sub hCross
    change ContDiffOn ℝ ∞ (fun d =>
      -base d + 2*(k₂ d-d₂ d) - 2*r d*d₂ d*m d + 2*m d^2 + 2*(1+r d*m d)*b d) Ω
    have hWeightedCross := ((hScale 2 hr).mul hd₂).mul hm
    exact ((((hBase.neg.add (hScale 2 (hk₂.sub hd₂))).sub hWeightedCross).add
      (hScale 2 (hm.pow 2))).add ((hScale 2 (contDiffOn_const.add (hr.mul hm))).mul hb))
  · let g (d : (Param × ℝ) × QuotientPoint) := r d * U d * F d
    let m (d : (Param × ℝ) × QuotientPoint) := radial W d / W d
    let S (d : (Param × ℝ) × QuotientPoint) := 5*r d*d₂ d + D d*m d
    let T (d : (Param × ℝ) × QuotientPoint) := c.gamma*g d/2 - angular k d/k d
    have hg : ContDiffOn ℝ ∞ g Ω := (hr.mul hU).mul hF
    have hm : ContDiffOn ℝ ∞ m Ω := (stationJointLow_slicesSmooth ho hW).1.div hW hWNe
    have hS : ContDiffOn ℝ ∞ S Ω := ((hScale 5 hr).mul hd₂).add (hD.mul hm)
    have hku := (stationJointLow_slicesSmooth ho hk).2
    have hT : ContDiffOn ℝ ∞ T Ω := ((hScale c.gamma hg).div_const 2).sub (hku.div hk hkNe)
    have hgr := (stationJointLow_slicesSmooth ho hg).1
    have hSr := (stationJointLow_slicesSmooth ho hS).1
    have hmu := (stationJointLow_slicesSmooth ho hm).2
    have hTr := (stationJointLow_slicesSmooth ho hT).1
    change ContDiffOn ℝ ∞ (fun d =>
      base d + c.gamma*(radial g d + U d*F d) +
        2*radial S d - 4*angular m d - 4*radial T d + 10*k₂ d) Ω
    exact ((((hBase.add (hScale c.gamma (hgr.add (hU.mul hF)))).add (hScale 2 hSr)).sub
      (hScale 4 hmu)).sub (hScale 4 hTr)).add (hScale 10 hk₂)

end QG.Scalar.Measurements.Stations
