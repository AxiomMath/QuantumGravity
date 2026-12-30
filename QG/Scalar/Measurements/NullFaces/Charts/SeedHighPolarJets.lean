import QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

/-! The differentiated background wave and lapse reads used by the high polar system. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleG monopoleS monopoleD₁ seedMonopole_logSlope
  from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- At positive areal radius, differentiate the actual seed scalar wave
on the original signed chart in both directions. The last equality
uses the same areal lapse derivative as the monopole normalization.
All partials are ordinary two-sided derivatives of the original fields. -/
theorem SeedDiamondRawInputs.highPolar_backgroundJets
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {z : Label} {τ b : ℝ} (E : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : ℝ × ℝ} (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    let k := E.fields.k
    let V := E.fields.V
    let F := radialSliceDeriv E.fields.φ
    let G := monopoleG E
    let Fr := radialSliceDeriv F
    let Fu := angularSliceDeriv F
    let Gr := radialSliceDeriv G
    let μ (a : ℝ × ℝ) := Fr a + F a/a.2
    let r := p.2
    let kr := c.gamma/4*r*k p*(F p)^2
    let Gr₀ := (k p*F p+V p*μ p)/2
    let Grr := (kr*F p+k p*Fr p+k p*μ p+
      V p*(radialSliceDeriv Fr p+Fr p/r-F p/r^2))/2
    let Fur := (Grr-Gr₀/r+G p/r^2)/r-(Gr₀-G p/r)/r^2
    Gr p = Gr₀ ∧ Fu p = (Gr₀-G p/r)/r ∧ radialSliceDeriv Gr p = Grr ∧
      radialSliceDeriv Fu p = Fur ∧
      angularSliceDeriv Gr p =
        (angularSliceDeriv k p*F p+k p*Fu p+angularSliceDeriv V p*μ p+
          V p*(Fur+Fu p/r))/2 ∧
      radialSliceDeriv (monopoleS E) p = c.gamma/2*r*F p*Fu p := by
  intro k V F G Fr Fu Gr μ r kr Gr₀ Grr Fur
  let O := E.U ×ˢ (E.S ∩ Ioi (0 : ℝ))
  have hO : IsOpen O := E.open_u.prod (E.open_s.inter isOpen_Ioi)
  have hSub : O ⊆ E.U ×ˢ E.S := fun _ ha => ⟨ha.1,ha.2.1⟩
  have hpO : p ∈ O := ⟨hp.1,hp.2,hr⟩
  have hNear := hO.mem_nhds hpO
  have hΦ := E.fields.smooth.2.2.mono hSub
  obtain ⟨hPhiU,hF⟩ := seedUpper_sliceSmooth hO hΦ
  obtain ⟨hFu,hFr⟩ := seedUpper_sliceSmooth hO hF
  have hK := E.fields.smooth.1.mono hSub
  have hV := E.fields.smooth.2.1.mono hSub
  have hRNear : ∀ᶠ s in 𝓝 r, (p.1,s) ∈ O :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hNear
  have hUNear : ∀ᶠ u in 𝓝 p.1, (u,r) ∈ O :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hNear
  have hGderiv (a : ℝ × ℝ) (ha : a ∈ O) :
      Gr a = angularSliceDeriv E.fields.φ a + a.2 * Fu a := by
    have hd := seedUpper_sliceR ((hPhiU.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp))
    have hh := ((hasDerivAt_id' a.2).fun_mul hd).deriv
    change Gr a = 1 * angularSliceDeriv E.fields.φ a +
      a.2 * radialSliceDeriv (angularSliceDeriv E.fields.φ) a at hh
    rw [hh,one_mul,seedSlice_mixed ((hΦ.contDiffAt (hO.mem_nhds ha)).of_le (by simp))]
  have hWave (a : ℝ × ℝ) (ha : a ∈ O) : Gr a = (k a*F a+V a*μ a)/2 := by
    have h := E.scalarWave hχ hz (hSub ha) ha.2.2
    change 2*(angularSliceDeriv E.fields.φ a+a.2*radialSliceDeriv (angularSliceDeriv E.fields.φ) a) =
      k a*F a+V a*μ a at h
    rw [seedSlice_mixed ((hΦ.contDiffAt (hO.mem_nhds ha)).of_le (by simp))] at h
    change 2*(angularSliceDeriv E.fields.φ a+a.2*Fu a) = k a*F a+V a*μ a at h
    rw [← hGderiv a ha] at h
    linarith
  have hFid (a : ℝ × ℝ) (ha : a ∈ O) : Fu a = (Gr a-G a/a.2)/a.2 := by
    rw [hGderiv a ha]
    change _ = (_ - (a.2 * angularSliceDeriv E.fields.φ a)/a.2)/a.2
    field_simp [(show 0 < a.2 from ha.2.2).ne']
    ring
  have hG := contDiffOn_snd.mul hPhiU
  have hG' := seedUpper_sliceR ((hG.contDiffAt hNear).differentiableAt (by simp))
  have hKr : HasDerivAt (fun s => k (p.1,s)) kr r := E.radialConstraint hχ hz hp hr
  have hVr := E.fields.radialEinstein p hp hr
  have hFr' := seedUpper_sliceR ((hFr.contDiffAt hNear).differentiableAt (by simp))
  have hFr₀ := seedUpper_sliceR ((hF.contDiffAt hNear).differentiableAt (by simp))
  have hμr : HasDerivAt (fun s => μ (p.1,s))
      (radialSliceDeriv Fr p+Fr p/r-F p/r^2) r := by
    apply (hFr'.add (hFr₀.div (hasDerivAt_id' r) hr.ne')).congr_deriv
    change radialSliceDeriv Fr p + (Fr p*r-F p*1)/r^2 = _
    field_simp [(show r ≠ 0 from hr.ne')]
    ring
  have hRr : HasDerivAt (fun s => Gr (p.1,s)) Grr r := by
    refine ((((hKr.mul hFr₀).add (hVr.mul hμr)).div_const 2).congr_of_eventuallyEq
      (hRNear.mono fun s hs => hWave (p.1,s) hs)).congr_deriv ?_
    ring
  have hFuR : radialSliceDeriv Fu p = Fur := by
    have hD := ((hRr.sub (hG'.div (hasDerivAt_id' r) hr.ne')).div (hasDerivAt_id' r) hr.ne')
    have h := (hD.congr_of_eventuallyEq (hRNear.mono fun s hs => hFid (p.1,s) hs)).deriv
    change radialSliceDeriv Fu p =
      ((Grr-(Gr p*r-G p*1)/r^2)*r-(Gr p-G p/r)*1)/r^2 at h
    rw [h,hWave p hpO]
    dsimp only [Fur,Gr₀,r]
    field_simp [hr.ne']
    ring
  have hFrU : HasDerivAt (fun t => Fr (t,r)) Fur p.1 := by
    apply (seedUpper_sliceU ((hFr.contDiffAt hNear).differentiableAt (by simp))).congr_deriv
    rw [← seedSlice_mixed ((hF.contDiffAt hNear).of_le (by simp)),hFuR]
  have hFu₀ := seedUpper_sliceU ((hF.contDiffAt hNear).differentiableAt (by simp))
  have hμu : HasDerivAt (fun t => μ (t,r)) (Fur+Fu p/r) p.1 :=
    hFrU.add (hFu₀.div_const r)
  have hKu := seedUpper_sliceU ((hK.contDiffAt hNear).differentiableAt (by simp))
  have hVu := seedUpper_sliceU ((hV.contDiffAt hNear).differentiableAt (by simp))
  have hRu : angularSliceDeriv Gr p =
      (angularSliceDeriv k p*F p+k p*Fu p+angularSliceDeriv V p*μ p+
        V p*(Fur+Fu p/r))/2 := by
    have h := ((((hKu.mul hFu₀).add (hVu.mul hμu)).div_const 2).congr_of_eventuallyEq
      (hUNear.mono fun t ht => hWave (t,r) ht)).deriv
    change deriv (fun t => Gr (t,r)) p.1 = _
    rw [h]
    ring
  have hS := (seedMonopole_logSlope E hχ hz hp hr).deriv
  change radialSliceDeriv (monopoleS E) p = c.gamma/2*F p*(Gr p-G p/r) at hS
  refine ⟨hWave p hpO,?_,hRr.deriv,hFuR,hRu,?_⟩
  · rw [hFid p hpO,hWave p hpO]
  · rw [hS,hFid p hpO]
    dsimp only [r]
    field_simp [hr.ne']

end QG.Scalar.Laboratory
