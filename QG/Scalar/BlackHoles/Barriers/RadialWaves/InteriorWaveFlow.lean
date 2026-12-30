import QG.Scalar.BlackHoles.Barriers.RadialWaves.InteriorWaveChart
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorFlowInverse

/-! An interior wave with supplied smooth physical coefficients and data. -/

noncomputable section

open Set QG.ScalarModel.BH
open scoped ContDiff

namespace QG.Scalar.Barriers

/-- The inverse complete outgoing flow supplies the characteristic
coordinates and the transformed interaction coefficient. The function
`F` prescribes the initial profile in incoming-chart radius, and `j`
prescribes the cut value of the outgoing characteristic derivative. -/
theorem interiorWave_exists {a b lo D mass : ℝ} {c L : Radial} {F j : ℝ → ℂ}
    (hlo : lo < D) (hmass : 0 < mass)
    (hc : ContDiff ℝ ∞ c) (hL : ContDiff ℝ ∞ L)
    (hF : ContDiff ℝ ∞ F) (hj : ContDiff ℝ ∞ j)
    (hcBound : ∀ R > (0:ℝ), ∃ C : ℝ, ∀ s ∈ Icc (a-R) (a+R), ∀ x, |c (s,x)| ≤ C) :
    ∃ (U : Radial) (ψ : Plane → ℂ),
      ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, U (a,x) = -2*mass*x) ∧
      (∀ p, dr U p < 0 ∧ dv U p + c p * dr U p = 0) ∧
      ∀ p ∈ Icc a b ×ˢ Icc lo D,
        fderiv ℝ (Xderiv c ψ) p (0,1) = L p • ψ p ∧
        (p.2 = D → Xderiv c ψ p = j p.1) ∧
        (p.1 = a → ψ p = F p.2) := by
  obtain ⟨u,label,hu,hlabel,hinit,_,hleft,hflow⟩ := completeScalarFlow_label hc a hcBound
  let w : ℝ := -2*mass
  have hw : w < 0 := by dsimp [w]; linarith only [hmass]
  let U : Radial := fun p => w*label p
  have hU : ContDiff ℝ ∞ U := contDiff_const.mul hlabel
  have hinit' (x : ℝ) : U (a,x) = w*x := by
    have h := hleft x a
    rw [hinit] at h
    simp [U,h]
  have hmul (p v : Plane) : fderiv ℝ U p v = w * fderiv ℝ label p v := by
    have h := ((hlabel.differentiable (by simp) p).hasFDerivAt.const_mul w).fderiv
    simpa only [ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_apply] using
      congrArg (fun A : Plane →L[ℝ] ℝ => A v) (show fderiv ℝ U p = _ from h)
  have hneg (p : Plane) : dr U p < 0 := by
    change fderiv ℝ U p (0,1) < 0
    rw [hmul]
    exact mul_neg_of_neg_of_pos hw (hflow p).2.1
  have htrans (p : Plane) : dv U p + c p * dr U p = 0 := by
    change fderiv ℝ U p (1,0) + c p*fderiv ℝ U p (0,1) = 0
    rw [hmul,hmul]
    have h := (hflow p).2.2
    unfold dv dr at h
    linear_combination w*h
  let ι : Plane → Plane := fun q => (q.1,u (q.2/w,q.1))
  have hι : ContDiff ℝ ∞ ι :=
    contDiff_fst.prodMk (hu.comp ((contDiff_snd.div_const w).prodMk contDiff_fst))
  have hInv (p : Plane) : ι (p.1,U p) = p := by
    change (p.1,u (w*label p/w,p.1)) = p
    rw [mul_comm w, mul_div_cancel_right₀ _ hw.ne]
    exact Prod.ext rfl (hflow p).1
  let V : Radial := fun q => L (ι q) / dr U (ι q)
  have hDr : ContDiff ℝ ∞ (dr U) :=
    (hU.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hV : ContDiff ℝ ∞ V := (hL.comp hι).div (hDr.comp hι) (fun q => (hneg (ι q)).ne)
  have hcoef (p : Plane) : dr U p * V (p.1,U p) = L p := by
    dsimp only [V]
    rw [hInv, mul_comm, div_mul_cancel₀ _ (hneg p).ne]
  let f := fun y => F (y/w)
  have hf : ContDiff ℝ ∞ f := hF.comp (contDiff_id.div_const w)
  let ψ := interiorWaveChart a D U V f j
  obtain ⟨hs,he⟩ := interiorWaveChart_solves (a := a) (b := b) hlo hU hc hV hf hj
    (fun p _ => htrans p) (fun p _ => hcoef p)
  refine ⟨U,ψ,hU,hs,hinit',fun p => ⟨hneg p,htrans p⟩,fun p hp => ?_⟩
  obtain ⟨hEq,hcut,hinitial⟩ := he p hp
  exact ⟨hEq,hcut,fun hp₁ => by
    change interiorWaveChart a D U V f j p = F p.2
    rw [hinitial hp₁]
    change F (U p/w) = F p.2
    have h := hinit' p.2
    rw [← hp₁] at h
    rw [show U p = w*p.2 from h, mul_comm w, mul_div_cancel_right₀ _ hw.ne]⟩

end QG.Scalar.Barriers
