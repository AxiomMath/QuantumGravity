import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! The mixed Bondi coefficient as a joint function of seed, tip date and areal radius. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

open private angularSliceDeriv radialSliceDeriv
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Use the same areal inverse before choosing the local proper-time
coordinate. Its derivative at the tip carries the original central lapse. -/
def seedJointAffineCoefficient (ψ α β : X × ℝ × ℝ → ℝ)
    (q : (X × ℝ) × ℝ → ℝ × ℝ) (a : (X × ℝ) × ℝ) : ℝ :=
  let p := (a.1.1,(q a).1,(q a).2)
  let dt := fderiv ℝ q a ((0,1),0)
  let dr := fderiv ℝ q a ((0,0),1)
  α p * ψ p^2 * dr.1 *
    (-(α (a.1.1,a.1.2,0))⁻¹ * (dt.2 + (α p / ψ p^2 + β p) * dt.1))

theorem seedJointAffineCoefficient_continuous {ψ α β : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {U : Set ((X × ℝ) × ℝ)} (hU : IsOpen U)
    (hq : ContDiffOn ℝ 2 q U) {O : Set (X × ℝ × ℝ)}
    (hψ : ContinuousOn ψ O) (hα : ContinuousOn α O) (hβ : ContinuousOn β O)
    (hψ₀ : ∀ p ∈ O, ψ p ≠ 0) (hα₀ : ∀ p ∈ O, α p ≠ 0)
    (hState : MapsTo (fun a => (a.1.1,(q a).1,(q a).2)) U O)
    (hAxis : MapsTo (fun a => (a.1.1,a.1.2,0)) U O) :
    ContinuousOn (seedJointAffineCoefficient ψ α β q) U := by
  have hP := continuous_fst.fst.continuousOn.prodMk
    (hq.continuousOn.fst.prodMk hq.continuousOn.snd)
  have hΨ := hψ.comp hP hState
  have hN := hα.comp hP hState
  have hV := hβ.comp hP hState
  have hAxis' := hα.comp ((continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk continuous_const)).continuousOn) hAxis
  have hTd := (hq.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn
  have ht : ContinuousOn (fun a => fderiv ℝ q a ((0,1),0)) U :=
    hTd.clm_apply continuousOn_const
  have hr : ContinuousOn (fun a => fderiv ℝ q a ((0,0),1)) U :=
    hTd.clm_apply continuousOn_const
  have hs := (hN.div (hΨ.pow 2) (fun a ha => pow_ne_zero 2 (hψ₀ _ (hState ha)))).add hV
  exact ((hN.mul (hΨ.pow 2)).mul hr.fst).mul
    ((hAxis'.inv₀ (fun a ha => hα₀ _ (hAxis ha))).neg.mul (ht.snd.add (hs.mul ht.fst)))

/-- The coefficient is unchanged on the reference ray after using the
canonical proper-time coordinate at the tip. -/
theorem seedJointAffineCoefficient_eq {ψ α β : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {p : X} {T : ℝ → ℝ} {t r : ℝ}
    (hT : HasDerivAt T (-(α (p,t,0))⁻¹) 0) (hT₀ : T 0 = t)
    (hq : DifferentiableAt ℝ q ((p,t),r)) :
    seedUpper_k (fun a => ψ (p,a.1,a.2)) (fun a => α (p,a.1,a.2))
      (fun a => β (p,a.1,a.2)) (fun a => q ((p,T a.1),a.2)) (0,r) =
        seedJointAffineCoefficient ψ α β q ((p,t),r) := by
  let L := fderiv ℝ q ((p,t),r)
  let n := -(α (p,t,0))⁻¹
  have hf : HasFDerivAt q L ((p,T 0),r) := hT₀ ▸ hq.hasFDerivAt
  have hR := hf.comp_hasDerivAt r
    ((hasDerivAt_const r (p,T 0)).prodMk (hasDerivAt_id' r))
  have hU := hf.comp_hasDerivAt 0
    (((hasDerivAt_const (0 : ℝ) p).prodMk hT).prodMk (hasDerivAt_const (0 : ℝ) r))
  have he : (((0,n),0) : (X × ℝ) × ℝ) = n • (((0,1),0) : (X × ℝ) × ℝ) := by simp
  simp only [seedUpper_k,seedUpper_speed,seedUpper_transverse,seedJointAffineCoefficient,
    angularSliceDeriv,radialSliceDeriv, Function.comp_apply]
  have hR₁ : HasDerivAt (fun t => (q ((p,T 0),t)).1) (L ((0,0),1)).1 r :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hR
  have hU₁ : HasDerivAt (fun s => (q ((p,T s),r)).1) (L ((0,n),0)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hU
  have hU₂ : HasDerivAt (fun s => (q ((p,T s),r)).2) (L ((0,n),0)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hU
  rw [hR₁.deriv,hU₂.deriv,hU₁.deriv,hT₀]
  change _ * ( (L ((0,n),0)).2 + _ * (L ((0,n),0)).1) = _
  rw [he,map_smul]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

/-- Positivity at the reference vertex before selecting a marked ray.
Only the genuine inverse slope on the signed radial line is used. -/
theorem seedJointAffineCoefficient_pos {ψ α β : X × ℝ × ℝ → ℝ}
    {q : (X × ℝ) × ℝ → ℝ × ℝ} {p : X}
    (hψ : 0 < ψ (p,0,0)) (hα : 0 < α (p,0,0)) (hβ : β (p,0,0) = 0)
    (hq : DifferentiableAt ℝ q ((p,0),0))
    (hAxis : (fun t : ℝ => q ((p,t),0)) =ᶠ[𝓝 0] (fun t => (t,0)))
    {d : ℝ} (hd : 0 < d) (hr : HasDerivAt (fun r => (q ((p,0),r)).1) (-d) 0) :
    0 < seedJointAffineCoefficient ψ α β q ((p,0),0) := by
  let L := fderiv ℝ q ((p,0),0)
  have hAxisPath : HasDerivAt (fun t : ℝ => ((p,t),(0 : ℝ))) ((0,1),0) 0 :=
    (((hasDerivAt_const (0 : ℝ) p).prodMk (hasDerivAt_id' 0)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have ht : HasDerivAt (fun t => q ((p,t),0)) (L ((0,1),0)) 0 :=
    hq.hasFDerivAt.comp_hasDerivAt_of_eq 0 hAxisPath rfl
  have ht' := ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_of_eventuallyEq hAxis
  have htEq : L ((0,1),0) = (1,0) := ht.unique ht'
  have hR := hq.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const (0 : ℝ) (p,(0 : ℝ))).prodMk (hasDerivAt_id' (0 : ℝ)))
  have hr' : HasDerivAt (fun r => (q ((p,0),r)).1) (L ((0,0),1)).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hR
  have hrEq : (L ((0,0),1)).1 = -d := hr'.unique hr
  have hq₀ : q ((p,0),0) = (0,0) := hAxis.self_of_nhds
  unfold seedJointAffineCoefficient
  change 0 < α (p,(q ((p,0),0)).1,(q ((p,0),0)).2) *
    ψ (p,(q ((p,0),0)).1,(q ((p,0),0)).2)^2 * (L ((0,0),1)).1 *
    (-(α (p,0,0))⁻¹ * ((L ((0,1),0)).2 +
      (α (p,(q ((p,0),0)).1,(q ((p,0),0)).2) /
        ψ (p,(q ((p,0),0)).1,(q ((p,0),0)).2)^2 +
        β (p,(q ((p,0),0)).1,(q ((p,0),0)).2)) * (L ((0,1),0)).1))
  simp only [hq₀,htEq,hrEq,hβ,add_zero,zero_add,mul_one,neg_mul,mul_neg,neg_neg]
  positivity

end QG.Scalar.Laboratory
