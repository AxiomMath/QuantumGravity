import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedPullback

/-! The tilted pullback of the rotated first-order master system. -/

noncomputable section

open Filter Set
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- Recover the second-order equation and its connection in the physical chart
from the rotated null system and the two chart derivative identities. -/
theorem seedMasterMixedRotation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : Set QuotientPoint} (hG : IsOpen G)
    {s : ℝ} (hs : 0 < s) {d β : QuotientPoint → ℝ}
    {F : QuotientPoint → QuotientPoint} {O P Z : QuotientPoint → E →L[ℝ] E}
    {U V : QuotientPoint → E} (hd : ContDiffOn ℝ ∞ d G)
    (hF : ContDiffOn ℝ ∞ F G) (hO : ContDiffOn ℝ ∞ O G)
    (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hChart : ∀ p ∈ G, fderiv ℝ F p (0,1) = (0,β p) ∧
      fderiv ℝ F p (1,-d p/2) = (-1/s,0))
    (hβ : ∀ p ∈ G, 0 < β p)
    (hInv : ∀ p ∈ G, ∀ w : E, P p (O p w) = w)
    (hRot : ∀ p ∈ G, V (F p) = O p (radialSliceDeriv U (F p)))
    (hEqV : ∀ p ∈ G, angularSliceDeriv V (F p) =
      (2 * (-1/s) * β p)⁻¹ • O p (Z p (U (F p)))) :
    let T := U ∘ F
    ContDiffOn ℝ ∞ T G ∧ ∀ p ∈ G,
      let A := (P p).comp (angularSliceDeriv O p - (d p/2) • radialSliceDeriv O p)
      (2 : ℝ) • (radialSliceDeriv (angularSliceDeriv T) p + A (radialSliceDeriv T p)) =
        radialSliceDeriv (fun q => d q • radialSliceDeriv T q) p + Z p (T p) := by
  intro T
  obtain ⟨hT,hPull⟩ := seedMasterTiltedPullback hG hs hd hF hU hChart
  let R := radialSliceDeriv U
  have hR : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ (radialSliceDeriv U)
    rw [show radialSliceDeriv U = fun q => fderiv ℝ U q (0,1) from
      funext fun q => radialSliceDeriv_eq (hU.differentiable (by simp) q)]
    exact (hU.fderiv_right (by simp)).clm_apply contDiff_const
  refine ⟨hT,fun p hp => ?_⟩
  intro A
  let a : ℝ := -1/s
  let c : ℝ := 2*a*β p
  let v : QuotientPoint := (1,-d p/2)
  let C := angularSliceDeriv O p - (d p/2) • radialSliceDeriv O p
  have hFd := (hF.contDiffAt (hG.mem_nhds hp)).differentiableAt (by simp)
  have hOd := (hO.contDiffAt (hG.mem_nhds hp)).differentiableAt (by simp)
  have hVd := hV.differentiable (by simp) (F p)
  have hRd := hR.differentiable (by simp) (F p)
  have hAt {W : QuotientPoint → E} (hW : DifferentiableAt ℝ W (F p)) :
      fderiv ℝ (W ∘ F) p v = a • angularSliceDeriv W (F p) := by
    rw [fderiv_comp p hW hFd,ContinuousLinearMap.comp_apply,show fderiv ℝ F p v = (a,0)
      from (hChart p hp).2,angularSliceDeriv_eq hW,← map_smul,
      show a • ((1,0) : QuotientPoint) = (a,0) by ext <;> simp [smul_eq_mul]]
  have hOAt : fderiv ℝ O p v = C := by
    rw [show v = ((1,0) : QuotientPoint) - (d p/2) • ((0,1) : QuotientPoint) by
      ext <;> simp [v,smul_eq_mul,neg_div],
      map_sub,map_smul,← angularSliceDeriv_eq hOd,← radialSliceDeriv_eq hOd]
  have hEq : (V ∘ F) =ᶠ[𝓝 p] fun q => O q ((R ∘ F) q) := by
    filter_upwards [hG.mem_nhds hp] with q hq
    exact hRot q hq
  have hProd := hOd.hasFDerivAt.clm_apply (hRd.comp p hFd).hasFDerivAt
  have hD := congrArg (fun L : QuotientPoint →L[ℝ] E => L v)
    (hProd.congr_of_eventuallyEq hEq).fderiv
  have hD' : a • angularSliceDeriv V (F p) =
      O p (a • angularSliceDeriv R (F p)) + C (R (F p)) := by
    change fderiv ℝ (V ∘ F) p v =
      O p (fderiv ℝ (R ∘ F) p v) + (fderiv ℝ O p v) (R (F p)) at hD
    rwa [hAt hVd,hAt hRd,hOAt] at hD
  have hc : c ≠ 0 := by
    dsimp [c,a]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero (by norm_num) hs.ne'))
      (hβ p hp).ne'
  have hMul : (2 * β p) * a = c := by dsimp [c]; ring
  have hScaled := congrArg (fun w : E => (2 * β p) • P p w) hD'
  change (2 * β p) • P p (a • angularSliceDeriv V (F p)) =
    (2 * β p) • P p (O p (a • angularSliceDeriv R (F p)) + C (R (F p))) at hScaled
  simp only [map_smul,map_add,hInv p hp,smul_add,smul_smul,hMul] at hScaled
  rw [show angularSliceDeriv V (F p) = c⁻¹ • O p (Z p (T p)) from hEqV p hp,
    map_smul,hInv p hp,smul_inv_smul₀ hc] at hScaled
  have hConnection :
      (2 * β p) • P p (C (R (F p))) = (2 : ℝ) • A (radialSliceDeriv T p) := by
    rw [(hPull p hp).1]
    simp only [A,C,R,ContinuousLinearMap.comp_apply,map_smul,smul_smul]
  have hMixed := (hPull p hp).2.2
  change (2 : ℝ) • radialSliceDeriv (angularSliceDeriv T) p -
      radialSliceDeriv (fun q => d q • radialSliceDeriv T q) p =
        c • angularSliceDeriv R (F p) at hMixed
  rw [hConnection,← hMixed] at hScaled
  rw [hScaled,smul_add]
  abel

end QG.Scalar.Laboratory
