import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

/-! The mixed master derivative and the Cauchy data under the tilted null chart. -/

noncomputable section

open Filter Set
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radial_angular_comm from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tiltedPullback_radial {F : QuotientPoint → QuotientPoint}
    {W : QuotientPoint → E} {p : QuotientPoint} {β : ℝ}
    (hF : DifferentiableAt ℝ F p) (hW : DifferentiableAt ℝ W (F p))
    (hRad : fderiv ℝ F p (0,1) = (0,β)) :
    radialSliceDeriv (W ∘ F) p = β • radialSliceDeriv W (F p) := by
  rw [radialSliceDeriv_eq (hW.comp p hF), fderiv_comp p hW hF,
    ContinuousLinearMap.comp_apply,hRad,radialSliceDeriv_eq hW,
    ← map_smul,show β • ((0,1) : QuotientPoint) = (0,β) by ext <;> simp [smul_eq_mul]]

private theorem tiltedPullback_transport {F : QuotientPoint → QuotientPoint}
    {W : QuotientPoint → E} {p : QuotientPoint} {δ α : ℝ}
    (hF : DifferentiableAt ℝ F p) (hW : DifferentiableAt ℝ W (F p))
    (hTransport : fderiv ℝ F p (1,-δ) = (α,0)) :
    angularSliceDeriv (W ∘ F) p - δ • radialSliceDeriv (W ∘ F) p =
      α • angularSliceDeriv W (F p) := by
  have h := hW.comp p hF
  rw [angularSliceDeriv_eq h, radialSliceDeriv_eq h, ← map_smul, ← map_sub,
    show ((1,0) : QuotientPoint) - δ • ((0,1) : QuotientPoint) = (1,-δ) by
      ext <;> simp [smul_eq_mul],
    fderiv_comp p hW hF, ContinuousLinearMap.comp_apply,hTransport,angularSliceDeriv_eq hW,
    ← map_smul,show α • ((1,0) : QuotientPoint) = (α,0) by ext <;> simp [smul_eq_mul]]

private theorem tiltedRadialHasDerivAt {W : QuotientPoint → E} {p : QuotientPoint}
    (hW : DifferentiableAt ℝ W p) :
    HasDerivAt (fun t => W (p.1,t)) (radialSliceDeriv W p) p.2 := by
  rw [radialSliceDeriv_eq hW]
  exact hW.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))

/-- Pull back the physical mixed derivative with incoming scale `-1/s`
and outward scale `β`. -/
theorem seedMasterTiltedPullback [CompleteSpace E] {G : Set QuotientPoint} (hG : IsOpen G)
    {d β : QuotientPoint → ℝ} {F : QuotientPoint → QuotientPoint} {W : QuotientPoint → E}
    {s : ℝ} (_hs : 0 < s) (hd : ContDiffOn ℝ ∞ d G) (hF : ContDiffOn ℝ ∞ F G)
    (hW : ContDiff ℝ ∞ W)
    (hChart : ∀ p ∈ G, fderiv ℝ F p (0,1) = (0,β p) ∧
      fderiv ℝ F p (1,-d p/2) = (-1/s,0)) :
    let T := W ∘ F
    ContDiffOn ℝ ∞ T G ∧ ∀ p ∈ G,
      radialSliceDeriv T p = β p • radialSliceDeriv W (F p) ∧
      angularSliceDeriv T p - (d p/2) • radialSliceDeriv T p =
        (-1/s : ℝ) • angularSliceDeriv W (F p) ∧
      (2 : ℝ) • radialSliceDeriv (angularSliceDeriv T) p -
        radialSliceDeriv (fun q => d q • radialSliceDeriv T q) p =
          (2*(-1/s)*β p : ℝ) • angularSliceDeriv (radialSliceDeriv W) (F p) := by
  intro T
  have hT : ContDiffOn ℝ ∞ T G := hW.comp_contDiffOn hF
  have hFd (p : QuotientPoint) (hp : p ∈ G) : DifferentiableAt ℝ F p :=
    (hF.contDiffAt (hG.mem_nhds hp)).differentiableAt (by simp)
  have hRad (p : QuotientPoint) (hp : p ∈ G) :
      radialSliceDeriv T p = β p • radialSliceDeriv W (F p) :=
    tiltedPullback_radial (hFd p hp) (hW.differentiable (by simp) _) (hChart p hp).1
  have hTransport (p : QuotientPoint) (hp : p ∈ G) :
      angularSliceDeriv T p - (d p/2) • radialSliceDeriv T p =
        (-1/s : ℝ) • angularSliceDeriv W (F p) :=
    tiltedPullback_transport (δ := d p/2) (hFd p hp)
      (hW.differentiable (by simp) _) (by simpa only [neg_div] using (hChart p hp).2)
  have hTd (p : QuotientPoint) (hp : p ∈ G) : DifferentiableAt ℝ T p :=
    (hT.contDiffAt (hG.mem_nhds hp)).differentiableAt (by simp)
  have hTjet : ContDiffOn ℝ ∞ (fderiv ℝ T) G := hT.fderiv_of_isOpen hG (by simp)
  have hTu : ContDiffOn ℝ ∞ (angularSliceDeriv T) G :=
    (hTjet.clm_apply (contDiffOn_const (c := ((1,0) : QuotientPoint)))).congr
      (fun p hp => angularSliceDeriv_eq (hTd p hp))
  have hTr : ContDiffOn ℝ ∞ (radialSliceDeriv T) G :=
    (hTjet.clm_apply (contDiffOn_const (c := ((0,1) : QuotientPoint)))).congr
      (fun p hp => radialSliceDeriv_eq (hTd p hp))
  have hWu : ContDiff ℝ ∞ (angularSliceDeriv W) := by
    have hj : ContDiff ℝ ∞ (fderiv ℝ W) := hW.fderiv_right (by simp)
    rw [show angularSliceDeriv W = fun p => fderiv ℝ W p (1,0) from
      funext fun p => angularSliceDeriv_eq (hW.differentiable (by simp) p)]
    exact hj.clm_apply contDiff_const
  let B (p : QuotientPoint) := d p • radialSliceDeriv T p
  let V := angularSliceDeriv W ∘ F
  have hB : ContDiffOn ℝ ∞ B G := hd.smul hTr
  have hV : ContDiffOn ℝ ∞ V G := hWu.comp_contDiffOn hF
  refine ⟨hT,fun p hp => ⟨hRad p hp,hTransport p hp,?_⟩⟩
  have hUp := tiltedRadialHasDerivAt
    ((hTu.contDiffAt (hG.mem_nhds hp)).differentiableAt (by simp))
  have hBp := tiltedRadialHasDerivAt
    ((hB.contDiffAt (hG.mem_nhds hp)).differentiableAt (by simp))
  have hVp := tiltedRadialHasDerivAt
    ((hV.contDiffAt (hG.mem_nhds hp)).differentiableAt (by simp))
  have hnear : ∀ᶠ t in 𝓝 p.2, (p.1,t) ∈ G :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hG.mem_nhds hp)
  have hEq : (fun t => (2 : ℝ) • angularSliceDeriv T (p.1,t) - B (p.1,t)) =ᶠ[𝓝 p.2]
      fun t => (2*(-1/s) : ℝ) • V (p.1,t) := by
    filter_upwards [hnear] with t ht
    have h := congrArg ((2 : ℝ) • ·) (hTransport (p.1,t) ht)
    simpa only [smul_sub,smul_smul,show ∀ x : ℝ, 2*(x/2) = x by intro x; ring,B,V,
      Function.comp_apply] using h
  have hD := ((hUp.const_smul (2 : ℝ)).sub hBp).unique
    ((hVp.const_smul (2*(-1/s) : ℝ)).congr_of_eventuallyEq hEq)
  change (2 : ℝ) • radialSliceDeriv (angularSliceDeriv T) p - radialSliceDeriv B p = _
  rw [hD,tiltedPullback_radial (hFd p hp) (hWu.differentiable (by simp) _) (hChart p hp).1,
    radial_angular_comm (hW.contDiffAt.of_le (by simp)),smul_smul]

/-- A diagonal configuration and the prescribed outgoing derivative
pull back to the areal derivative and zero date derivative on the graph. -/
theorem seedMasterTiltedPullback_graph {d β : QuotientPoint → ℝ}
    {F : QuotientPoint → QuotientPoint} {W : QuotientPoint → E} {f : ℝ → E}
    {s r : ℝ} {p : QuotientPoint} (hs : 0 < s) (hW : ContDiff ℝ ∞ W)
    (hf : ContDiff ℝ ∞ f) (hF : F p = (r,r)) (hβ : β p * (1-s*d p/2) = 1)
    (hDiag : ∀ x : ℝ, W (x,x) = f x)
    (hWy : radialSliceDeriv W (r,r) = (1-s*d p/2) • deriv f r)
    (hRad : radialSliceDeriv (W ∘ F) p = β p • radialSliceDeriv W (F p))
    (hTransport : angularSliceDeriv (W ∘ F) p - (d p/2) • radialSliceDeriv (W ∘ F) p =
      (-1/s : ℝ) • angularSliceDeriv W (F p)) :
    (W ∘ F) p = f r ∧ radialSliceDeriv (W ∘ F) p = deriv f r ∧
      angularSliceDeriv (W ∘ F) p = 0 := by
  have hWr := hW.differentiable (by simp) (r,r)
  have hChain : HasDerivAt (fun x => W (x,x)) (fderiv ℝ W (r,r) (1,1)) r :=
    hWr.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,x)) r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_id' r))
  have hDiagD : HasDerivAt (fun x => W (x,x)) (deriv f r) r :=
    ((hf.differentiable (by simp) r).hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall hDiag)
  have hSum := hChain.unique hDiagD
  rw [show ((1,1) : QuotientPoint) = (1,0)+(0,1) by ext <;> norm_num, map_add,
    ← angularSliceDeriv_eq hWr, ← radialSliceDeriv_eq hWr] at hSum
  have hWx : angularSliceDeriv W (r,r) = (s*d p/2) • deriv f r := by
    rw [eq_sub_of_add_eq hSum,hWy,sub_smul,one_smul,sub_sub_cancel]
  have hTr : radialSliceDeriv (W ∘ F) p = deriv f r := by
    rw [hRad,hF,hWy,smul_smul,hβ,one_smul]
  have hScale : (-1/s)*(s*d p/2) = -(d p/2) := by
    field_simp
  rw [hTr,hF,hWx,smul_smul,hScale,neg_smul] at hTransport
  exact ⟨(congrArg W hF).trans (hDiag r),hTr,by
    rw [sub_eq_iff_eq_add] at hTransport
    simpa only [neg_add_cancel] using hTransport⟩

end QG.Scalar.Laboratory
