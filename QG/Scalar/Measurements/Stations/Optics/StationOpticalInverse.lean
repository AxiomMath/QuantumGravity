import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.ScalarModel.NullFace

/-! Smooth local inversion of the Bondi clock and areal radius. -/

noncomputable section

open Set
open QG.ScalarModel.Null (Param)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The clock and areal radius form smooth local coordinates at the regular axis. -/
theorem stationOpticalInverse {θ : Param} {W : Set (Param × ℝ × ℝ)}
    (ho : IsOpen W) (h₀ : (θ,0,0) ∈ W) {C ψ : Param × ℝ × ℝ → ℝ}
    (hC : ContDiffOn ℝ ∞ C W) (hψ : ContDiffOn ℝ ∞ ψ W)
    (hP : 0 < ψ (θ,0,0)) (hZ : C (θ,0,0) = 0)
    (hD : deriv (fun t => C (θ,t,0)) 0 ≠ 0) :
    let G := fun p : Param × ℝ × ℝ => (p.1,C p,ψ p^2*p.2.2)
    ∃ H : OpenPartialHomeomorph (Param × ℝ × ℝ) (Param × ℝ × ℝ),
      (θ,0,0) ∈ H.source ∧ H.source ⊆ W ∧ (∀ p ∈ H.source, H p = G p) ∧
      ContDiffOn ℝ ∞ H.symm H.target := by
  let X := Param × ℝ × ℝ
  let a : X := (θ,0,0)
  let G (p : X) := (p.1,C p,ψ p^2*p.2.2)
  have hG : ContDiffOn ℝ ∞ G W := contDiffOn_fst.prodMk
    (hC.prodMk ((hψ.pow 2).mul contDiffOn_snd.snd))
  let clock := fderiv ℝ C a
  let timeAxis : X := (0,1,0)
  have hCAt := (hC.contDiffAt (ho.mem_nhds h₀)).differentiableAt (by simp)
  have hClock : clock timeAxis ≠ 0 := by
    have hLine : HasDerivAt (fun t : ℝ => (θ,t,(0 : ℝ))) timeAxis 0 :=
      (hasDerivAt_const (0 : ℝ) θ).prodMk
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    exact (hCAt.hasFDerivAt.comp_hasDerivAt 0 hLine).deriv ▸ hD
  let radiusScale := ψ a ^ 2
  have hScale : radiusScale ≠ 0 := pow_ne_zero 2 hP.ne'
  let radiusProjection : X →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Param (ℝ × ℝ))
  have hRadius : HasFDerivAt (fun p : X => ψ p^2*p.2.2) (radiusScale • radiusProjection) a := by
    have hProjection : HasFDerivAt (fun p : X => p.2.2) radiusProjection a := hasFDerivAt_snd.snd
    have hψAt := (hψ.contDiffAt (ho.mem_nhds h₀)).differentiableAt (by simp)
    simpa [a, radiusScale] using (hψAt.hasFDerivAt.pow 2).fun_mul hProjection
  let L : X →L[ℝ] X := (ContinuousLinearMap.fst ℝ Param (ℝ × ℝ)).prod
    (clock.prod (radiusScale • radiusProjection))
  have hL : HasFDerivAt G L a := hasFDerivAt_fst.prodMk (hCAt.hasFDerivAt.prodMk hRadius)
  have hApply (w : X) : L w = (w.1,clock w,radiusScale*w.2.2) := rfl
  have hKernel : LinearMap.ker (L : X →ₗ[ℝ] X) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change L w = 0 at hw
    rw [hApply] at hw
    have hSeed : w.1 = 0 := congrArg Prod.fst hw
    have hRad : radiusScale*w.2.2 = 0 := congrArg (fun q : X => q.2.2) hw
    have hRadZero := (mul_eq_zero.mp hRad).resolve_left hScale
    have hTime : clock w = 0 := congrArg (fun q : X => q.2.1) hw
    have hAxis : w = w.2.1 • timeAxis := by
      change w = (w.2.1 • (0 : Param),w.2.1 * 1,w.2.1 * 0)
      exact Prod.ext (by simpa only [smul_zero] using hSeed)
        (Prod.ext (by simp) (by simpa only [mul_zero] using hRadZero))
    have hTimeMul : w.2.1 * clock timeAxis = 0 := by
      rw [hAxis, map_smul, smul_eq_mul] at hTime
      exact hTime
    exact Prod.ext hSeed (Prod.ext ((mul_eq_zero.mp hTimeMul).resolve_right hClock) hRadZero)
  let E := ContinuousLinearEquiv.ofBijective L hKernel
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hKernel)
  have hDeriv : HasFDerivAt G (E : X →L[ℝ] X) a := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hL
  let hGa := hG.contDiffAt (ho.mem_nhds h₀)
  let H₀ := hGa.toOpenPartialHomeomorph G hDeriv (by simp)
  have hSource₀ : a ∈ H₀.source := hGa.mem_toOpenPartialHomeomorph_source _ _
  have hCenter : H₀ a = a := by
    change G a = a
    simp [G, a, hZ]
  have hInverseCenter : H₀.symm a = a := by
    have h := H₀.left_inv hSource₀
    rwa [hCenter] at h
  let U := W ∩ {p | (fderiv ℝ G p).IsInvertible}
  have hU : IsOpen U := (hG.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn
    |>.isOpen_inter_preimage ho ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have haU : a ∈ U := ⟨h₀,⟨E,hDeriv.fderiv.symm⟩⟩
  let H := H₀.restrOpen U hU
  have hSource : H.source = H₀.source ∩ U := OpenPartialHomeomorph.restrOpen_source _ _ _
  refine ⟨H,?_,?_,fun _ _ => rfl,?_⟩
  · change a ∈ H.source
    rw [hSource]
    have hTarget₀ : a ∈ H₀.target := hCenter ▸ H₀.map_source hSource₀
    exact ⟨hInverseCenter ▸ H₀.map_target hTarget₀,haU⟩
  · intro p hp
    exact ((hSource ▸ hp).2 : p ∈ U).1
  · intro q hq
    have hPre : H.symm q ∈ U := (hSource ▸ H.map_target hq).2
    obtain ⟨E',hE'⟩ := hPre.2
    have hSmooth := hG.contDiffAt (ho.mem_nhds hPre.1)
    have hDeriv' : HasFDerivAt G (E' : X →L[ℝ] X) (H.symm q) :=
      hE'.symm ▸ (hSmooth.differentiableAt (by simp)).hasFDerivAt
    exact (H.contDiffAt_symm hq hDeriv' hSmooth).contDiffWithinAt

end QG.Scalar.Measurements.Stations
