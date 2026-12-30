import QG.Scalar.Measurements.Survey.Apparatus.PilotRimStrain
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimTraceFreeSource
import QG.Scalar.Geometry.Spacetime.ADMNormalLine

/-! The signed ADM date derivative of the original radial shift strain. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.Canonical QG.Scalar.Geometry.ADM
open QG.Canonical.BH.FractionSymbol
open private norm_radialPoint_of_pos from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE

private theorem rimSlice_hasDerivAt {F : ℝ × ℝ → ℝ} {t r : ℝ}
    (h : DifferentiableAt ℝ F (t,r)) :
    HasDerivAt (fun u => F (u,r)) (fderiv ℝ F (t,r) (1,0)) t ∧
    HasDerivAt (fun u => F (t,u)) (fderiv ℝ F (t,r) (0,1)) r :=
  ⟨h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t r)),
    h.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))⟩

private theorem rimSlice_mixed {F : ℝ × ℝ → ℝ} {t r : ℝ}
    (h : ContDiffAt ℝ 2 F (t,r)) :
    HasDerivAt (fun u => deriv (fun s => F (u,s)) r)
      (deriv (fun s => deriv (fun u => F (u,s)) t) r) t := by
  let H := fderiv ℝ (fderiv ℝ F) (t,r)
  have hD : HasFDerivAt (fderiv ℝ F) H (t,r) :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hEval (v : ℝ × ℝ) : HasFDerivAt (fun p => fderiv ℝ F p v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp H) (t,r) :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (t,r) hD
  have hN : ∀ᶠ p in 𝓝 ((t,r) : ℝ × ℝ), DifferentiableAt ℝ F p :=
    ((h.of_le (show 1 ≤ 2 by norm_num)).eventually (by simp)).mono
      fun _ hp => hp.differentiableAt one_ne_zero
  have hT : (fun u => deriv (fun s => F (u,s)) r) =ᶠ[𝓝 t]
      fun u => fderiv ℝ F (u,r) (0,1) := by
    have he : Continuous (fun u : ℝ => (u,r)) := continuous_id.prodMk continuous_const
    exact (he.continuousAt.tendsto.eventually hN).mono fun _ hu => (rimSlice_hasDerivAt hu).2.deriv
  have hR : (fun s => deriv (fun u => F (u,s)) t) =ᶠ[𝓝 r]
      fun s => fderiv ℝ F (t,s) (1,0) := by
    have he : Continuous (fun s : ℝ => (t,s)) := continuous_const.prodMk continuous_id
    exact (he.continuousAt.tendsto.eventually hN).mono fun _ hs => (rimSlice_hasDerivAt hs).1.deriv
  have hReadT : HasDerivAt (fun u => fderiv ℝ F (u,r) (0,1)) (H (1,0) (0,1)) t :=
    by
      have hComp := (hEval (0,1)).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))
      exact hComp
  have hReadR : HasDerivAt (fun s => fderiv ℝ F (t,s) (1,0)) (H (0,1) (1,0)) r :=
    (hEval (1,0)).comp_hasDerivAt r ((hasDerivAt_const r t).prodMk (hasDerivAt_id r))
  rw [hR.deriv_eq, hReadR.deriv]
  have hSymm := h.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)
  change H (1,0) (0,1) = H (0,1) (1,0) at hSymm
  rw [← hSymm]
  exact hReadT.congr_of_eventuallyEq hT

/-- Differentiating the exact second-form reading retains the physical
lapse and conformal factor. The derivative of this prefactor multiplies
the vanishing equatorial shift strain. -/
theorem rimRadial_secondForm_difference_date {ψ N V : ℝ × ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hV : ContDiffAt ℝ 2 V (0,r))
    (hψ : DifferentiableAt ℝ ψ (0,r)) (hN : DifferentiableAt ℝ N (0,r))
    (hn : N (0,r) ≠ 0) (hVzero : ∀ᶠ s in 𝓝 r, V (0,s) = 0) :
    let h := rimRadialSpatial ψ
    let n (q : Four) := N (q.1,‖q.2‖)
    let v := rimRadialShift V
    let U (s : ℝ) := deriv (fun t => V (t,s)) 0
    deriv (fun t => secondForm h n v (t,radialPoint r) 0 0 -
        secondForm h n v (t,radialPoint r) 1 1) 0 =
      -(ψ (0,r)^4 / N (0,r)) * (deriv U r - U r / r) := by
  intro h n v U
  let A (t : ℝ) := -(ψ (t,r)^4 / N (t,r))
  let S (t : ℝ) := deriv (fun s => V (t,s)) r - V (t,r) / r
  have hLocal : ∀ᶠ p in 𝓝 ((0,r) : ℝ × ℝ), DifferentiableAt ℝ V p :=
    ((hV.of_le (show 1 ≤ 2 by norm_num)).eventually (by simp)).mono
      fun _ hp => hp.differentiableAt one_ne_zero
  have hLine : Continuous (fun t : ℝ => (t,r)) := continuous_id.prodMk continuous_const
  have hRead : (fun t => secondForm h n v (t,radialPoint r) 0 0 -
      secondForm h n v (t,radialPoint r) 1 1) =ᶠ[𝓝 0] fun t => A t * S t :=
    (hLine.continuousAt.tendsto.eventually hLocal).mono fun _ ht => rimRadial_secondForm_difference hr ht
  have hV0 : V (0,r) = 0 := hVzero.self_of_nhds
  have hdV0 : deriv (fun s => V (0,s)) r = 0 := by
    have he : (fun s => V (0,s)) =ᶠ[𝓝 r] fun _ => 0 := hVzero
    rw [he.deriv_eq, deriv_const]
  have hS0 : S 0 = 0 := by simp [S,hV0,hdV0]
  have hTime := (rimSlice_hasDerivAt (hLocal.self_of_nhds)).1
  have hS : HasDerivAt S (deriv U r - U r / r) 0 := by
    unfold U
    rw [hTime.deriv]
    exact (rimSlice_mixed hV).sub (hTime.div_const r)
  have hA : DifferentiableAt ℝ A 0 :=
    ((((rimSlice_hasDerivAt hψ).1.differentiableAt.pow 4).div
      (rimSlice_hasDerivAt hN).1.differentiableAt hn)).neg
  rw [hRead.deriv_eq,deriv_fun_mul hA hS.differentiableAt,hS0,hS.deriv,mul_zero,zero_add]

/-- The original ADM Einstein equation determines the radial strain of
the date derivative. An end condition on that derivative fixes the
homogeneous term when the strain is integrated over the positive slice. -/
theorem rimRadial_shiftRate_strain {c : Constants} {ψ N V : ℝ × ℝ → ℝ}
    {φ : Function4} {r : ℝ} (hr : 0 < r)
    (hV : ContDiffAt ℝ 2 V (0,r)) (hψ : DifferentiableAt ℝ ψ (0,r))
    (hN : DifferentiableAt ℝ N (0,r)) (hψpos : 0 < ψ (0,r))
    (hVzero : ∀ᶠ s in 𝓝 r, V (0,s) = 0) :
    let p : Four := (0,radialPoint r)
    let h := rimRadialSpatial ψ
    let n (q : Four) := N (q.1,‖q.2‖)
    let v := rimRadialShift V
    let U (s : ℝ) := deriv (fun t => V (t,s)) 0
    RegularADM h n v p → (∀ i j, secondForm h n v p i j = 0) →
    d4 φ (0 : Axis).succ p = 0 → d4 φ (1 : Axis).succ p = 0 →
    fieldEq c (admMetric h n v) φ p = 0 →
      deriv U r - U r / r = -(N (0,r) / ψ (0,r)^4) *
        rimTraceFreeSpatialSource (fun y => ψ (0,‖y‖)) (fun y => N (0,‖y‖)) (radialPoint r) := by
  intro p h n v U H hK hφ₀ hφ₁ hEq
  have hRadius := norm_radialPoint_of_pos hr
  have hn : 0 < N (0,r) := by
    simpa only [p,n,hRadius] using H.positive.self_of_nhds.2
  have hV0 (i : Axis) : v i p = 0 := by
    simp only [v,p,rimRadialShift,hRadius,hVzero.self_of_nhds,zero_mul]
  have hSource := rimADM_secondForm_initialRate H hV0 hK hφ₀ hφ₁ hEq
  have hTime := rimRadial_secondForm_difference_date hr hV hψ hN hn.ne' hVzero
  dsimp only at hTime
  change deriv (fun t => secondForm h n v (t,radialPoint r) 0 0 -
    secondForm h n v (t,radialPoint r) 1 1) 0 = _ at hTime
  rw [hTime, H.sliceLapseHessian_eq, H.sliceLapseHessian_eq] at hSource
  have hRead : -(ψ (0,r)^4 / N (0,r)) * (deriv U r - U r / r) =
      rimTraceFreeSpatialSource (fun y => ψ (0,‖y‖)) (fun y => N (0,‖y‖)) (radialPoint r) := by
    have hh : (fun y => h (0,y)) = Energy.conformalMetric (fun y => ψ (0,‖y‖)) := rfl
    rw [hSource, hh]
    dsimp only [rimTraceFreeSpatialSource, n]
    ring
  rw [← hRead]
  field_simp [hn.ne',hψpos.ne']

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
