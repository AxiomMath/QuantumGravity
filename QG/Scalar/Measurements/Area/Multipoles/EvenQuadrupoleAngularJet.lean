import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMixedJet

/-! Commutation of the angular and affine jets of the original displacement. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private matchedSky_joint_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleMixedJet
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement

private theorem matchedRayDisplacement_contDiffAt
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) (n : Space3) (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ContDiffAt ℝ m (rayDisplacement U) (n,r) := by
  let F (p : ℝ × Space3 × ℝ) := U p.1 p.2.1 p.2.2
  let A (p : Space3 × ℝ) : ℝ × Space3 × ℝ := (0,p)
  have hF : ContDiffAt ℝ (m + 1 : ℕ) F (A (n,r)) :=
    matchedSky_joint_contDiffAt hU hn hr (m+1)
  have hA : ContDiff ℝ m A := by dsimp [A]; fun_prop
  have hDf : ContDiffAt ℝ m (fderiv ℝ F) (A (n,r)) := by
    apply hF.fderiv_right
    simp
  have hD := (hDf.comp (n,r) hA.contDiffAt).clm_apply
    (contDiffAt_const (c := ((1,0) : ℝ × Space3 × ℝ)))
  apply hD.congr_of_eventuallyEq
  filter_upwards [hA.continuous.continuousAt.tendsto.eventually
    (hF.eventually (by simp))] with p hp
  exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 p))).deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def angularSliceDeriv (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun s => F (s,p.2)) p.1

private def radialSliceDeriv (F : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  deriv (fun t => F (p.1,t)) p.2

private theorem angularSliceDeriv_eq {F : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : DifferentiableAt ℝ F p) :
    angularSliceDeriv F p = fderiv ℝ F p (1,0) :=
  (h.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private theorem radialSliceDeriv_eq {F : ℝ × ℝ → E} {p : ℝ × ℝ}
    (h : DifferentiableAt ℝ F p) :
    radialSliceDeriv F p = fderiv ℝ F p (0,1) :=
  (h.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

private theorem radialSliceDeriv_contDiffAt {F : ℝ × ℝ → E} {p : ℝ × ℝ} {m : ℕ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F p) : ContDiffAt ℝ m (radialSliceDeriv F) p := by
  have hd : ContDiffAt ℝ m (fderiv ℝ F) p := hF.fderiv_right (by simp)
  apply (hd.clm_apply (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))).congr_of_eventuallyEq
  filter_upwards [hF.eventually (by simp)] with q hq
  exact radialSliceDeriv_eq (hq.differentiableAt (by simp))

private theorem radial_angular_comm {F : ℝ × ℝ → E} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) :
    radialSliceDeriv (angularSliceDeriv F) p = angularSliceDeriv (radialSliceDeriv F) p := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ F) p := hF.fderiv_right (by norm_num)
  have ha : angularSliceDeriv F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (1,0) :=
    (hF.eventually (by norm_num)).mono fun _ hq => angularSliceDeriv_eq (hq.differentiableAt (by norm_num))
  have hr : radialSliceDeriv F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (0,1) :=
    (hF.eventually (by norm_num)).mono fun _ hq => radialSliceDeriv_eq (hq.differentiableAt (by norm_num))
  have hSnd : Tendsto (fun t : ℝ => (p.1,t)) (𝓝 p.2) (𝓝 p) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hFst : Tendsto (fun s : ℝ => (s,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuous_id.prodMk continuous_const).continuousAt
  unfold radialSliceDeriv angularSliceDeriv
  change deriv (angularSliceDeriv F ∘ fun t => (p.1,t)) p.2 =
    deriv (radialSliceDeriv F ∘ fun s => (s,p.2)) p.1
  rw [(ha.comp_tendsto hSnd).deriv_eq, (hr.comp_tendsto hFst).deriv_eq]
  change radialSliceDeriv (fun q => fderiv ℝ F q (1,0)) p =
    angularSliceDeriv (fun q => fderiv ℝ F q (0,1)) p
  have h (v : ℝ × ℝ) : DifferentiableAt ℝ (fun q => fderiv ℝ F q v) p :=
    (hD.clm_apply contDiffAt_const).differentiableAt one_ne_zero
  rw [radialSliceDeriv_eq (h (1,0)), angularSliceDeriv_eq (h (0,1))]
  simpa [fderiv_clm_apply (hD.differentiableAt one_ne_zero) (differentiableAt_const _)]
    using hF.isSymmSndFDerivAt (by norm_num) (0,1) (1,0)

/-- Two affine derivatives of the angular displacement equal the angular
derivative of the affine acceleration along the same angular curve. -/
theorem matchedSky_angularAcceleration_comm
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {γ : ℝ → Space3}
    (hγ : ContDiffAt ℝ 3 γ 0) (hn : 0 < ‖γ 0‖) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun t => deriv (fun s => rayDisplacement U (γ s,t)) 0)) r =
      deriv (fun s => deriv (deriv (fun t => rayDisplacement U (γ s,t))) r) 0 := by
  let F (p : ℝ × ℝ) := rayDisplacement U (γ p.1,p.2)
  have hF : ContDiffAt ℝ 3 F (0,r) :=
    (matchedRayDisplacement_contDiffAt hU (γ 0) hn hr 3).comp (0,r)
      ((hγ.comp (0,r) contDiffAt_fst).prodMk contDiffAt_snd)
  have he : (fun t => radialSliceDeriv (angularSliceDeriv F) (0,t)) =ᶠ[𝓝 r]
      (fun t => angularSliceDeriv (radialSliceDeriv F) (0,t)) := by
    have hc : Tendsto (fun t : ℝ => (0,t)) (𝓝 r) (𝓝 ((0 : ℝ),r)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hc.eventually (hF.eventually (by norm_num))] with t ht
    exact radial_angular_comm (ht.of_le (by norm_num))
  change deriv (fun t => radialSliceDeriv (angularSliceDeriv F) (0,t)) r =
    angularSliceDeriv (radialSliceDeriv (radialSliceDeriv F)) (0,r)
  rw [he.deriv_eq]
  exact radial_angular_comm (radialSliceDeriv_contDiffAt (m := 2) hF)

theorem matchedSky_angularDisplacement_contDiffAt
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) (X : Space3) (m : ℕ) :
    ContDiffAt ℝ m (fun t => fderiv ℝ (fun v => rayDisplacement U (v,t)) n X) r := by
  let A (t : ℝ) := (n,t)
  have hJ := matchedRayDisplacement_contDiffAt hU n hn hr (m+1)
  have hD : ContDiffAt ℝ m (fderiv ℝ (rayDisplacement U)) (A r) := hJ.fderiv_right (by simp)
  have hA : ContDiff ℝ m A := contDiff_const.prodMk contDiff_id
  apply ((hD.comp r hA.contDiffAt).clm_apply
    (contDiffAt_const (c := ((X,0) : Space3 × ℝ)))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have h := (matchedRayDisplacement_contDiffAt hU n hn ht 1).differentiableAt one_ne_zero
  have hL : HasFDerivAt (fun v : Space3 => (v,t))
      ((ContinuousLinearMap.id ℝ Space3).prod 0) n :=
    (hasFDerivAt_id n).prodMk (hasFDerivAt_const t n)
  exact congrArg (fun L : Space3 →L[ℝ] Four => L X) (h.hasFDerivAt.comp n hL).fderiv

/-- The commuting angular derivative is the Fréchet derivative in the
canonical screen formula, evaluated along the tangent of the unit curve. -/
theorem matchedSky_fderivAngularAcceleration_comm
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {γ : ℝ → Space3} {n X : Space3}
    (hγ : ContDiffAt ℝ 3 γ 0) (hγ₀ : γ 0 = n) (hγ' : HasDerivAt γ X 0)
    (hn : 0 < ‖n‖) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun t => fderiv ℝ (fun v => rayDisplacement U (v,t)) n X)) r =
      deriv (fun s => deriv (deriv (fun t => rayDisplacement U (γ s,t))) r) 0 := by
  have he : (fun t => fderiv ℝ (fun v => rayDisplacement U (v,t)) n X) =ᶠ[𝓝 r]
      fun t => deriv (fun s => rayDisplacement U (γ s,t)) 0 := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have hJ := (matchedRayDisplacement_contDiffAt hU n hn ht 1).differentiableAt one_ne_zero
    have hL : HasFDerivAt (fun v : Space3 => (v,t))
        ((ContinuousLinearMap.id ℝ Space3).prod 0) n :=
      (hasFDerivAt_id n).prodMk (hasFDerivAt_const t n)
    have h : DifferentiableAt ℝ (fun v => rayDisplacement U (v,t)) n :=
      by simpa only [Function.comp_def] using (hJ.hasFDerivAt.comp n hL).differentiableAt
    rw [← hγ₀] at h ⊢
    exact (h.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ').deriv.symm
  rw [he.deriv.deriv_eq]
  exact matchedSky_angularAcceleration_comm hU hγ (by simpa only [hγ₀] using hn) hr

/-- Taking a fixed spatial coordinate commutes with the matched angular
and affine derivatives at every positive radius. -/
theorem matchedSky_fderivAngularAcceleration_coordinate
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {γ : ℝ → Space3} {n X : Space3}
    (hγ : ContDiffAt ℝ 3 γ 0) (hγ₀ : γ 0 = n) (hγ' : HasDerivAt γ X 0)
    (hn : 0 < ‖n‖) {r : ℝ} (hr : 0 < r) (l : Axis) :
    deriv (deriv (fun t => (fderiv ℝ (fun v => rayDisplacement U (v,t)) n X).2 l)) r =
      deriv (fun s => (deriv (deriv (fun t => rayDisplacement U (γ s,t))) r).2 l) 0 := by
  let C := QG.Scalar.Geometry.Gauge.coordinate l.succ
  let D (t : ℝ) := fderiv ℝ (fun v => rayDisplacement U (v,t)) n X
  let F (q : ℝ × ℝ) := rayDisplacement U (γ q.1,q.2)
  let A (s : ℝ) := radialSliceDeriv (radialSliceDeriv F) (s,r)
  have hF : ContDiffAt ℝ 3 F (0,r) :=
    (matchedRayDisplacement_contDiffAt hU (γ 0) (by simpa only [hγ₀] using hn) hr 3).comp (0,r)
      ((hγ.comp (0,r) contDiffAt_fst).prodMk contDiffAt_snd)
  have hA : DifferentiableAt ℝ A 0 := by
    exact ((radialSliceDeriv_contDiffAt (m := 1) (radialSliceDeriv_contDiffAt (m := 2) hF)).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hD := matchedSky_angularDisplacement_contDiffAt hU hn hr X 2
  have hd : DifferentiableAt ℝ (deriv D) r := by
    have hD' : ContDiffAt ℝ 1 (fderiv ℝ D) r := hD.fderiv_right (by norm_num)
    simpa only [fderiv_apply_one_eq_deriv] using
      (hD'.clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
  have he : deriv (C ∘ D) =ᶠ[𝓝 r] C ∘ deriv D := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have h := (matchedSky_angularDisplacement_contDiffAt hU hn ht X 1).differentiableAt one_ne_zero
    exact (C.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
  change deriv (deriv (C ∘ D)) r = deriv (C ∘ A) 0
  rw [he.deriv_eq, (C.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv,
    (C.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hA.hasDerivAt).deriv]
  exact congrArg C (matchedSky_fderivAngularAcceleration_comm hU hγ hγ₀ hγ' hn hr)


end QG.Scalar.Laboratory
