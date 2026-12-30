import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The affine and angular mixed jets of the original matched rays. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private mixedProductDerivative from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement

private theorem matchedSky_joint_contDiffAt {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ContDiffAt ℝ m (fun p : ℝ × Space3 × ℝ => U p.1 p.2.1 p.2.2) (0,n,r) := by
  obtain ⟨_, _, _, hSky⟩ := hU.2.1
  obtain ⟨ε,hε,hSmooth,_⟩ := hSky (r+1) (by linarith)
  have hO : IsOpen (Ioo (-ε) ε ×ˢ {m : Space3 | 0 < ‖m‖} ×ˢ Ioo 0 (r+1)) :=
    isOpen_Ioo.prod ((isOpen_lt continuous_const continuous_norm).prod isOpen_Ioo)
  exact ((hSmooth m).2.1.mono (prod_mono_right (prod_mono_right Ioo_subset_Icc_self))).contDiffAt
    (hO.mem_nhds ⟨⟨neg_lt_zero.mpr hε,hε⟩,hn,hr,by linarith⟩)

private theorem matchedSky_velocity_contDiffAt {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => deriv (U p.1 n) p.2) (0,r) := by
  let F (p : ℝ × ℝ) := U p.1 n p.2
  have hMap : ContDiff ℝ 3 (fun p : ℝ × ℝ => (p.1,n,p.2)) := by fun_prop
  have hBase : ContDiffAt ℝ 3 (fun p : ℝ × Space3 × ℝ => U p.1 p.2.1 p.2.2)
      ((fun p : ℝ × ℝ => (p.1,n,p.2)) (0,r)) := matchedSky_joint_contDiffAt hU hn hr 3
  have hF : ContDiffAt ℝ 3 F (0,r) := by
    have hc := hBase.comp ((0 : ℝ),r) hMap.contDiffAt
    simpa only [F, Function.comp_def] using hc
  have hD := (hF.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))
  apply hD.congr_of_eventuallyEq
  filter_upwards [hF.eventually (by norm_num)] with p hp
  exact ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

/-- Differentiating the original affine acceleration in signed amplitude
gives two affine derivatives of the same displacement. -/
theorem matchedSky_accelerationDisplacement_hasDerivAt
    {c : Constants} {I : Band} {z : Amp} {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {n : Space3} (hn : 0 < ‖n‖)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun a => deriv (deriv (U a n)) r)
      (deriv (deriv (fun t => rayDisplacement U (n,t))) r) 0 := by
  let F (p : ℝ × ℝ) := deriv (U p.1 n) (r + p.2)
  have hMap : ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1,r+p.2)) := by fun_prop
  have hF : ContDiffAt ℝ 2 F (0,0) := by
    have h : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => deriv (U p.1 n) p.2)
        ((fun p : ℝ × ℝ => (p.1,r+p.2)) (0,0)) := by
      simpa only [add_zero] using matchedSky_velocity_contDiffAt hU hn hr
    exact h.comp (0,0) hMap.contDiffAt
  have h := mixedProductDerivative (x := (0 : ℝ)) (w := (1 : ℝ)) hF
  simp only [fderiv_apply_one_eq_deriv, F, deriv_comp_const_add, add_zero] at h
  have he : (fun s : ℝ => deriv (fun a => deriv (U a n) (r + s)) 0) =ᶠ[𝓝 0]
      (fun s => deriv (fun t => rayDisplacement U (n,t)) (r+s)) := by
    have hAdd : Continuous (fun s : ℝ => r+s) := continuous_const.add continuous_id
    have hNear : ∀ᶠ s : ℝ in 𝓝 0, 0 < r+s :=
      hAdd.continuousAt (x := (0 : ℝ)) (Ioi_mem_nhds (show 0 < r+0 by simpa only [add_zero]))
    filter_upwards [hNear] with s hs
    exact (matchedSky_affineDisplacement_hasDerivAt hU hn hs).deriv
  rw [he.deriv_eq, deriv_comp_const_add, add_zero] at h
  exact h


end QG.Scalar.Laboratory
