import QG.Scalar.BlackHoles.Barriers.RadialWaves.HorizonFactor
import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeSmooth

/-! Identification and analyticity of the potential in the advanced collar. -/

noncomputable section

open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

private theorem collar_shift_one {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) {r : ℝ} (hr : r ≤ 3) : b r = 1 := by
  linarith only [hb.2.2.2.1 r hr]

private theorem collar_metric_part {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) {p : Plane} (hp₀ : 0 < p.2) (hp₃ : p.2 < 3)
    (i j k : Idx) :
    part i (fun q => vacMetric 1 b q j k) p =
      if i = 1 ∧ j = 0 ∧ k = 0 then -(2 / p.2 ^ 2) else 0 := by
  let G : Base := fun q => !![-(1 - 2 / q.2), 1; 1, 0]
  have hloc : (fun q => vacMetric 1 b q j k) =ᶠ[𝓝 p] fun q => G q j k := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp₃)]
      with q hq
    simp [vacMetric, baseMetric, G, collar_shift_one hb (le_of_lt (show q.2 < 3 from hq))]
  have hrad : HasDerivAt (fun r : ℝ => 2 / r - 1) (-(2 / p.2 ^ 2)) p.2 := by
    convert ((hasDerivAt_inv hp₀.ne').const_mul (2 : ℝ)).sub_const 1 using 1
    · funext r
      rw [div_eq_mul_inv]
    · simp only [div_eq_mul_inv]
      ring
  have hD := hrad.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have he : fderiv ℝ (fun q : Plane => 2 / q.2 - 1) p =
      -(2 / p.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := hD.fderiv
  unfold part
  rw [hloc.fderiv_eq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [G, planeUnit, he]

private theorem radius_part (i : Idx) :
    part i (Prod.snd : Radial) = fun _ => if i = 0 then 0 else 1 := by
  funext q
  fin_cases i <;> simp [part, planeUnit, fderiv_snd]

theorem collar_radius_laplace {b : ℝ → ℝ}
    (hb : step (fun r => (1 - b r) / 2) 3 5) {p : Plane} (hp₀ : 0 < p.2) (hp₃ : p.2 < 3) :
    laplace (vacMetric 1 b) Prod.snd p = 2 / p.2 ^ 2 := by
  have hb₁ := collar_shift_one hb hp₃.le
  have hHess (j k : Idx) :
      Hess (vacMetric 1 b) Prod.snd p j k = -Γ₂ (vacMetric 1 b) p 1 j k := by
    simp only [Hess, Matrix.of_apply, radius_part]
    simp [part, Fin.sum_univ_two]
  simp [laplace, contraction, hHess, Γ₂, Fin.sum_univ_two, shifted_inverse hb, hb₁,
    collar_metric_part hb hp₀ hp₃]
  ring

theorem collarPotential_eq (i : ModeIndex) {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5)
    (p : Plane) (hp : p.2 ∈ Ioo (1.98 : ℝ) 3) :
    potential (fun _ => 1) i.type i.degree (vacMetric 1 b) Prod.snd p = collarPotential i p.2 := by
  have hp₀ : 0 < p.2 := by linarith only [hp.1]
  simp only [potential, one_mul, collarPotential, relative_radius_gradient hb,
    collar_radius_laplace hb hp₀ hp.2]
  rw [div_div, ← pow_succ]

theorem collarPotential_analytic (i : ModeIndex) :
    AnalyticOnNhd ℝ (collarPotential i) (Ioi 0) := by
  intro r hr
  have hr₀ : 0 < r := hr
  let f : ℝ → ℝ := fun t => 1 - 2 / t
  have hf : AnalyticAt ℝ f r := analyticAt_const.sub (analyticAt_const.div analyticAt_id hr₀.ne')
  have hf₁ : f r < 1 := by
    dsimp [f]
    linarith only [div_pos (by norm_num : (0 : ℝ) < 2) hr₀]
  have hE : AnalyticAt ℝ (fun t => eTerm i.type i.degree (f t)) r :=
    (relative_eTerm_analyticAt i hf₁).comp hf
  have hId : AnalyticAt ℝ (fun t : ℝ => t) r := analyticAt_id
  have hS : AnalyticAt ℝ (fun t : ℝ => if i.type = .scalar then 2/t^3 else 0) r := by
    by_cases hi : i.type = .scalar
    · simp only [hi, ite_true]
      exact analyticAt_const.div (hId.pow 3) (pow_ne_zero _ hr₀.ne')
    · simp only [hi, ite_false]
      exact analyticAt_const
  exact (hE.div (hId.pow 2) (pow_ne_zero _ hr₀.ne')).add hS

end QG.Scalar.Barriers
