import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrobeniusInitial
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Scaled
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

noncomputable section

open Complex Filter QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

/-- The translated Taylor variable on the tortoise line. -/
def leftCoord (k center x : ℝ) : ℂ := ((k * (radius x - 2) - center : ℝ) : ℂ)

theorem leftCoord_norm (k center x : ℝ) : ‖leftCoord k center x‖ = |k * (radius x - 2) - center| := by
  rw [leftCoord, Complex.norm_real, Real.norm_eq_abs]

/-- Lift the factored Taylor solution to the original wave on the tortoise line. -/
def leftWave (k center : ℝ) (d : ℕ → ℂ) (x : ℝ) : ℂ :=
  cis (k * x) * frobeniusSeries d (leftCoord k center x)

private def leftRadiusFactor (x : ℝ) : ℂ := 1 - 2 / (radius x : ℂ)

private theorem leftCoord_hasDerivAt (k center x : ℝ) :
    HasDerivAt (leftCoord k center) ((k : ℂ) * leftRadiusFactor x) x := by
  have hd := (((hasDerivAt_radius x).sub_const 2).const_mul k).sub_const center
  change HasDerivAt (fun y => ((k * (radius y - 2) - center : ℝ) : ℂ))
    ((k : ℂ) * leftRadiusFactor x) x
  simpa only [leftRadiusFactor, ofReal_mul, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat] using
    hd.ofReal_comp

private theorem leftRadiusFactor_hasDerivAt (x : ℝ) :
    HasDerivAt leftRadiusFactor (2 * leftRadiusFactor x / (radius x : ℂ) ^ 2) x := by
  have hr : (radius x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith [radius_gt x])
  have hd : HasDerivAt (fun y => (radius y : ℂ)) (leftRadiusFactor x) x := by
    simpa only [leftRadiusFactor, ofReal_sub, ofReal_one, ofReal_div, ofReal_ofNat] using
      (hasDerivAt_radius x).ofReal_comp
  convert (hasDerivAt_const x (1 : ℂ)).sub ((hd.fun_inv hr).const_mul 2) using 1
  · funext y
    simp [leftRadiusFactor, div_eq_mul_inv]
  · simp [div_eq_mul_inv]
    ring

private theorem left_analytic_of_step {d : ℕ → ℂ} {h : ℝ} {N : ℕ}
    (hh : 0 < h) (hstep : FrobeniusTailStep d (4 * h / 3) N) {z : ℂ} (hz : ‖z‖ < 4 * h / 3) :
    AnalyticAt ℂ (frobeniusSeries d) z := by
  obtain ⟨A, _, hb⟩ := frobenius_scaled_bound_all hh hstep
  exact frobenius_analytic (by positivity) hb hz

private theorem left_profile_deriv {k center x : ℝ} {F : ℂ → ℂ}
    (hf : AnalyticAt ℂ F (leftCoord k center x)) :
    HasDerivAt (fun y => F (leftCoord k center y))
      ((k : ℂ) * leftRadiusFactor x * deriv F (leftCoord k center x)) x := by
  simpa only [Function.comp_def, mul_comm (deriv F (leftCoord k center x))] using
    hf.differentiableAt.hasDerivAt.comp x (leftCoord_hasDerivAt k center x)

theorem leftWave_deriv {k center x h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hh : 0 < h) (hstep : FrobeniusTailStep d (4 * h / 3) N)
    (hx : ‖leftCoord k center x‖ < 4 * h / 3) :
    HasDerivAt (leftWave k center d)
      (cis (k * x) * (I * k * frobeniusSeries d (leftCoord k center x) +
        (k : ℂ) * (1 - 2 / (radius x : ℂ)) * deriv (frobeniusSeries d) (leftCoord k center x))) x := by
  have hf := left_profile_deriv (left_analytic_of_step hh hstep hx)
  unfold leftWave
  convert (hasDerivAt_cis k x).mul hf using 1
  unfold leftRadiusFactor
  ring

private theorem left_factored_radial {k center a c h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hk : 0 < k) (hc : 0 ≤ center) (ha : 0 ≤ a) (hh : 0 < h) (hN : 3 ≤ N)
    (hrec : (frobeniusCoefficients k center a c).recurrence d)
    (hcheck : FrobeniusCheck k center a c h N) {x : ℝ} (hx : ‖leftCoord k center x‖ < 4 * h / 3) :
    let v := leftCoord k center x
    let r : ℂ := radius x
    (k : ℂ) ^ 2 * leftRadiusFactor x * deriv (deriv (frobeniusSeries d)) v +
      (2 * k / r ^ 2 + 2 * I * k ^ 2) * deriv (frobeniusSeries d) v -
      (a / r ^ 2 + 2 * c / r ^ 3) * frobeniusSeries d v = 0 := by
  let r : ℂ := radius x
  let z : ℂ := (k : ℂ) * (r - 2)
  let w : ℂ := (k : ℂ) * r
  let v := leftCoord k center x
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hr : r ≠ 0 := ofReal_ne_zero.mpr (by linarith [radius_gt x])
  have hz : (center : ℂ) + v = z := by
    simp only [v, leftCoord, z, r, ofReal_sub, ofReal_mul, ofReal_ofNat]
    ring
  have hw : z + 2 * (k : ℂ) = w := by dsimp [z, w]; ring
  have hp : z * w ^ 2 / ((k : ℂ) * r ^ 3) = (k : ℂ) ^ 2 * leftRadiusFactor x := by
    unfold leftRadiusFactor
    change z * w ^ 2 / ((k : ℂ) * r ^ 3) = (k : ℂ) ^ 2 * (1 - 2 / r)
    dsimp [z, w]
    field_simp
  have hq : (2 * k * w + 2 * I * w ^ 3) / ((k : ℂ) * r ^ 3) =
      2 * k / r ^ 2 + 2 * I * (k : ℂ) ^ 2 := by
    dsimp [w]
    field_simp
  have hu : (a * w + 2 * c * k) / ((k : ℂ) * r ^ 3) = a / r ^ 2 + 2 * (c : ℂ) / r ^ 3 := by
    dsimp [w]
    field_simp
  have hpoly := (frobenius_factored_step hk hc ha hh hN hrec hcheck hx).2
  change ((center : ℂ) + v) * ((center : ℂ) + v + 2 * k) ^ 2 *
    deriv (deriv (frobeniusSeries d)) v +
    (2 * k * ((center : ℂ) + v + 2 * k) + 2 * I * ((center : ℂ) + v + 2 * k) ^ 3) *
      deriv (frobeniusSeries d) v -
    (a * ((center : ℂ) + v + 2 * k) + 2 * c * k) * frobeniusSeries d v = 0 at hpoly
  rw [hz, hw] at hpoly
  have hs := congrArg (fun p : ℂ => p / ((k : ℂ) * r ^ 3)) hpoly
  rw [sub_div, add_div, mul_div_right_comm (z * w ^ 2), mul_div_right_comm (2 * k * w + 2 * I * w ^ 3),
    mul_div_right_comm (a * w + 2 * c * k), hp, hq, hu, zero_div] at hs
  exact hs

theorem leftWave_second_deriv {k center a c h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hk : 0 < k) (hc : 0 ≤ center) (ha : 0 ≤ a) (hh : 0 < h) (hN : 3 ≤ N)
    (hrec : (frobeniusCoefficients k center a c).recurrence d)
    (hcheck : FrobeniusCheck k center a c h N) {x : ℝ} (hx : ‖leftCoord k center x‖ < 4 * h / 3) :
    HasDerivAt (deriv (leftWave k center d))
      (((radialPotential a (2 * c) x : ℂ) - (k : ℂ) ^ 2) * leftWave k center d x) x := by
  let F := frobeniusSeries d
  let v := leftCoord k center
  let b := leftRadiusFactor
  let r : ℂ := radius x
  let p (y : ℝ) := cis (k * y) * (I * k * F (v y) + (k : ℂ) * b y * deriv F (v y))
  have hstep := frobenius_tailStep_of_check hk hc ha hh hN hrec hcheck
  have hs : ∀ᶠ y in 𝓝 x, ‖v y‖ < 4 * h / 3 := by
    exact ((leftCoord_hasDerivAt k center x).continuousAt.norm).tendsto.eventually
      (eventually_lt_nhds hx)
  have he : deriv (leftWave k center d) =ᶠ[𝓝 x] p := by
    filter_upwards [hs] with y hy
    exact (leftWave_deriv hh hstep hy).deriv
  have hf := (frobenius_factored_step hk hc ha hh hN hrec hcheck hx).1
  have hfd : HasDerivAt (fun y => F (v y)) ((k : ℂ) * b x * deriv F (v x)) x :=
    left_profile_deriv hf
  have hfd₁ : HasDerivAt (fun y => deriv F (v y))
      ((k : ℂ) * b x * deriv (deriv F) (v x)) x :=
    left_profile_deriv hf.deriv
  have hbd := (leftRadiusFactor_hasDerivAt x).const_mul (k : ℂ)
  have hd := (hasDerivAt_cis k x).mul ((hfd.const_mul (I * k)).add (hbd.mul hfd₁))
  have hscaled := left_factored_radial hk hc ha hh hN hrec hcheck hx
  change (k : ℂ) ^ 2 * b x * deriv (deriv F) (v x) +
    (2 * k / r ^ 2 + 2 * I * k ^ 2) * deriv F (v x) -
    (a / r ^ 2 + 2 * c / r ^ 3) * F (v x) = 0 at hscaled
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  change I * k * cis (k * x) * (I * k * F (v x) + (k : ℂ) * b x * deriv F (v x)) +
    cis (k * x) * (I * k * ((k : ℂ) * b x * deriv F (v x)) +
      ((k : ℂ) * (2 * b x / r ^ 2) * deriv F (v x) +
        (k : ℂ) * b x * ((k : ℂ) * b x * deriv (deriv F) (v x)))) = _
  have hv : (radialPotential a (2 * c) x : ℂ) = b x * (a / r ^ 2 + 2 * c / r ^ 3) := by
    simp only [radialPotential, r, b, leftRadiusFactor, ofReal_mul, ofReal_add, ofReal_sub,
      ofReal_div, ofReal_one, ofReal_ofNat, ofReal_pow]
  rw [hv]
  change _ = (b x * (a / r ^ 2 + 2 * c / r ^ 3) - (k : ℂ) ^ 2) * (cis (k * x) * F (v x))
  linear_combination cis (k * x) * b x * hscaled +
    (cis (k * x) * F (v x) * (k : ℂ) ^ 2) * Complex.I_sq

theorem leftWave_equation {k center a c h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hk : 0 < k) (hc : 0 ≤ center) (ha : 0 ≤ a) (hh : 0 < h) (hN : 3 ≤ N)
    (hrec : (frobeniusCoefficients k center a c).recurrence d)
    (hcheck : FrobeniusCheck k center a c h N) {x : ℝ}
    (hx : ‖leftCoord k center x‖ < 4 * h / 3) :
    deriv (deriv (leftWave k center d)) x =
      ((radialPotential a (2 * c) x : ℂ) - (k : ℂ) ^ 2) * leftWave k center d x :=
  (leftWave_second_deriv hk hc ha hh hN hrec hcheck hx).deriv

theorem leftWave_contDiffAt {k center x h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hh : 0 < h) (hstep : FrobeniusTailStep d (4 * h / 3) N)
    (hx : ‖leftCoord k center x‖ < 4 * h / 3) : ContDiffAt ℝ 2 (leftWave k center d) x := by
  have hr : ContDiff ℝ 2 radius := contDiff_radius.of_le (by norm_num)
  have hL : ContDiff ℝ 2 (fun y => k * (radius y - 2) - center) :=
    (contDiff_const.mul (hr.sub contDiff_const)).sub contDiff_const
  have hC : ContDiff ℝ 2 (leftCoord k center) := ofRealCLM.contDiff.comp hL
  have hF : ContDiffAt ℝ 2 (frobeniusSeries d) (leftCoord k center x) :=
    (left_analytic_of_step hh hstep hx).contDiffAt.restrict_scalars ℝ
  have hE : ContDiff ℝ 2 (fun y => cis (k * y)) := by
    unfold cis
    have harg : ContDiff ℝ 2 (fun y => ((k * y : ℝ) : ℂ)) :=
      ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.mul harg).cexp
  exact hE.contDiffAt.mul (hF.comp x hC.contDiffAt)

theorem leftCoord_atBot (k : ℝ) : Tendsto (leftCoord k 0) atBot (𝓝 0) := by
  have hr := ((tendsto_radius_atBot.sub_const 2).const_mul k).sub_const 0
  have ht := (continuous_ofReal.tendsto (k * (2 - 2) - 0)).comp hr
  change Tendsto (fun x => ((k * (radius x - 2) - 0 : ℝ) : ℂ)) atBot (𝓝 0)
  simpa only [Function.comp_def, sub_self, mul_zero, sub_zero, ofReal_zero] using ht

private theorem leftRadiusFactor_atBot : Tendsto leftRadiusFactor atBot (𝓝 0) := by
  have hd := (tendsto_const_nhds (x := (2 : ℝ)) (f := atBot)).div tendsto_radius_atBot two_ne_zero
  have ht := (continuous_ofReal.tendsto (1 - 2 / 2)).comp
    ((tendsto_const_nhds (x := (1 : ℝ)) (f := atBot)).sub hd)
  change Tendsto (fun x => 1 - 2 / (radius x : ℂ)) atBot (𝓝 0)
  simpa only [Function.comp_def, Pi.div_apply, ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat,
    show (2 : ℂ) / 2 = 1 by norm_num, sub_self] using ht

theorem leftWave_asymptote {k h : ℝ} {N : ℕ} {d : ℕ → ℂ}
    (hh : 0 < h) (hstep : FrobeniusTailStep d (4 * h / 3) N) (hd₀ : d 0 = 1) :
    asymptote (leftWave k 0 d) k atBot 1 0 := by
  let F := frobeniusSeries d
  let v := leftCoord k 0
  let p (x : ℝ) := cis (k * x)
  let E (x : ℝ) := leftWave k 0 d x - p x
  have hzero : (0 : ℂ) ∈ Metric.ball 0 (4 * h / 3) := Metric.mem_ball_self (by positivity)
  have hv := leftCoord_atBot k
  have hf₀ : AnalyticAt ℂ F 0 := left_analytic_of_step hh hstep (mem_ball_zero_iff.mp hzero)
  have hf : Tendsto (fun x => F (v x)) atBot (𝓝 1) := by
    have H := hf₀.continuousAt.tendsto.comp hv
    change Tendsto (fun x => F (v x)) atBot (𝓝 (frobeniusSeries d 0)) at H
    simpa only [frobeniusSeries_zero, hd₀] using H
  have hf₁ : Tendsto (fun x => deriv F (v x)) atBot (𝓝 (deriv F 0)) :=
    hf₀.deriv.continuousAt.tendsto.comp hv
  have hs : ∀ᶠ x in atBot, ‖v x‖ < 4 * h / 3 := by
    simpa only [dist_zero_right, v] using hv.eventually (Metric.isOpen_ball.mem_nhds hzero)
  have hp : IsBoundedUnder (· ≤ ·) atBot (norm ∘ p) :=
    isBoundedUnder_of ⟨1, fun x => by simp [p, norm_cis]⟩
  have hfErr : Tendsto (fun x => F (v x) - 1) atBot (𝓝 0) := by
    simpa only [sub_self] using hf.sub_const 1
  have hfDerivErr : Tendsto (fun x =>
      I * (k : ℂ) * (F (v x) - 1) + (k : ℂ) * leftRadiusFactor x * deriv F (v x)) atBot (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_add] using
      (hfErr.const_mul (I * (k : ℂ))).add ((leftRadiusFactor_atBot.const_mul (k : ℂ)).mul hf₁)
  have he : E = fun x => p x * (F (v x) - 1) := by
    funext x
    simp only [E, p, leftWave, F, v, mul_sub, mul_one]
  have hed : deriv E =ᶠ[atBot] fun x =>
      p x * (I * k * (F (v x) - 1) + (k : ℂ) * leftRadiusFactor x * deriv F (v x)) := by
    filter_upwards [hs] with x hx
    have H := ((leftWave_deriv hh hstep hx).sub (hasDerivAt_cis k x)).deriv
    change deriv E x = _ at H
    rw [H]
    change _ = cis (k * x) * (I * k * (F (v x) - 1) + (k : ℂ) *
      (1 - 2 / (radius x : ℂ)) * deriv F (v x))
    change cis (k * x) * (I * k * F (v x) + (k : ℂ) *
      (1 - 2 / (radius x : ℂ)) * deriv F (v x)) - I * k * cis (k * x) = _
    ring
  unfold asymptote
  simp only [one_mul, zero_mul, sub_zero]
  change Tendsto E atBot (𝓝 0) ∧ Tendsto (deriv E) atBot (𝓝 0)
  exact ⟨he ▸ isBoundedUnder_le_mul_tendsto_zero hp hfErr,
    (isBoundedUnder_le_mul_tendsto_zero hp hfDerivErr).congr' hed.symm⟩

end QG.Scalar.Barriers
