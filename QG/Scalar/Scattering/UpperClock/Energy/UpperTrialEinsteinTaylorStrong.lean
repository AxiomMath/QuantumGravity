import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorBounds
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
import QG.Scalar.Geometry.Dirichlet.StrongBranch

/-! A common strong radius for the literal finite Einstein Taylor lists. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private trialFreeColumnEnergy_analytic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylor

private def trialDeweightSymbol (k : Space3) : ℂ := (((bracket k ^ 2)⁻¹ : ℝ) : ℂ)

private theorem trialDeweightSymbol_measurable : Measurable trialDeweightSymbol := by
  unfold trialDeweightSymbol bracket
  fun_prop

private theorem trialDeweightSymbol_bound (k : Space3) : ‖trialDeweightSymbol k‖ ≤ 1 := by
  have h : 1 ≤ bracket k := by
    unfold bracket
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  rw [trialDeweightSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

/-- The bounded map from strong to unweighted Fourier coordinates has no
stage restriction. -/
def trialDeweightCoordinates : Phase →L[ℝ] Phase :=
  mulPhase trialDeweightSymbol_measurable trialDeweightSymbol_bound

theorem trialDeweightCoordinates_physical {y : Amp} (hy : X 2 y) :
    trialDeweightCoordinates (coordinates 2 y) = coordinates 0 y := by
  have h0 := trialAmplitude_x_zero (amplitude_norm_of_X hy).1
  funext i
  apply Lp.ext
  filter_upwards [mulPhase_ae trialDeweightSymbol_measurable trialDeweightSymbol_bound (coordinates 2 y) i,
    coordinates_ae hy i, coordinates_ae h0 i] with k hm hp hq
  dsimp only [trialDeweightCoordinates]
  rw [hm, hp, hq]
  have hk : 0 < bracket k := by unfold bracket; positivity
  simp only [trialDeweightSymbol, xWeight, weightedAmp, pow_zero, one_smul, Pi.smul_apply,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ hk.ne'),
    Complex.ofReal_one, one_mul]

/-- The stationary remainder with the actual inverse shear, in the common
strong chart. The free term is first deweighted. -/
def trialEinsteinStrongRemainder (c : Constants) (z : Phase) : ℝ :=
  (einsteinStationary c).e (z - trialEinsteinStrongShear c z z) -
    trialFreeColumnEnergy (trialDeweightCoordinates z)

theorem trialEinsteinStrongRemainder_analytic (c : Constants) :
    AnalyticAt ℝ (trialEinsteinStrongRemainder c) 0 := by
  let Q := fun z : Phase => z - trialEinsteinStrongShear c z z
  have hQ : AnalyticAt ℝ Q 0 := analyticAt_id.sub
    (((trialEinsteinStrongShear c).analyticAt_bilinear (0, 0)).comp
      (f := fun z : Phase => (z, z)) (analyticAt_id.prod analyticAt_id))
  have hQ₀ : Q 0 = 0 := by simp [Q]
  have hE := (einsteinStationary c).energy_analytic 0
    (mem_ball_self (einsteinStationary c).positive)
  have hFree := (trialFreeColumnEnergy_analytic (trialDeweightCoordinates 0)).comp
    (f := (trialDeweightCoordinates : Phase → Phase)) (trialDeweightCoordinates.analyticAt 0)
  exact (hE.comp_of_eq hQ hQ₀).sub hFree

private theorem trialFreeColumnEnergy_smul (t : ℝ) (v : Phase) :
    trialFreeColumnEnergy (t • v) = t ^ 2 * trialFreeColumnEnergy v := by
  simp only [trialFreeColumnEnergy, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

private theorem trialStationaryVacuumSlope {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) {v : Amp} (hv : X 2 v) : fderiv ℝ B.e 0 (coordinates 2 v) = 0 := by
  have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  have hg := (strongVacuum (c := c) (E := B.E) (grad := G.grad) G.positive (G.grad_X 0)
    (fun z hz hy => B.agrees z hz ⟨hy.1, hy.2.trans_le G.subset⟩)
    (fun z => G.slope h0 (Canonical.CarrierLabels.smoothLabels c z 2))).2
  have hd := G.slope_eq h0 hv
  rw [coordinates_zero, realFrame_pair_congr hg EventuallyEq.rfl] at hd
  simpa [pairAmp] using hd

private theorem trialStationaryVacuumCurvature {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) {y : Amp} (hy : X 2 y) :
    fderiv ℝ (fderiv ℝ B.e) 0 (coordinates 2 y) (coordinates 2 y) =
      2 * trialFreeColumnEnergy (coordinates 0 y) := by
  have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  have h := G.hessian_eq h0 hy hy
  rw [coordinates_zero, realFrame_pair_congr (G.linearization_zero y hy) EventuallyEq.rfl,
    ← trialFreeColumnEnergy_physical (amplitude_norm_of_X hy).1] at h
  exact h

/-- The selected stationary remainder has no terms through degree two on
the physical strong phase. The inverse shear changes the quadratic path
but its additional second variation is paired with the zero vacuum slope. -/
theorem trialEinsteinStrongRemainder_normalized (c : Constants) {y : Amp} (hy : X 2 y)
    (n : ℕ) (hn : n < 3) :
    iteratedFDeriv ℝ n (trialEinsteinStrongRemainder c) 0 (fun _ => coordinates 2 y) = 0 := by
  let B := einsteinStationary c
  let G := Classical.choice (phaseGradient_exists B)
  let x := coordinates 2 y
  let w := trialEinsteinStrongRiesz c (trialStrongWhiteInput x) (trialStrongWhiteInput x)
  let s := trialEinsteinStrongShear c x x
  let e := trialFreeColumnEnergy (coordinates 0 y)
  let q (t : ℝ) := t • x - t ^ 2 • s
  let Q (t : ℝ) := x - (2 * t) • s
  let f (t : ℝ) := B.e (q t) - t ^ 2 * e
  have hray : (fun t : ℝ => trialEinsteinStrongRemainder c (t • x)) = f := by
    funext t
    simp [trialEinsteinStrongRemainder, map_smul, smul_smul, pow_two, x, s, q, f, B, e,
      trialFreeColumnEnergy_smul, trialDeweightCoordinates_physical hy]
  have hs : coordinates 2 (trialEnergyConfiguration w) = s := trialEnergyConfiguration_coordinates w
  have hxs : fderiv ℝ B.e 0 x = 0 := trialStationaryVacuumSlope G hy
  have hss : fderiv ℝ B.e 0 s = 0 := by
    rw [← hs]
    exact trialStationaryVacuumSlope G (trialEnergyConfiguration_X w)
  have hxx : fderiv ℝ (fderiv ℝ B.e) 0 x x = 2 * e := trialStationaryVacuumCurvature G hy
  have hq (t : ℝ) : HasDerivAt q (Q t) t := by
    simpa [q, Q, Pi.sub_def] using ((hasDerivAt_id' t).smul_const x).sub
      ((hasDerivAt_pow 2 t).smul_const s)
  have hq₀ : q 0 = 0 := by simp [q]
  have hQ₀ : Q 0 = x := by simp [Q]
  have hQ : HasDerivAt Q ((-2 : ℝ) • s) 0 := by
    simpa [Q, neg_smul] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).smul_const s).const_sub x
  have hEa : AnalyticAt ℝ B.e 0 := B.energy_analytic 0 (mem_ball_self B.positive)
  have hEn : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℝ B.e (q t) := by
    have hcont := (hq 0).continuousAt
    have h := hcont.tendsto
    rw [hq₀] at h
    exact h.eventually hEa.eventually_analyticAt
  have hfd (t : ℝ) (ht : AnalyticAt ℝ B.e (q t)) :
      HasDerivAt f (fderiv ℝ B.e (q t) (Q t) - 2 * t * e) t := by
    simpa [f, Pi.sub_def, Function.comp_def] using
      (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hq t)).sub
      ((hasDerivAt_pow 2 t).mul_const e)
  have hfirst : HasDerivAt f 0 0 := by
    have h := hfd 0 (hq₀.symm ▸ hEa)
    simpa only [hq₀, hQ₀, hxs, mul_zero, zero_mul, sub_zero] using h
  have hsecond : HasDerivAt (deriv f) 0 0 := by
    have houter := hEa.fderiv.differentiableAt.hasFDerivAt
    have hcomp := houter.comp_hasDerivAt_of_eq 0 (hq 0) hq₀.symm
    have hpair := hcomp.clm_apply hQ
    have hsub := hpair.sub (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const e)
    have hx0 : fderiv ℝ B.e 0 ((-2 : ℝ) • s) = 0 := by rw [map_smul, hss, smul_zero]
    have hd : HasDerivAt (fun t => fderiv ℝ B.e (q t) (Q t) - 2 * t * e) 0 0 := by
      simpa [hq₀, hQ₀, hxx, hx0, hss, add_comm, Pi.sub_def] using hsub
    apply hd.congr_of_eventuallyEq
    filter_upwards [hEn] with t ht
    exact (hfd t ht).deriv
  rw [← QG.Geometry.iteratedDeriv_ray (trialEinsteinStrongRemainder_analytic c), hray]
  interval_cases n
  · simp [f, q, B.energy_zero]
  · simpa only [iteratedDeriv_one] using hfirst.deriv
  · simpa only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero] using hsecond.deriv

/-- The value bound is simultaneous in the physical strong ball and in
all finite Taylor degrees, independently of the support radius. -/
theorem trialEinsteinTaylorCutoff_strongBound (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (R : ℝ) (N : ℕ) {y : Amp}, X 2 y → xNorm 2 y ≤ r →
      (∀ᵐ k ∂volume, k ∉ closedBall (0 : Space3) R → y k = 0) →
      |trialTaylorCutoff (trialEinsteinRemainder c (trialEinsteinStrongShear c)
        (trialStrongCoordinates R)) N (coordinates 0 y)| ≤ C * xNorm 2 y ^ 3 := by
  obtain ⟨r, C, hr, hC, h⟩ := trialTaylorCutoff_uniform (trialEinsteinStrongRemainder_analytic c)
  refine ⟨r / 2, 2 * C / r ^ 3, half_pos hr, by positivity, ?_⟩
  intro R N y hy hy' hs
  let S := trialEinsteinStrongShear c
  let W := trialStrongCoordinates R
  let x := coordinates 2 y
  let v := coordinates 0 y
  have hbase : W v = x := trialStrongCoordinates_physical
    (trialAmplitude_x_zero (amplitude_norm_of_X hy).1) hy hs
  have hEq : (fun t : ℝ => trialEinsteinRemainder c S W (t • v)) =
      fun t : ℝ => trialEinsteinStrongRemainder c (t • x) := by
    funext t
    simp [trialEinsteinRemainder, trialEinsteinStrongRemainder, map_smul, hbase,
      show trialDeweightCoordinates x = v from trialDeweightCoordinates_physical hy, S]
  have hCut : trialTaylorCutoff (trialEinsteinRemainder c S W) N v =
      trialTaylorCutoff (trialEinsteinStrongRemainder c) N x := by
    unfold trialTaylorCutoff
    apply Finset.sum_congr rfl
    intro n _
    rw [← QG.Geometry.iteratedDeriv_ray (trialEinsteinRemainder_analytic c S W),
      ← QG.Geometry.iteratedDeriv_ray (trialEinsteinStrongRemainder_analytic c), hEq]
  have hx : ‖x‖ ≤ xNorm 2 y := coordinates_norm_le_xNorm hy
  rw [hCut, ← Real.norm_eq_abs]
  refine (h x 3 N (hx.trans hy') (fun n hn => trialEinsteinStrongRemainder_normalized c hy n hn)).trans ?_
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
  gcongr

end QG.Scalar.Scattering
