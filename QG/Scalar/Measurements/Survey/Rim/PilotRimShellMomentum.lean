import QG.Scalar.Measurements.Survey.Rim.PilotRimShellAction
import QG.Scalar.Geometry.Dirichlet.TensorMomentum
import QG.Geometry.Hamiltonian.VertexFields

/-! The fixed-auxiliary momentum block on a conformal slice. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian
open Filter MeasureTheory Matrix
open scoped Topology

open private graph_action_analyticAt from QG.Scalar.Geometry.Dirichlet.ReducedSlope
open private quadraticIntegral_deriv quadraticRate momentumRates from QG.Scalar.Geometry.Dirichlet.TensorMomentum

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

private theorem conformal_momentum_density (c : Constants) (H : DensityValues) (q : TT)
    (x : Space3) {ψ : ℝ} (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3)) :
    let M := c.kappa⁻¹ • tensorAt q x
    2 * densityRatePair c H (momentumRates M) (momentumRates M) =
      (1+H.lapseCorrection) * ψ^2 * (∑ i, ∑ j, q.val i j x * q.val i j x) := by
  intro M
  have ht : dot3 H.metric M = 0 := by
    rw [hH, dot3_scale, dot3_comm 1, trace_pair, show M.trace = 0 from by
      simp [M, tensorAt_trace]]
    ring
  have hm : H.metric * M * H.metric = ψ^8 • M := by
    rw [hH]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
    congr 1
    ring
  have hd : Real.sqrt H.metric.det = ψ^6 := by
    rw [hH, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      show (ψ ^ 4) ^ 3 = (ψ ^ 6) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hψ.le _)]
  simp only [densityRatePair, momentumRates, connectionOfRates, Pi.zero_apply, add_zero,
    sub_zero, zero_div, mul_zero, zero_mul, Finset.sum_const_zero, connFlux, connectionPair,
    metricLieOfRates, dot3, Matrix.of_apply]
  change 2 * ((1+H.lapseCorrection) * (c.gamma / Real.sqrt H.metric.det *
      (dot3 M (H.metric * M * H.metric) - dot3 H.metric M * dot3 H.metric M / 2))) = _
  rw [ht, hm, hd, dot3_comm M, dot3_scale, show dot3 M M = (c.kappa⁻¹)^2 *
      (∑ i, ∑ j, q.val i j x * q.val i j x) from by
        simp only [M, dot3, Matrix.smul_apply, smul_eq_mul, tensorAt, Matrix.of_apply,
          Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring]
  have hk : c.gamma * (c.kappa⁻¹)^2 = 1/2 := by
    rw [inv_pow, kappa_sq]
    field_simp [(gamma_pos c).ne']
  calc
    _ = (c.gamma * (c.kappa⁻¹)^2) * (2 * (1+H.lapseCorrection) * ψ^2 *
        (∑ i, ∑ j, q.val i j x * q.val i j x)) := by
          field_simp [hψ.ne']; ring
    _ = _ := by rw [hk]; ring

private theorem hessian_of_quadratic_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p v : E} (hF : AnalyticAt ℝ F p) {a b d : ℝ}
    (hEq : (fun t : ℝ => F (p+t • v)) =ᶠ[𝓝 0] fun t => a+t*b+t^2*d) :
    fderiv ℝ (fderiv ℝ F) p v v = 2*d := by
  let γ := fun t : ℝ => p + t • v
  have hLine (t : ℝ) : HasDerivAt γ v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p
  have hγ : γ 0 = p := by simp [γ]
  have hD := (hF.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hLine 0) hγ.symm)
  have hD' : HasDerivAt (fun t => fderiv ℝ F (γ t) v)
      (fderiv ℝ (fderiv ℝ F) p v v) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hD
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℝ F (γ t) :=
    ((hLine 0).continuousAt.tendsto.eventually (hγ.symm ▸ hF.eventually_analyticAt))
  have hDeriv : (fun t => fderiv ℝ F (γ t) v) =ᶠ[𝓝 0] fun t => b + 2*t*d := by
    filter_upwards [hnear, eventually_eventually_nhds.mpr hEq] with t ht he
    have hF' := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hLine t)
    have hP := ((((hasDerivAt_id' t).mul_const b).const_add a).fun_add
      (((hasDerivAt_id' t).pow 2).mul_const d))
    have he' : (fun s : ℝ => F (γ s)) =ᶠ[𝓝 t] fun s => a+s*b+s^2*d := he
    have hh := (hF'.congr_of_eventuallyEq he'.symm).unique hP
    simpa using hh
  have hP' : HasDerivAt (fun t : ℝ => b + 2*t*d) (2*d) 0 := by
    simpa only [mul_one] using ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const d).const_add b)
  exact (hD'.congr_of_eventuallyEq hDeriv.symm).unique hP'

/-- The free/free block of the actual stationary action is the weighted
physical TT momentum energy on a conformal slice. -/
theorem StationaryEnergy.rimShell_momentumFree {c : Constants} :
    ∃ r > (0 : ℝ), ∀ (B : StationaryEnergy c) {y : Amp}
      (_hy : inBall B.radius y) (_hs : SmoothEnergy y) (q : TT) (ψ : Function3),
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      (∀ x, 0 < ψ x) →
      (∀ x, spatialMetric c y (B.lift y) x = ψ x ^ 4 • (1 : Mat3)) →
      let p := coordinates 2 y
      let v := (coordinates 2 (energyData c ((0,0),(q,0))),0)
      fderiv ℝ (fderiv ℝ B.A) (p,B.w p) v v =
        ∫ x, (1+(B.lift y).2.1 x) * ψ x ^ 2 * (∑ i, ∑ j, q.val i j x * q.val i j x) := by
  obtain ⟨r,hr,hfinite⟩ := realizeAux_finite c
  refine ⟨r,hr,?_⟩
  intro B y hy hs q ψ hsmall hψ hmetric p v
  let u := energyData c ((0,0),(q,0))
  let w := B.w p
  let a := B.lift y
  let H := baseDensityValues c y a
  let D := baseDensityRates c y a
  let M := fun x => (labelDirection c ((0,0),(q,0)) x).momentum
  let E := fun x => momentumRates (M x)
  let A := fun x => densityRatePair c (H x) (D x) (D x)
  let L := fun x => densityRatePair c (H x) (D x) (E x) + densityRatePair c (H x) (E x) (D x)
  let Q := fun x => densityRatePair c (H x) (E x) (E x)
  let z := fun t : ℝ => Energy.data (y + t • u)
  have hdata (t : ℝ) : z t =
      { Energy.data y with p := fun i j => (Energy.data y).p i j + t • (q.val i j : Function3) } := by
    change Energy.data (y + t • energyData c ((0,0),(q,0))) = _
    rw [freeData_affine (hs 2)]
    simp [fields]
  have hh (t : ℝ) : (z t).metric c (Energy.potentials a) =
      (Energy.data y).metric c (Energy.potentials a) := by rw [hdata]; rfl
  have hp (t : ℝ) (x : Space3) :
      (z t).momentum c (Energy.potentials a) x = (D x).momentum + t • M x := by
    ext i j
    rw [hdata]
    simp only [Fields.momentum, Matrix.of_apply, D, baseDensityRates, densityRates,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M, labelDirection, freeDirection, fields,
      Pi.add_apply, Pi.smul_apply]
    ring
  have hD (t : ℝ) (x : Space3) :
      densityRates c (z t) (Energy.potentials a) (Energy.multipliers a) x =
        (D x).shiftBy (E x) t := by
    simp only [densityRates, DensityRates.shiftBy, hh, hp, D, baseDensityRates, E, momentumRates]
    rw [hdata]
    simp
  have hH (t : ℝ) (x : Space3) :
      densityValues c (z t) (Energy.potentials a) (Energy.multipliers a) x = H x := by
    simp only [densityValues, hh, H, baseDensityValues]
  have hu := CarrierLabels.smoothLabels c ((0,0),(q,0))
  have hsₐ := (B.constrained y hy hs).1
  have hregular (t : ℝ) : Energy.RegularPoint c (y + t • u) a := by
    have hstationary := Energy.regularPoint_of_stationary hsₐ hs
    refine regularPoint_of_smooth_fields (fun m => x_add (hs m) (x_smul t (hu m)))
      (fun f hf => (hsₐ.regular f hf).1) (fun x => ⟨?_,hstationary.lapse x⟩)
    rw [← Energy.metric_data, show Energy.data (y + t • u) = z t from rfl, hh]
    exact hstationary.positive x
  have hdensity (t : ℝ) : Energy.density c (y + t • u) 0 a =
      fun x => A x + t * L x + t ^ 2 * Q x := by
    funext x
    rw [Energy.density_eq_first (hregular t), Energy.source_off c _ _ _ _ rfl, add_zero,
      firstDensity_eq_ratePair]
    change densityRatePair c
      (densityValues c (z t) (Energy.potentials a) (Energy.multipliers a) x)
      (densityRates c (z t) (Energy.potentials a) (Energy.multipliers a) x)
      (densityRates c (z t) (Energy.potentials a) (Energy.multipliers a) x) = _
    rw [hH,hD,quadraticRate]
  have hball : inBall (min r (2*B.radius) - ‖w‖) y :=
    ⟨hy.1, lt_sub_iff_add_lt.mpr (lt_min hsmall (B.graph_in_action y hy))⟩
  have hf : ∀ᶠ t : ℝ in 𝓝 0, Energy.finite c (y + t • u) 0 a :=
    (energy_ray_ball hball (hu 2)).mono fun t ht =>
      hfinite _ _ (fun m => x_add (hs m) (x_smul t (hu m)))
        ((lt_sub_iff_add_lt.mp ht.2).trans_le (min_le_left _ _))
  have hi : ∀ᶠ t : ℝ in 𝓝 0, Integrable (fun x => A x + t * L x + t ^ 2 * Q x) :=
    hf.mono fun t ht => hdensity t ▸ (Energy.integral_density ht).1
  have hA : Integrable A := by simpa using hi.self_of_nhds
  have hL : Integrable L := (quadraticIntegral_deriv A L Q hi).1
  obtain ⟨d,hd,hpoint⟩ := Metric.mem_nhds_iff.mp hi
  let s := d/2
  have hs₀ : 0 < s := half_pos hd
  have hpoly := hpoint (show s ∈ Metric.ball (0 : ℝ) d from by
    change dist s 0 < d
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hs₀]
    exact half_lt_self hd)
  have hQ : Integrable Q := by
    convert (hpoly.sub (hA.add (hL.const_mul s))).div_const (s^2) using 1
    ext x
    change Q x = (A x + s * L x + s ^ 2 * Q x - (A x + s * L x)) / s^2
    field_simp [hs₀.ne']
    ring
  have heq : (fun t : ℝ => B.A ((p,w)+t • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => (∫ x,A x) + t*(∫ x,L x) + t^2*(∫ x,Q x) := by
    filter_upwards [hf, energy_ray_ball hball (hu 2)] with t ht hb
    have hc : ((p,w) : FieldInput) + t • v = (coordinates 2 (y + t • u),w) := by
      apply Prod.ext
      · exact (coordinates_add hy.1 (x_smul _ (hu 2)) |>.trans
          (congrArg (coordinates 2 y + ·) (coordinates_smul t (hu 2)))).symm
      · simp [v]
    rw [hc, B.action_recovery _ _ (fun m => x_add (hs m) (x_smul t (hu m)))
      ((lt_sub_iff_add_lt.mp hb.2).trans_le (min_le_right _ _))
      (fun f h => (hsₐ.regular f h).1)]
    change Energy.action c (y + t • u) 0 a = _
    rw [← (Energy.integral_density ht).2, hdensity]
    rw [integral_add (f := fun x => A x + t * L x) (g := fun x => t^2 * Q x)
      (hA.add (hL.const_mul t)) (hQ.const_mul (t^2)),
      integral_add (f := A) (g := fun x => t * L x) hA (hL.const_mul t),
      integral_const_mul, integral_const_mul]
  rw [hessian_of_quadratic_germ (graph_action_analyticAt B hy) heq, ← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hmetric' : (H x).metric = ψ x ^ 4 • (1 : Mat3) := by
    rw [show (H x).metric = (Energy.data y).metric c (Energy.potentials a) x from rfl,
      Energy.metric_data]
    exact hmetric x
  exact conformal_momentum_density c _ q x (hψ x) hmetric'


end QG.Scalar.Geometry.Dirichlet
