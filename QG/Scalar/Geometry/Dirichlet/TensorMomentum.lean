import QG.Scalar.Geometry.Dirichlet.TensorRay
import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.Dirichlet.ReducedSlope
import QG.Scalar.Geometry.Dirichlet.ScalarEquation
import QG.Canonical.EnergyDifferences
import QG.Geometry.Hamiltonian.LabelDirection

/-! The free tensor momentum variation on the actual stationary action. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private theorem quadraticIntegral_deriv (A L Q : Function3)
    (hi : ∀ᶠ t : ℝ in 𝓝 0, Integrable (fun x => A x + t * L x + t ^ 2 * Q x)) :
    Integrable L ∧
      HasDerivAt (fun t : ℝ => ∫ x, A x + t * L x + t ^ 2 * Q x) (∫ x, L x) 0 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hi
  let u := r / 2
  have hu : 0 < u := half_pos hr
  have hur : u < r := half_lt_self hr
  have h0 := h (Metric.mem_ball_self hr)
  have hpos := h (show u ∈ Metric.ball (0 : ℝ) r by
    simpa [Real.dist_eq, abs_of_pos hu] using hur)
  have hneg := h (show -u ∈ Metric.ball (0 : ℝ) r by
    simpa [Real.dist_eq, abs_of_pos hu] using hur)
  have hA : Integrable A := by simpa using h0
  have hL : Integrable L := by
    convert (hpos.sub hneg).div_const (2 * u) using 1
    ext x
    change L x = ((A x + u * L x + u ^ 2 * Q x) -
      (A x + -u * L x + (-u) ^ 2 * Q x)) / (2 * u)
    field_simp [hu.ne']
    ring
  have hQ : Integrable Q := by
    convert ((hpos.add hneg).sub (hA.const_mul 2)).div_const (2 * u ^ 2) using 1
    ext x
    change Q x = ((A x + u * L x + u ^ 2 * Q x) +
      (A x + -u * L x + (-u) ^ 2 * Q x) - 2 * A x) / (2 * u ^ 2)
    field_simp [hu.ne']
    ring
  have hpoly (t : ℝ) :
      (∫ x, A x + t * L x + t ^ 2 * Q x) =
        (∫ x, A x) + t * (∫ x, L x) + t ^ 2 * (∫ x, Q x) := by
    calc
      _ = (∫ x, A x + t * L x) + (∫ x, t ^ 2 * Q x) :=
        integral_add (f := fun x => A x + t * L x) (g := fun x => t ^ 2 * Q x)
          (hA.add (hL.const_mul t)) (hQ.const_mul (t ^ 2))
      _ = _ := by rw [integral_add (f := A) (g := fun x => t * L x) hA (hL.const_mul t), integral_const_mul, integral_const_mul]
  simp_rw [hpoly]
  refine ⟨hL,?_⟩
  simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x, L x)).const_add
    (∫ x, A x)).fun_add (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∫ x, Q x)))

private theorem quadraticRate (c : Constants) (H : DensityValues) (D E : DensityRates) (t : ℝ) :
    densityRatePair c H (D.shiftBy E t) (D.shiftBy E t) =
      densityRatePair c H D D + t * (densityRatePair c H D E + densityRatePair c H E D) +
        t ^ 2 * densityRatePair c H E E := by
  simp only [densityRatePair_expand, DensityRates.entry_shiftBy]
  have h (i j : RateIndex) :
      rateEntry c H i j * (D.entry i + t * E.entry i) * (D.entry j + t * E.entry j) =
        rateEntry c H i j * D.entry i * D.entry j +
          t * (rateEntry c H i j * D.entry i * E.entry j +
            rateEntry c H i j * E.entry i * D.entry j) +
          t ^ 2 * (rateEntry c H i j * E.entry i * E.entry j) := by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]

private def momentumRates (M : Mat3) : DensityRates := ⟨0,M,0,0,0,0⟩

private theorem momentum_cross (c : Constants) (H : DensityValues) (D : DensityRates)
    (M : Mat3) (hh : H.metric.IsSymm) :
    densityRatePair c H D (momentumRates M) + densityRatePair c H (momentumRates M) D =
      dot3 ((1 + H.lapseCorrection) • speed c.gamma H.metric D.momentum +
        metricLieOfRates H D) M := by
  have hmove : dot3 D.momentum (H.metric * M * H.metric) =
      dot3 (H.metric * D.momentum * H.metric) M := by
    rw [dot3_mul_right, dot3_mul_left, hh.eq, Matrix.mul_assoc]
  have hzero (A : Mat3) : dot3 (Matrix.of (fun _ _ : Axis => (0 : ℝ))) A = 0 := by
    simp [dot3]
  simp only [densityRatePair, momentumRates, connectionOfRates, Pi.zero_apply, add_zero,
    sub_zero, zero_div, mul_zero, zero_mul, Finset.sum_const_zero, connFlux,
    connectionPair, metricLieOfRates, dot3_add_left, dot3_scale, speed, dot3_sub_left,
    hmove, hzero, add_zero]
  rw [dot3_comm M (H.metric * D.momentum * H.metric)]
  ring

/-- The derivative in any Schwartz TT momentum direction, with the
normalization of the canonical slice and with the auxiliary fields fixed. -/
theorem tensor_momentum_deriv (c : Constants) :
    ∃ r > 0, ∀ {y : Amp} {p : Auxiliary 2}, SmoothEnergy y →
      Energy.Stationary c y 0 (realizeAux p) → xNorm 2 y + ‖p‖ < r → ∀ q : TT,
      let a := realizeAux p
      let X := generator c (Energy.data y) (Energy.potentials a) (1+a.2.1) a.2.2
      let M := fun x => (labelDirection c ((0,0),(q,0)) x).momentum
      Integrable (fun x => dot3 (X x).metric (M x)) ∧
        HasDerivAt (fun t : ℝ => Energy.action c (y + t • energyData c ((0,0),(q,0))) 0 a)
          (∫ x, dot3 (X x).metric (M x)) 0 := by
  obtain ⟨r,hr,hfinite⟩ := realizeAux_finite c
  refine ⟨r,hr,?_⟩
  intro y p hy ha hsmall q a X M
  let v := energyData c ((0,0),(q,0))
  let z := fun t : ℝ => Energy.data (y + t • v)
  let H := fun x => densityValues c (Energy.data y) (Energy.potentials a) (Energy.multipliers a) x
  let D := fun x => densityRates c (Energy.data y) (Energy.potentials a) (Energy.multipliers a) x
  let A := fun x => densityRatePair c (H x) (D x) (D x)
  let L := fun x => dot3 (X x).metric (M x)
  let Q := fun x => densityRatePair c (H x) (momentumRates (M x)) (momentumRates (M x))
  have hdata (t : ℝ) : z t =
      { Energy.data y with p := fun i j => (Energy.data y).p i j + t • (q.val i j : Function3) } := by
    rw [show z t = Energy.data (y + t • energyData c ((0,0),(q,0))) from rfl, freeData_affine (hy 2)]
    simp [fields]
  have hh (t : ℝ) : (z t).metric c (Energy.potentials a) =
      (Energy.data y).metric c (Energy.potentials a) := by rw [hdata]; rfl
  have hp (t : ℝ) (x : Space3) :
      (z t).momentum c (Energy.potentials a) x = (D x).momentum + t • M x := by
    ext i j
    rw [hdata]
    simp only [Fields.momentum, Matrix.of_apply, D, densityRates, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, M, labelDirection, freeDirection, fields, Pi.add_apply, Pi.smul_apply]
    ring
  have hD (t : ℝ) (x : Space3) :
      densityRates c (z t) (Energy.potentials a) (Energy.multipliers a) x =
        (D x).shiftBy (momentumRates (M x)) t := by
    simp only [densityRates, DensityRates.shiftBy, hh, hp, D, momentumRates]
    rw [hdata]
    simp
  have hH (t : ℝ) (x : Space3) :
      densityValues c (z t) (Energy.potentials a) (Energy.multipliers a) x = H x := by
    simp only [densityValues, hh, H]
  have hsym (x : Space3) : (H x).metric.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp ((Energy.regularPoint_of_stationary ha hy).positive x).1
  have hL (x : Space3) :
      densityRatePair c (H x) (D x) (momentumRates (M x)) +
        densityRatePair c (H x) (momentumRates (M x)) (D x) = L x := by
    rw [momentum_cross c _ _ _ (hsym x)]
    rfl
  have hv := CarrierLabels.smoothLabels c ((0,0),(q,0))
  have hstationary := Energy.regularPoint_of_stationary ha hy
  have hR (t : ℝ) : Energy.RegularPoint c (y + t • v) a := by
    refine regularPoint_of_smooth_fields (fun m => x_add (hy m) (x_smul t (hv m)))
      (fun f hf => (ha.regular f hf).1) (fun x => ⟨?_,hstationary.lapse x⟩)
    rw [← Energy.metric_data, show Energy.data (y + t • v) = z t from rfl, hh]
    exact hstationary.positive x
  have hE (t : ℝ) :
      Energy.density c (y + t • v) 0 a = fun x => A x + t * L x + t ^ 2 * Q x := by
    funext x
    rw [Energy.density_eq_first (hR t), Energy.source_off c _ _ _ _ rfl, add_zero, firstDensity_eq_ratePair]
    change densityRatePair c
      (densityValues c (z t) (Energy.potentials a) (Energy.multipliers a) x)
      (densityRates c (z t) (Energy.potentials a) (Energy.multipliers a) x)
      (densityRates c (z t) (Energy.potentials a) (Energy.multipliers a) x) = _
    rw [hH, hD, quadraticRate, hL]
  have hball : inBall (r - ‖p‖) y := ⟨hy 2, lt_sub_iff_add_lt.mpr hsmall⟩
  have hf : ∀ᶠ t : ℝ in 𝓝 0, Energy.finite c (y + t • v) 0 a := by
    filter_upwards [energy_ray_ball hball (hv 2)] with t ht
    exact hfinite _ _ (fun m => x_add (hy m) (x_smul t (hv m))) (lt_sub_iff_add_lt.mp ht.2)
  obtain ⟨hI,hder⟩ := quadraticIntegral_deriv A L Q (hf.mono fun t ht => by
    rw [← hE]; exact (Energy.integral_density ht).1)
  refine ⟨hI,hder.congr_of_eventuallyEq (hf.mono fun t ht => ?_)⟩
  change Energy.action c (y + t • v) 0 a = ∫ x, A x + t * L x + t ^ 2 * Q x
  exact ((Energy.integral_density ht).2).symm.trans
    (congrArg (fun d : Function3 => ∫ x, d x) (hE t))

/-- The local metric rate and the actual physical Hamiltonian speed have
identical pairings on every Schwartz transverse-traceless momentum test. -/
theorem PhaseGradient.tensor_metric_test {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) :
    ∃ r > 0, ∀ {y : Amp}, inBall G.radius y → SmoothEnergy y →
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r → ∀ q : TT,
      let a := B.lift y
      let X := generator c (Energy.data y) (Energy.potentials a) (1+a.2.1) a.2.2
      (∫ x, dot3 (X x).metric (Matrix.of fun i j => q.val i j x)) =
        c.kappa * ∑ i : Axis, ∑ j : Axis,
          ∫ x, velocity (G.grad y) (tt i j) x * q.val i j x := by
  obtain ⟨r,hr,h⟩ := tensor_momentum_deriv c
  refine ⟨r,hr,?_⟩
  intro y hy hs hsmall q a X
  have hb : inBall B.radius y := ⟨hy.1,hy.2.trans_le G.subset⟩
  have ha := (B.constrained y hb hs).1
  let z : Label := ((0,0),(q,0))
  have hz := CarrierLabels.smoothLabels c z
  have hD := B.free_deriv hb hs hz
  rw [G.slope_eq hy (hz 2)] at hD
  rw [show z = (0,(q,0)) from rfl, momentum_pair c (G.grad_smoothEnergy hy hs) (q,0)] at hD
  have he := h hs ha hsmall q
  have hp := he.2.unique hD
  have hm (x : Space3) :
      (labelDirection c z x).momentum = c.kappa⁻¹ • (Matrix.of fun i j => q.val i j x) := rfl
  change (∫ x, dot3 (X x).metric ((labelDirection c z x).momentum)) = _ at hp
  simp_rw [hm, dot3_comm (X _).metric, dot3_scale, dot3_comm (Matrix.of _)] at hp
  rw [integral_const_mul, Fintype.sum_sum_type, Fintype.sum_prod_type] at hp
  simp [QG.Boson.Labels.sliceComponent] at hp
  rw [mul_comm c.kappa⁻¹, ← div_eq_mul_inv] at hp
  exact (div_eq_iff (kappa_pos c).ne').mp hp |>.trans (mul_comm _ _)

end QG.Scalar.Geometry.Dirichlet
