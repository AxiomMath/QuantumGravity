import QG.Scalar.Measurements.Survey.Apparatus.PilotRimShellFormula
import QG.Scalar.Geometry.Radial.Evolution.RadialConformalComparison
import QG.Scalar.Geometry.Dirichlet.PerturbKernel
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! The literal stationary lapse product on the pure scalar slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open private norm_radialPoint_of_pos radial_laplacian_axis from
  QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private radial_end from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
open private completionProfile_continuous completionProfile_compact from
  QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

private theorem grad2_eq_laplacian {f : Function3} (hf : ContDiff ℝ 2 f) (x : Space3) :
    grad2 f x = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun Axis ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  let E := ContinuousLinearMap.apply ℝ ℝ (axis i)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by decide)
  have hD := hf'.differentiable one_ne_zero x
  have hd := E.hasFDerivAt.comp x hD.hasFDerivAt
  change fderiv ℝ (E ∘ fderiv ℝ f) x (axis i) =
    fderiv ℝ (fderiv ℝ f) x (axis i) (axis i)
  rw [hd.fderiv]
  rfl

private theorem grad2_comp_isometry {f : Function3} (hf : ContDiff ℝ 2 f)
    (A : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
    grad2 (f ∘ A) x = grad2 f (A x) := by
  let e := EuclideanSpace.basisFun Axis ℝ
  let B := A.toLinearIsometry.toContinuousLinearMap
  have hSmooth : ContDiff ℝ 2 (f ∘ A) := hf.comp B.contDiff
  rw [grad2_eq_laplacian hSmooth, grad2_eq_laplacian hf,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ A) e,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (e.map A)]
  apply Finset.sum_congr rfl
  intro i _
  change iteratedFDeriv ℝ 2 (f ∘ B) x ![e i,e i] =
    iteratedFDeriv ℝ 2 f (B x) ![A (e i), A (e i)]
  rw [B.iteratedFDeriv_comp_right hf x (by decide)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  apply congrArg (iteratedFDeriv ℝ 2 f (B x))
  funext j
  fin_cases j <;> rfl

private theorem radial_of_positive_unit_end_poisson {v c : Function3}
    (hv : ContDiff ℝ 2 v) (hPos : ∀ x, 0 < v x)
    (hEnd : Tendsto v (Bornology.cobounded Space3) (𝓝 1))
    (hc : ∀ x y : Space3, ‖x‖ = ‖y‖ → c x = c y)
    (hEq : ∀ x, grad2 v x = c x * v x) :
    ∀ x y : Space3, ‖x‖ = ‖y‖ → v x = v y := by
  intro x y hxy
  let A : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x - y))ᗮ.reflection
  have hA : A x = y := Submodule.reflection_sub hxy
  have hSmooth : ContDiff ℝ 2 (v ∘ A) := hv.comp A.toLinearIsometry.toContinuousLinearMap.contDiff
  have hEndA : Tendsto (v ∘ A) (Bornology.cobounded Space3) (𝓝 1) :=
    hEnd.comp A.isometry.antilipschitzWith.tendsto_cobounded
  have hU : ∀ p, -grad2 v p = (-c) p * v p + (0 : Function3) p * v p ^ (-7 : ℤ) := by
    intro p
    rw [hEq p]
    simp
  have hV : ∀ p, -grad2 (v ∘ A) p = (-c) p * (v ∘ A) p +
      (0 : Function3) p * (v ∘ A) p ^ (-7 : ℤ) := by
    intro p
    rw [grad2_comp_isometry hv A p, hU (A p)]
    simp only [Pi.neg_apply, Pi.zero_apply, zero_mul, add_zero, Function.comp_apply]
    rw [hc (A p) p (A.norm_map p)]
  have he := conformal_factor_unique hv hSmooth hPos (fun p => hPos (A p)) hEnd hEndA
    (fun _ => le_rfl) hU hV
  simpa only [Function.comp_apply, hA] using congrFun he x

/-- The lapse is sampled on the same isotropic axis as the conformal factor. -/
def rimStationaryLapseAt (a : Aux) (r : ℝ) : ℝ := 1 + a.2.1 (radialPoint r)

private theorem stationary_lapse_regular {y : Amp} {a : Aux}
    (h : Energy.Stationary units y 0 a) :
    let n : Function3 := fun x => 1 + a.2.1 x
    ContDiff ℝ 2 n ∧ (∀ x, 0 < n x) ∧ Tendsto n (Bornology.cobounded Space3) (𝓝 1) := by
  intro n
  have hr := h.regular a.2.1 (auxiliarySlot_mem a (true,none))
  refine ⟨contDiff_const.add (hr.1 2), fun x => (h.margins x).2.1, ?_⟩
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hr.2.1

private theorem norm_radialPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖radialPoint r‖ = r := by
  rcases hr.eq_or_lt with h | h
  · simp [← h, radialPoint]
  · exact norm_radialPoint_of_pos h

/-- The stationary lapse product is radial and both radial readings tend to one.
The only elliptic input is the spatial Poisson equation of the pure scalar seed. -/
theorem regularSolve_seed_lapse_radial {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed units χ θ z)
    {a : Aux} {ψ : ℝ → ℝ} (h : regularSolve (amplitude units.hbar z) a ψ)
    (hPoisson : ∀ x : Space3, ψ ‖x‖ ^ 7 *
      grad2 (fun y : Space3 => (1 + a.2.1 y) * ψ ‖y‖) x =
      7 * (units.gamma * (velocity (energyData units z) sc x) ^ 2 / 16) * (1 + a.2.1 x)) :
    (∀ x : Space3, 1 + a.2.1 x = rimStationaryLapseAt a ‖x‖) ∧
    (∀ x : Space3, (1 + a.2.1 x) * ψ ‖x‖ = rimStationaryLapseAt a ‖x‖ * ψ ‖x‖) ∧
    Tendsto (rimStationaryLapseAt a) atTop (𝓝 1) ∧
    Tendsto (fun r => rimStationaryLapseAt a r * ψ r) atTop (𝓝 1) := by
  let n : Function3 := fun x => 1 + a.2.1 x
  let u : Function3 := fun x => ψ ‖x‖
  let v : Function3 := fun x => n x * u x
  have huPos (x : Space3) : 0 < u x := (h.2.2.1 x).1
  have huSmooth : ContDiff ℝ 2 u := h.2.2.2.1 2
  have huEnd : Tendsto u (Bornology.cobounded Space3) (𝓝 1) := h.2.2.2.2.2.1
  obtain ⟨hnSmooth, hnPos, hnEnd⟩ := stationary_lapse_regular h.2.1
  have hvEnd : Tendsto v (Bornology.cobounded Space3) (𝓝 1) := by
    simpa only [one_mul] using hnEnd.mul huEnd
  have hπ : velocity (energyData units z) sc = (z.2.2 : Space3 → ℝ) := by
    change (Energy.data (energyData units z)).pi = _
    rw [Energy.data_energyData]
    rfl
  let c (x : Space3) := 7 * (units.gamma * (z.2.2 x) ^ 2 / 16) / u x ^ 8
  have hc (x y : Space3) (hxy : ‖x‖ = ‖y‖) : c x = c y := by
    simp only [c, u, hz.2.2, hxy, hχ.1.2.2 x y hxy]
  have hEq (x : Space3) : grad2 v x = c x * v x := by
    have he := hPoisson x
    rw [hπ] at he
    have hDiv : grad2 v x = 7 * (units.gamma * (z.2.2 x) ^ 2 / 16) * n x / u x ^ 7 :=
      (eq_div_iff (pow_ne_zero 7 (huPos x).ne')).2 (mul_comm _ _ |>.trans he)
    rw [hDiv]
    change _ = (7 * (units.gamma * (z.2.2 x) ^ 2 / 16) / u x ^ 8) * (n x * u x)
    field_simp [(huPos x).ne']
  have hRad := radial_of_positive_unit_end_poisson (hnSmooth.mul huSmooth)
    (fun x => mul_pos (hnPos x) (huPos x)) hvEnd hc hEq
  have hN (x : Space3) : n x = rimStationaryLapseAt a ‖x‖ := by
    have hnorm := norm_radialPoint_of_nonneg (norm_nonneg x)
    have he := hRad x (radialPoint ‖x‖) hnorm.symm
    change n x * ψ ‖x‖ = n (radialPoint ‖x‖) * ψ ‖radialPoint ‖x‖‖ at he
    rw [hnorm] at he
    exact mul_right_cancel₀ (huPos x).ne' he
  have hnRadialEnd : Tendsto (rimStationaryLapseAt a) atTop (𝓝 1) :=
    radial_end (by simpa only [← hN] using hnEnd)
  exact ⟨hN, fun x => congrArg (· * ψ ‖x‖) (hN x), hnRadialEnd,
    by simpa only [one_mul] using hnRadialEnd.mul (radial_end huEnd)⟩

private theorem rimShellFormula_of_radial_poisson {v f : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hv : ContDiff ℝ 2 v)
    (hvRadial : ContDiff ℝ 2 (fun y : Space3 => v ‖y‖))
    (hf : Continuous f) (hSupp : ∀ s > R, f s = 0)
    (hPoisson : ∀ t > 0, grad2 (fun y : Space3 => v ‖y‖) (radialPoint t) = -f t)
    (hEnd : Tendsto v atTop (𝓝 1)) {r : ℝ} (hr : 0 ≤ r) :
    v r = 1 + ∫ s in Ioi (0 : ℝ), rimShellKernel r s * f s := by
  have hFlux (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => s ^ 2 * deriv v s) (-(t ^ 2 * f t)) t := by
    have he := hPoisson t ht
    rw [radial_laplacian_axis hvRadial ht] at he
    have hd := ((hasDerivAt_id t).pow 2).mul (hv.differentiable_deriv_two t).hasDerivAt
    convert hd using 1
    · rfl
    · norm_num [Pi.pow_apply]
      field_simp [ht.ne'] at he
      linear_combination -t * he
  have hContinuous : Continuous (fun s : ℝ => s ^ 2 * deriv v s) :=
    (continuous_id.pow 2).mul (hv.continuous_deriv (by decide))
  have hCentre : Tendsto (fun s => s ^ 2 * deriv v s) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      hContinuous.continuousAt.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi (0 : ℝ))
  exact rimShellFormula_of_flux hR hf hSupp (fun t _ => hv.differentiable (by decide) t)
    hv.continuous.continuousAt.continuousWithinAt hFlux hCentre hEnd hr

/-- The literal nonlinear shell equation for the stationary lapse product on
the original compact scalar seed and normalized end. -/
theorem regularSolve_seed_lapse_rimShellFormula {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed units χ θ z) (hθ : 0 ≤ θ.1)
    {a : Aux} {ψ : ℝ → ℝ} (h : regularSolve (amplitude units.hbar z) a ψ)
    (hPoisson : ∀ x : Space3, ψ ‖x‖ ^ 7 *
      grad2 (fun y : Space3 => (1 + a.2.1 y) * ψ ‖y‖) x =
      7 * (units.gamma * (velocity (energyData units z) sc x) ^ 2 / 16) * (1 + a.2.1 x))
    {r : ℝ} (hr : 0 ≤ r) :
    let v (s : ℝ) := rimStationaryLapseAt a s * ψ s
    v r = 1 - ∫ s in Ioi (0 : ℝ), rimShellKernel r s *
      (7 * θ.1 * radialSource χ θ.2 s * v s / ψ s ^ 8) := by
  intro v
  obtain ⟨_, hRad, _, hEnd⟩ := regularSolve_seed_lapse_radial hχ hz h hPoisson
  obtain ⟨hnSmooth, _, _⟩ := stationary_lapse_regular h.2.1
  let U (s : ℝ) := ψ ‖radialPoint s‖
  let V (s : ℝ) := rimStationaryLapseAt a s * U s
  have hU : ContDiff ℝ 2 U := (h.2.2.2.1 2).comp (contDiff_id.smul contDiff_const)
  have hUPos (s : ℝ) : 0 < U s := (h.2.2.1 (radialPoint s)).1
  have hV : ContDiff ℝ 2 V := (hnSmooth.comp (contDiff_id.smul contDiff_const)).mul hU
  have hUU (s : ℝ) (hs : 0 ≤ s) : U s = ψ s := by
    change ψ ‖radialPoint s‖ = ψ s
    rw [norm_radialPoint_of_nonneg hs]
  have hVV (s : ℝ) (hs : 0 ≤ s) : V s = v s := by
    change rimStationaryLapseAt a s * U s = _
    rw [hUU s hs]
  have hSpatial : (fun y : Space3 => V ‖y‖) = fun y => (1 + a.2.1 y) * ψ ‖y‖ := by
    funext y
    rw [hVV ‖y‖ (norm_nonneg y)]
    exact (hRad y).symm
  have hVr : ContDiff ℝ 2 (fun y : Space3 => V ‖y‖) := by
    rw [hSpatial]
    exact hnSmooth.mul (h.2.2.2.1 2)
  have hVEnd : Tendsto V atTop (𝓝 1) := by
    apply hEnd.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact (hVV s hs).symm
  let f (s : ℝ) := -(7 * θ.1 * radialSource χ θ.2 s * V s / U s ^ 8)
  have hSource : Continuous (radialSource χ θ.2) := by
    unfold radialSource
    exact ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).mul
      ((completionProfile_continuous χ).pow 2)
  have hf : Continuous f := (((continuous_const.mul hSource).mul hV.continuous).div
    (hU.continuous.pow 8) (fun s => pow_ne_zero _ (hUPos s).ne')).neg
  obtain ⟨M, hM⟩ := (completionProfile_compact hχ).bddAbove
  let R := max 0 M
  have hSupp (s : ℝ) (hs : R < s) : f s = 0 := by
    have hz₀ : completionProfile χ s = 0 := by
      by_contra hne
      exact (not_le_of_gt ((le_max_right 0 M).trans_lt hs))
        (hM (subset_tsupport (f := completionProfile χ) hne))
    simp [f, radialSource, hz₀]
  have hπ : velocity (energyData units z) sc = (z.2.2 : Space3 → ℝ) := by
    change (Energy.data (energyData units z)).pi = _
    rw [Energy.data_energyData]
    rfl
  have hEq (s : ℝ) (hs : 0 < s) :
      grad2 (fun y : Space3 => V ‖y‖) (radialPoint s) = -f s := by
    have hSeed := seed_radialSource hχ hz hθ (radialPoint s)
    rw [show units.G = 1 from rfl, mul_one, norm_radialPoint_of_pos hs] at hSeed
    have hγ : units.gamma * (z.2.2 (radialPoint s)) ^ 2 / 16 =
        θ.1 * radialSource χ θ.2 s := by
      rw [← hSeed, Constants.gamma, show units.G = 1 from rfl, mul_one]
      ring
    have he := hPoisson (radialPoint s)
    rw [hπ, hγ] at he
    change U s ^ 7 * grad2 (fun y : Space3 => (1 + a.2.1 y) * ψ ‖y‖) (radialPoint s) =
      7 * (θ.1 * radialSource χ θ.2 s) * rimStationaryLapseAt a s at he
    rw [hSpatial]
    change _ = -(-(7 * θ.1 * radialSource χ θ.2 s *
      (rimStationaryLapseAt a s * U s) / U s ^ 8))
    field_simp [(hUPos s).ne']
    linear_combination he
  have he := rimShellFormula_of_radial_poisson (le_max_left 0 M) hV hVr hf hSupp hEq hVEnd hr
  have hIntegral : (∫ s in Ioi (0 : ℝ), rimShellKernel r s * f s) =
      -(∫ s in Ioi (0 : ℝ), rimShellKernel r s *
        (7 * θ.1 * radialSource χ θ.2 s * v s / ψ s ^ 8)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only [f]
    rw [hUU s (le_of_lt hs), hVV s (le_of_lt hs), mul_neg]
  rw [hVV r hr, hIntegral, ← sub_eq_add_neg] at he
  exact he

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
