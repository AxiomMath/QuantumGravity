import QG.Scalar.Geometry.MassVariation.MassRayConformalPolynomial
import QG.Scalar.Geometry.Dirichlet.StationaryGauge
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimShellFormula

/-! The pure scalar momentum constraints on the original stationary
metric give the two Poisson equations for the conformal and lapse
products. -/

noncomputable section
open Matrix
open scoped ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.Canonical QG.Geometry QG.Scalar.Geometry
open private conformal_inv conformal_sqrt_det conformal_conn conformal_connBulk
  divergence_conformal_exact from QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian

set_option maxHeartbeats 900000

private theorem rimConformalScalar {ψ : Function3} (hψ : ContDiff ℝ 2 ψ)
    (hSmooth : MatSmooth 2 (Energy.conformalMetric ψ))
    (x : Space3) (hp : ∀ y, 0 < ψ y) :
    scalar3 (Energy.conformalMetric ψ) x = -8 * grad2 ψ x / ψ x^5 := by
  have hSymm (y : Space3) : (Energy.conformalMetric ψ y).IsSymm := by
    simp [Energy.conformalMetric, Matrix.IsSymm, Matrix.transpose_smul]
  have hDet (y : Space3) : 0 < (Energy.conformalMetric ψ y).det := by
    simp only [Energy.conformalMetric, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos (pow_pos (hp y) _) _
  have h := curvatureVolume_eq_div_connFlux_add_connBulk hSmooth hSymm hDet x
  change Real.sqrt (Energy.conformalMetric ψ x).det * scalar3 (Energy.conformalMetric ψ) x =
    divergence (Energy.flux (Energy.conformalMetric ψ)) x +
      connBulk (densInv (Energy.conformalMetric ψ) x) (gamma3 (Energy.conformalMetric ψ) x) at h
  rw [conformal_sqrt_det ψ x (hp x), divergence_conformal_exact hp hψ,
    conformal_connBulk (hp x) (hψ.differentiable (by decide) x)] at h
  have hZero : ψ x * (scalar3 (Energy.conformalMetric ψ) x * ψ x^5 + 8 * grad2 ψ x) = 0 := by
    linear_combination h
  apply (eq_div_iff (pow_ne_zero 5 (hp x).ne')).mpr
  linear_combination (mul_eq_zero.mp hZero).resolve_left (hp x).ne'

private theorem rimLapsePrincipalTrace {c : Constants} {ψ n : Function3}
    (x : Space3) (hp : 0 < ψ x) (hψ : DifferentiableAt ℝ ψ x) :
    (∑ i, lapsePrincipal c (Energy.conformalMetric ψ) n i x) =
      2 / (c.gamma * ψ x^2) *
        (grad2 n x + 2 / ψ x * ∑ i, partialD ψ i x * partialD n i x) := by
  simp only [lapsePrincipal, covHess, conformal_inv ψ x hp,
    conformal_sqrt_det ψ x hp, conformal_conn hp hψ, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, grad2]
  norm_num [Fin.sum_univ_three, kr]
  field_simp [hp.ne', (gamma_pos c).ne']
  ring

private theorem rimScalarUnitStressTrace {c : Constants} {z : QG.Geometry.Fields}
    {a : Potentials} {ψ : Function3} {x : Space3} (hp : 0 < ψ x)
    (hm : z.metric c a = Energy.conformalMetric ψ)
    (hP : z.momentum c a x = 0) (hφ : ∀ i, partialD z.phi i x = 0) :
    (∑ i, unitStress c z a i x) =
      -(ψ x^2 / (2*c.gamma)) * scalar3 (Energy.conformalMetric ψ) x -
        3 * z.pi x ^ 2 / (4 * ψ x^10) := by
  have hS : scalar3 (Energy.conformalMetric ψ) x =
      (ψ x ^ 4)⁻¹ * ∑ i, ricci3 (Energy.conformalMetric ψ) x i i := by
    simp [scalar3, conformal_inv ψ x hp, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, ite_mul, Finset.mul_sum]
  simp only [unitStress, hm, hP, hφ, dot3,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0),
    zero_div, sub_zero, add_zero, conformal_inv ψ x hp, conformal_sqrt_det ψ x hp,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [hS]
  norm_num [Fin.sum_univ_three, kr]
  field_simp [hp.ne', (gamma_pos c).ne']
  ring

private theorem rimGrad2_product {u v : Function3}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : Space3) :
    grad2 (fun y => u y * v y) x =
      u x * grad2 v x + v x * grad2 u x +
        2 * ∑ i, partialD u i x * partialD v i x := by
  have huD := hu.differentiable (by decide)
  have hvD := hv.differentiable (by decide)
  have he (i : Axis) : partialD (fun y => u y * v y) i =
      fun y => u y * partialD v i y + v y * partialD u i y :=
    funext fun y => partialD_mul (huD y) (hvD y) i
  simp only [grad2, he]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hu' := (partialD_smooth (m := 1) hu i).differentiable one_ne_zero x
  have hv' := (partialD_smooth (m := 1) hv i).differentiable one_ne_zero x
  have hAdd : partialD (fun y => u y * partialD v i y + v y * partialD u i y) i x =
      partialD (fun y => u y * partialD v i y) i x +
        partialD (fun y => v y * partialD u i y) i x := by
    have hd := fderiv_add ((huD x).mul hv') ((hvD x).mul hu')
    exact congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis i)) hd
  rw [hAdd, partialD_mul (huD x) hv', partialD_mul (hvD x) hu']
  ring

/-- With scalar momentum only and vanishing geometric momentum, the
stationary ADM equations and the preserved flat trace give exactly the
two elliptic sources in Volume III. The shift term drops from the trace
because the geometric momentum vanishes on the spatial slice. -/
theorem rimStationaryPureScalarPoisson {c : Constants} {y : Amp} {a : Aux} {ψ : Function3}
    (hs : SmoothEnergy y) (hStat : Energy.Stationary c y 0 a) (hScalar : ScalarOnly y)
    (hConformal : ∀ x, a.1.1 x = ψ x ^ 4 - 1) (hPos : ∀ x, 0 ≤ ψ x)
    (hPosition : position y sc = 0) (hMomentum : spatialMomentum c y a = 0) :
    let n : Function3 := 1 + a.2.1
    ∀ x, ψ x ^ 7 * grad2 ψ x = -(c.gamma * (velocity y sc x)^2 / 16) ∧
      ψ x ^ 7 * grad2 (fun z => n z * ψ z) x =
        7 * (c.gamma * (velocity y sc x)^2 / 16) * n x := by
  intro n x
  let h := Energy.conformalMetric ψ
  let z := Energy.data y
  let P := Energy.potentials a
  let π := velocity y sc x
  obtain ⟨hm,hp,hψ,_⟩ := conformal_stationary_geometry hStat hScalar hConformal hPos
  have hn : ContDiff ℝ 2 n :=
    contDiff_const.add ((hStat.regular a.2.1 (auxiliarySlot_mem a (true,none))).1 2)
  have hmetric : z.metric c P = h := hm
  have hzero : z.momentum c P = 0 := (Energy.momentum_data c y a).trans hMomentum
  have hGrad (i : Axis) : partialD z.phi i x = 0 := by
    change partialD (position y sc) i x = 0
    rw [hPosition]
    simp [partialD]
  have hPi : z.pi x = π := rfl
  have hγ := (gamma_pos c).ne'
  have hx := (hp x).ne'
  have hSmooth : MatSmooth 2 (Energy.conformalMetric ψ) := by
    rw [← hm]
    exact (Energy.regularPoint_of_stationary hStat hs).metric
  have hR := rimConformalScalar (hψ 2) hSmooth x hp
  have hc := (stationary_adm_equations hs hStat x).1
  change SpatialSimilarity.scalarResidual c z P x = 0 at hc
  simp only [SpatialSimilarity.scalarResidual, hmetric, hzero, Pi.zero_apply, hGrad,
    dot3, Matrix.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero,
    zero_sub, add_zero, hPi] at hc
  change -(Real.sqrt (Energy.conformalMetric ψ x).det / c.gamma *
    scalar3 (Energy.conformalMetric ψ) x) + π^2 / (2 * Real.sqrt (Energy.conformalMetric ψ x).det) = 0 at hc
  rw [conformal_sqrt_det ψ x (hp x), hR] at hc
  have hC : ψ x^7 * grad2 ψ x = -(c.gamma * π^2 / 16) := by
    field_simp [hx,hγ] at hc ⊢
    linear_combination hc
  refine ⟨hC,?_⟩
  have hGauge := congrFun (stationary_preserves_gauge hs hStat) (none,x)
  change gaugeTrace c z P n a.2.2 x = 0 at hGauge
  have hG : n x * (∑ i, unitStress c z P i x) +
      (∑ i, lapsePrincipal c h n i x) = 0 := by
    simp only [gaugeTrace, hmetric, lieMomentum, hzero, Pi.zero_apply, Matrix.zero_apply, entryD, partialD,
      fderiv_const_apply, _root_.zero_apply, mul_zero, zero_mul, add_zero,
      sub_zero, Finset.sum_const_zero, zero_sub, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, neg_eq_zero] at hGauge
    exact hGauge
  have hLp := rimLapsePrincipalTrace (c := c) (n := n) x (hp x) ((hψ 2).differentiable (by decide) x)
  rw [rimScalarUnitStressTrace (hp x) hmetric (congrFun hzero x) hGrad, hPi, hLp, hR] at hG
  rw [rimGrad2_product hn (hψ 2)]
  simp_rw [mul_comm (partialD n _ x) (partialD ψ _ x)]
  have hScaled : ψ x^8 * grad2 n x + 2*ψ x^7*(∑ i, partialD ψ i x * partialD n i x) +
      2 * n x * (ψ x^7 * grad2 ψ x) - 3 * c.gamma * π^2 * n x / 8 = 0 := by
    calc
      _ = (c.gamma * ψ x^10 / 2) * (n x *
          (-(ψ x^2 / (2*c.gamma)) * (-8 * grad2 ψ x / ψ x^5) -
            3 * π^2 / (4 * ψ x^10)) +
          2 / (c.gamma * ψ x^2) *
            (grad2 n x + 2 / ψ x * ∑ i, partialD ψ i x * partialD n i x)) := by
        field_simp [hx,hγ]
        ring
      _ = 0 := by rw [hG, mul_zero]
  have ht : ψ x^8 * grad2 n x + 2*ψ x^7*(∑ i, partialD ψ i x * partialD n i x) =
      8*(c.gamma * π^2 / 16) * n x := by
    rw [hC] at hScaled
    linear_combination hScaled
  linear_combination ht + n x * hC

open QG.ScalarModel.BH (units)
open QG.ScalarModel.Null QG.Canonical.BH.FractionSymbol
open private seed_scalarOnly seed_position_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotRimShellFormula

/-- The prescribed pilot seed gives both physical equations on every
spatial point, with the original scalar momentum in both sources. -/
theorem regularSolve_seed_rimPoisson {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed units χ θ z)
    {a : Aux} {ψ : ℝ → ℝ} (h : regularSolve (amplitude units.hbar z) a ψ) :
    let U : Function3 := fun x => ψ ‖x‖
    let n : Function3 := 1 + a.2.1
    ∀ x, U x^7 * grad2 U x = -(units.gamma * (velocity (energyData units z) sc x)^2 / 16) ∧
      U x^7 * grad2 (fun y => n y * U y) x =
        7 * (units.gamma * (velocity (energyData units z) sc x)^2 / 16) * n x := by
  intro U n x
  have hp (y : Space3) : 0 < U y := (h.2.2.1 y).1
  have hm : spatialMomentum units (energyData units z) a = 0 := by
    funext y
    have hZero := regularSolve_seed_weightedMomentum_zero hχ hz h y
    change U y ^ 4 • spatialMomentum units (energyData units z) a y = 0 at hZero
    exact (smul_eq_zero.mp hZero).resolve_left (pow_ne_zero 4 (hp y).ne')
  exact rimStationaryPureScalarPoisson h.1 h.2.1 (seed_scalarOnly hz)
    (fun y => (h.2.2.1 y).2.1) (fun y => (hp y).le) (seed_position_zero hz) hm x

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
