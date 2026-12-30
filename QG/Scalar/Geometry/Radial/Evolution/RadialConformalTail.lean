import QG.Scalar.Geometry.Radial.Evolution.RadialADMMargin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The ADM mass uniformly controls the exterior gradient of the radial conformal slot. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (units)

open private radial_ray_hasDerivAt firstAngle radial_deriv_bounds radial_value_bounds
  from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere

private theorem regularSolve_laplacian_nonpos {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (x : Space3) :
    grad2 (fun y : Space3 => ψ ‖y‖) x ≤ 0 := by
  have hEq := hs.2.2.1
  apply nonpos_of_neg_nonneg
  obtain ⟨hpos, _, _, _, hx⟩ := hEq x
  rw [hx]
  have hmat (A : Mat3) : 0 ≤ dot3 A A :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hgrad : 0 ≤ ∑ i : Axis, partialD (position (toEnergy units q) sc) i x ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact add_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le hgrad) hpos.le)
    (mul_nonneg (add_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
      (mul_nonneg (by positivity) (hmat _))) (zpow_nonneg hpos.le _))

private theorem radial_exterior_inv_four {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : Space3 => (‖x‖ ^ 4)⁻¹) {x | R < ‖x‖} ∧
    ∫ x in {x : Space3 | R < ‖x‖}, (‖x‖ ^ 4)⁻¹ = 4 * Real.pi / R := by
  let f : ℝ → ℝ := (Ioi R).indicator (fun r => (r ^ 4)⁻¹)
  have hs : MeasurableSet {x : Space3 | R < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hi : (fun x : Space3 => f ‖x‖) =
      {x : Space3 | R < ‖x‖}.indicator (fun x => (‖x‖ ^ 4)⁻¹) := by
    funext x
    rfl
  have hdim : Module.finrank ℝ Space3 = 3 := by simp [Space3]
  have hrad (r : ℝ) : r ^ (Module.finrank ℝ Space3 - 1) • f r =
      (Ioi R).indicator (fun t : ℝ => t ^ (-2 : ℝ)) r := by
    by_cases hr : R < r
    · have hr₀ : 0 < r := hR.trans hr
      simp only [f, hdim, Nat.reduceSubDiff, indicator_of_mem (mem_Ioi.mpr hr), smul_eq_mul]
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      rw [show (-2 : ℤ) = -(2 : ℤ) by rfl, zpow_neg]
      change r ^ 2 * (r ^ 4)⁻¹ = (r ^ 2)⁻¹
      field_simp
    · simp [f, show r ∉ Ioi R from hr]
  have hradInt : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hsub : Ioi R ⊆ Ioi (0 : ℝ) := fun _ hx => hR.trans hx
  have hconst : (Module.finrank ℝ Space3 : ℝ) * volume.real (ball (0 : Space3) 1) =
      4 * Real.pi := by
    simpa only [angular, Measure.toSphere_real_apply_univ] using angular_mass
  constructor
  · rw [← integrable_indicator_iff hs, ← hi, integrable_fun_norm_addHaar volume]
    simp_rw [hrad]
    exact (integrable_indicator_iff measurableSet_Ioi).2 hradInt |>.integrableOn
  · rw [← integral_indicator hs, ← hi, integral_fun_norm_addHaar volume]
    simp_rw [hrad]
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub,
      nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hconst, integral_Ioi_rpow_of_lt (by norm_num) hR]
    rw [show (-2 : ℝ) + 1 = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    simp [div_eq_mul_inv]

/-- The physical conformal gradient has a common squared Lebesgue L² exterior
bound for every regular radial solution with the given conformal and mass caps. -/
theorem regularSolve_conformal_gradient_tail {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) {U M R : ℝ} (hU : 1 ≤ U) (hM : 0 ≤ M)
    (hmass : mass ψ ≤ M) (hu : ∀ x : Space3, ψ ‖x‖ ≤ U) (hR : 0 < R) :
    let exterior := {x : Space3 | R < ‖x‖}
    let gradient := fderiv ℝ (fun x : Space3 => ψ ‖x‖ ^ 4 - 1)
    IntegrableOn (fun x => ‖gradient x‖ ^ 2) exterior ∧
      ∫ x in exterior, ‖gradient x‖ ^ 2 ≤ 4 * Real.pi * (2 * U ^ 3 * M) ^ 2 / R := by
  let u (x : Space3) := ψ ‖x‖
  let v (x : Space3) := u x ^ 4 - 1
  let E := {x : Space3 | R < ‖x‖}
  let C := (2 * U ^ 3 * M) ^ 2
  change IntegrableOn (fun x => ‖fderiv ℝ v x‖ ^ 2) E ∧
    ∫ x in E, ‖fderiv ℝ v x‖ ^ 2 ≤ _
  have hsign := regularSolve_laplacian_nonpos hs
  obtain ⟨_, _, hEq, hreg, hint, _, _, _⟩ := hs
  have hdom (x : Space3) (hx : x ∈ E) :
      ‖fderiv ℝ v x‖ ^ 2 ≤ C * (‖x‖ ^ 4)⁻¹ := by
    have hr : 0 < ‖x‖ := hR.trans hx
    have hi : HasDerivAt ψ (deriv ψ ‖x‖) ‖x‖ :=
      ((radial_ray_hasDerivAt (hreg 1) firstAngle hr).differentiableAt).hasDerivAt
    have hnorm : DifferentiableAt ℝ (fun y : Space3 => ‖y‖) x :=
      differentiableAt_id.norm ℝ (norm_pos_iff.mp hr)
    have hD : HasFDerivAt u (deriv ψ ‖x‖ • fderiv ℝ (fun y : Space3 => ‖y‖) x) x :=
      hi.comp_hasFDerivAt x hnorm.hasFDerivAt
    have hnormle : ‖fderiv ℝ (fun y : Space3 => ‖y‖) x‖ ≤ 1 := by
      simpa using (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) lipschitzWith_one_norm)
    have hb := radial_deriv_bounds (hreg 2) hint hsign hr
    have hrate : ‖deriv ψ ‖x‖‖ ≤ M / (2 * ‖x‖ ^ 2) := by
      rw [Real.norm_eq_abs, abs_of_nonpos hb.2]
      have h := neg_le_neg hb.1
      rw [neg_div, neg_neg] at h
      exact h.trans (div_le_div_of_nonneg_right hmass (by positivity))
    have hv := (hD.pow 4).sub_const 1
    rw [hv.fderiv]
    simp only [norm_smul, nsmul_eq_mul, Nat.cast_ofNat]
    have hp : 0 ≤ u x := (hEq x).1.le
    have hfactor : ‖4 * u x ^ (4 - 1)‖ ≤ 4 * U ^ 3 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (hu x) 3) (by norm_num)
    have hbound : ‖4 * u x ^ (4 - 1)‖ * (‖deriv ψ ‖x‖‖ *
        ‖fderiv ℝ (fun y : Space3 => ‖y‖) x‖) ≤ (2 * U ^ 3 * M) / ‖x‖ ^ 2 := by
      calc
        _ ≤ (4 * U ^ 3) * ((M / (2 * ‖x‖ ^ 2)) * 1) := by
          exact mul_le_mul hfactor
            (mul_le_mul hrate hnormle (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
        _ = _ := by ring
    refine (pow_le_pow_left₀ (by positivity) hbound 2).trans_eq ?_
    dsimp only [C]
    field_simp
  have he : MeasurableSet E := measurableSet_lt measurable_const measurable_norm
  have hv : ContDiff ℝ 2 v := ((hreg 2).pow 4).sub contDiff_const
  have hm : AEStronglyMeasurable (fun x => ‖fderiv ℝ v x‖ ^ 2) (volume.restrict E) :=
    (hv.continuous_fderiv (by decide)).norm.pow 2 |>.aestronglyMeasurable
  obtain ⟨hi, hI⟩ := radial_exterior_inv_four hR
  have hcomp := hi.const_mul C
  have ha : ∀ᵐ x ∂volume.restrict E, ‖fderiv ℝ v x‖ ^ 2 ≤ C * (‖x‖ ^ 4)⁻¹ :=
    (ae_restrict_mem he).mono hdom
  have hf : IntegrableOn (fun x => ‖fderiv ℝ v x‖ ^ 2) E :=
    hcomp.mono' hm (ha.mono fun x hx => by simpa only [Real.norm_of_nonneg (sq_nonneg ‖fderiv ℝ v x‖)] using hx)
  refine ⟨hf, (integral_mono_ae hf hcomp ha).trans_eq ?_⟩
  rw [integral_const_mul, hI]
  dsimp only [C]
  ring

end QG.Scalar.Geometry
