import QG.Geometry.Constraints.Kernel
import QG.Geometry.Constraints.NewtonSurface
import QG.Geometry.Constraints.Boundary
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxTail
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalKernel

/-! The exact smooth operator identity behind the regularized
longitudinal Green matrix. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Geometry
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem partialD_sub_smooth {f g : Function3} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : Axis) :
    partialD (fun x => f x - g x) i = fun x => partialD f i x - partialD g i x := by
  funext x
  rw [partialD, fderiv_fun_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x), sub_apply]
  rfl

private theorem grad2_smooth_four {f : Function3} (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 2 (grad2 f) :=
  ContDiff.sum fun i _ => partialD_smooth (m := 2) (partialD_smooth (m := 3) hf i) i

private theorem grad2_partialD_comm {f : Function3} (hf : ContDiff ℝ 3 f) (i : Axis) :
    grad2 (partialD f i) = partialD (grad2 f) i := by
  have h₀ : ContDiff ℝ 2 f := hf.of_le (by decide)
  have h₁ (j : Axis) : ContDiff ℝ 2 (partialD f j) := partialD_smooth (m := 2) hf j
  funext x
  change (∑ j : Axis, partialD (partialD (partialD f i) j) j x) =
    partialD (fun y => ∑ j : Axis, partialD (partialD f j) j y) i x
  rw [partialD_sum _ (f := fun j => partialD (partialD f j) j)
    (fun j _ => (partialD_smooth (m := 1) (h₁ j) j).differentiable one_ne_zero x) i]
  apply Finset.sum_congr rfl
  intro j _
  rw [partialD_comm (h₁ j) j i, partialD_comm h₀ j i]

private theorem grad2_sub_smooth {f g : Function3} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    grad2 (fun x => f x - g x) = fun x => grad2 f x - grad2 g x := by
  funext x
  simp only [grad2, partialD_sub_smooth (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
    (hg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))]
  simp only [partialD_sub_smooth (partialD_smooth (m := 1) hf _) (partialD_smooth (m := 1) hg _),
    Finset.sum_sub_distrib]

private theorem grad2_scale_at (c : ℝ) (f : Function3) (x : Space3) :
    grad2 (fun y => c * f y) x = c * grad2 f x := by
  simp only [grad2, partialD_scale, Finset.mul_sum]

/-- The smooth kernel numerator associated to a smooth radial function.
The normalization divides this expression by `32 * Real.pi`. -/
def smoothLongitudinalNumerator (ρ : Function3) (j : Axis) : Vector3 := fun i x =>
  (4 * kr i j) * grad2 ρ x - partialD (partialD ρ j) i x

/-- Applying the longitudinal operator to the smooth numerator leaves
only the scalar bilaplacian. In particular the cancellation holds
before any removal of the smoothing parameter. -/
theorem vectorLap_smoothLongitudinalNumerator {ρ : Function3} (hρ : ContDiff ℝ 4 ρ)
    (i j : Axis) (x : Space3) :
    vectorLap (smoothLongitudinalNumerator ρ j) i x =
      (4 * kr i j) * grad2 (grad2 ρ) x := by
  have hρ₃ : ContDiff ℝ 3 ρ := hρ.of_le (by decide)
  have hd (k : Axis) : ContDiff ℝ 3 (partialD ρ k) := partialD_smooth (m := 3) hρ k
  have hL := grad2_smooth_four hρ
  have hH (k : Axis) : ContDiff ℝ 2 (partialD (partialD ρ j) k) :=
    partialD_smooth (m := 2) (hd j) k
  have hDiv : divergence (smoothLongitudinalNumerator ρ j) =
      fun y => 3 * partialD (grad2 ρ) j y := by
    funext y
    have hp (k : Axis) :
        partialD (smoothLongitudinalNumerator ρ j k) k y =
          (4 * kr k j) * partialD (grad2 ρ) k y - partialD (partialD (partialD ρ j) k) k y := by
      change partialD (fun z => (4 * kr k j) * grad2 ρ z - partialD (partialD ρ j) k z) k y = _
      rw [partialD_sub_smooth (contDiff_const.mul (hL.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)))
          ((hH k).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)), partialD_scale]
    simp only [divergence, hp, Finset.sum_sub_distrib]
    have he : ∑ k : Axis, (4 * kr k j) * partialD (grad2 ρ) k y =
        4 * partialD (grad2 ρ) j y := by
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      simp [kr]
    rw [he, ← show grad2 (partialD ρ j) y = ∑ k : Axis,
      partialD (partialD (partialD ρ j) k) k y from rfl, grad2_partialD_comm hρ₃ j]
    ring
  rw [vectorLap, hDiv, partialD_scale]
  change grad2 (fun z => (4 * kr i j) * grad2 ρ z - partialD (partialD ρ j) i z) x + _ = _
  rw [grad2_sub_smooth (contDiff_const.mul hL) (hH i)]
  dsimp only
  rw [grad2_scale_at,
    grad2_partialD_comm (hd j) i, grad2_partialD_comm hρ₃ j]
  ring

open private partialD_coord from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceLongitudinalKernel

private def radiusSq (ε : ℝ) (x : Space3) : ℝ := ‖x‖ ^ 2 + ε ^ 2

private def radiusPower (ε p : ℝ) (x : Space3) : ℝ := radiusSq ε x ^ p

private theorem radiusSq_pos {ε : ℝ} (hε : 0 < ε) (x : Space3) : 0 < radiusSq ε x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)

private theorem radiusPower_smooth {ε : ℝ} (hε : 0 < ε) (p : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (radiusPower ε p) :=
  ((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne (fun x => (radiusSq_pos hε x).ne')

private theorem partialD_radiusPower {ε : ℝ} (hε : 0 < ε) (p : ℝ) (i : Axis) (x : Space3) :
    partialD (radiusPower ε p) i x = (2 * p) * x i * radiusPower ε (p - 1) x := by
  have hd : HasFDerivAt (radiusSq ε) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
  have hp := hd.rpow_const (p := p) (Or.inl (radiusSq_pos hε x).ne')
  show fderiv ℝ (radiusPower ε p) x (axis i) = _
  rw [show fderiv ℝ (radiusPower ε p) x = _ from hp.fderiv]
  simp only [smul_apply, smul_eq_mul, radiusPower]
  have haxis : (innerSL ℝ x) (axis i) = x i := by
    simp [axis, EuclideanSpace.inner_single_right]
  rw [haxis]
  ring

private theorem grad2_radiusPower {ε : ℝ} (hε : 0 < ε) (p : ℝ) (x : Space3) :
    grad2 (radiusPower ε p) x =
      (6 * p) * radiusPower ε (p - 1) x +
        (4 * p * (p - 1)) * ‖x‖ ^ 2 * radiusPower ε (p - 2) x := by
  have h₁ (i : Axis) :
      partialD (partialD (radiusPower ε p) i) i x =
        (2 * p) * radiusPower ε (p - 1) x +
          (4 * p * (p - 1)) * x i ^ 2 * radiusPower ε (p - 2) x := by
    have hc : DifferentiableAt ℝ (fun z : Space3 => z i) x :=
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).differentiableAt
    have hq : DifferentiableAt ℝ (radiusPower ε (p - 1)) x :=
      (radiusPower_smooth hε (p - 1) (n := 1)).differentiable one_ne_zero x
    rw [funext (partialD_radiusPower hε p i)]
    have he : (fun z => (2 * p) * z i * radiusPower ε (p - 1) z) =
        fun z => (2 * p) * (z i * radiusPower ε (p - 1) z) := by
      funext z; ring
    rw [he, partialD_scale]
    dsimp only
    rw [partialD_mul hc hq, partialD_coord, partialD_radiusPower hε]
    rw [show p - 1 - 1 = p - 2 by ring]
    simp only [kr, ite_true]
    ring
  rw [grad2]
  simp_rw [h₁]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    show Fintype.card Axis = 3 by decide, nsmul_eq_mul]
  have hs : ∑ i : Axis, (4 * p * (p - 1)) * x i ^ 2 * radiusPower ε (p - 2) x =
      (4 * p * (p - 1)) * ‖x‖ ^ 2 * radiusPower ε (p - 2) x := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  rw [hs]
  push_cast
  ring

private theorem radiusPower_shift_one {ε : ℝ} (hε : 0 < ε) (p : ℝ) (x : Space3) :
    radiusSq ε x * radiusPower ε p x = radiusPower ε (p + 1) x := by
  unfold radiusPower
  calc
    _ = radiusSq ε x ^ (1 : ℝ) * radiusSq ε x ^ p := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (radiusSq_pos hε x), add_comm 1]

private theorem lap_regularized_radius {ε : ℝ} (hε : 0 < ε) :
    grad2 (radiusPower ε (1 / 2)) =
      fun x => 2 * radiusPower ε (-1 / 2) x + ε ^ 2 * radiusPower ε (-3 / 2) x := by
  funext x
  rw [grad2_radiusPower hε]
  have h := radiusPower_shift_one hε (-3 / 2) x
  norm_num at h ⊢
  unfold radiusSq at h
  linarith only [h]

private theorem grad2_add_smooth {f g : Function3} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) :
    grad2 (fun x => f x + g x) = fun x => grad2 f x + grad2 g x := by
  have hd (f g : Function3) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Axis) :
      partialD (fun x => f x + g x) i = fun x => partialD f i x + partialD g i x := by
    funext x
    rw [partialD, fderiv_fun_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x), add_apply]
    rfl
  funext x
  simp only [grad2, hd _ _ (hf.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))
    (hg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2))]
  simp only [hd _ _ (partialD_smooth (m := 1) hf _) (partialD_smooth (m := 1) hg _),
    Finset.sum_add_distrib]

theorem bilaplacian_regularized_radius {ε : ℝ} (hε : 0 < ε) (x : Space3) :
    grad2 (grad2 (radiusPower ε (1 / 2))) x = -15 * ε ^ 4 * radiusPower ε (-7 / 2) x := by
  rw [lap_regularized_radius hε]
  have hs₁ : ContDiff ℝ 2 (fun y => 2 * radiusPower ε (-1 / 2) y) :=
    contDiff_const.mul (radiusPower_smooth hε _)
  have hs₂ : ContDiff ℝ 2 (fun y => ε ^ 2 * radiusPower ε (-3 / 2) y) :=
    contDiff_const.mul (radiusPower_smooth hε _)
  rw [grad2_add_smooth hs₁ hs₂]
  dsimp only
  rw [grad2_scale_at, grad2_scale_at, grad2_radiusPower hε, grad2_radiusPower hε]
  have h₁ := radiusPower_shift_one hε (-5 / 2) x
  have h₂ := radiusPower_shift_one hε (-7 / 2) x
  norm_num at h₁ h₂ ⊢
  unfold radiusSq at h₁ h₂
  linear_combination 6 * h₁ + 15 * ε ^ 2 * h₂

open private farKernel farKernel_integral from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFluxTail

/-- The exact radial source obtained by smoothing the scalar and
longitudinal Newton kernels with the same positive radius. -/
def regularizedNewtonMass (ε : ℝ) (x : Space3) : ℝ :=
  (15 * ε ^ 4 / (8 * Real.pi)) * radiusPower ε (-7 / 2) x

theorem regularizedNewtonMass_nonneg (ε : ℝ) (x : Space3) : 0 ≤ regularizedNewtonMass ε x := by
  unfold regularizedNewtonMass radiusPower radiusSq
  positivity

theorem regularizedNewtonMass_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (regularizedNewtonMass ε) := by
  have hc : Continuous (regularizedNewtonMass ε) :=
    continuous_const.mul (radiusPower_smooth hε _ (n := 0)).continuous
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : Space3) 1), integrableOn_union]
  refine ⟨hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _), ?_⟩
  have hi := (farKernel_integral (R := 1) zero_lt_one).1.const_mul (15 * ε ^ 4 / (8 * Real.pi))
  apply hi.integrableOn.mono' hc.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
  have hr : 1 ≤ ‖x‖ := (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))).le
  have hp : 0 < ‖x‖ := zero_lt_one.trans_le hr
  have he : farKernel 1 x = (‖x‖ ^ 4)⁻¹ := by
    rw [farKernel, indicator_of_mem (show x ∈ (ball (0 : Space3) 1)ᶜ from
      fun h => (not_lt_of_ge hr) (mem_ball_zero_iff.mp h))]
  rw [Real.norm_of_nonneg (regularizedNewtonMass_nonneg ε x), regularizedNewtonMass, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (‖x‖ ^ 2) ^ (-7 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hp) (le_add_of_nonneg_right (sq_nonneg ε)) (by norm_num)
    _ = ‖x‖ ^ (-7 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hp.le]
      congr 1
      norm_num
    _ ≤ (‖x‖ ^ 4)⁻¹ := by
      rw [← Real.rpow_ofNat (‖x‖) 4, ← Real.rpow_neg hp.le]
      exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)

private def regularizedScalarPotential (ε : ℝ) (x : Space3) : ℝ :=
  (8 * Real.pi)⁻¹ * grad2 (radiusPower ε (1 / 2)) x

private theorem partialD_regularizedScalarPotential {ε : ℝ} (hε : 0 < ε) (i : Axis) (x : Space3) :
    partialD (regularizedScalarPotential ε) i x = -(8 * Real.pi)⁻¹ *
      (2 * x i * radiusPower ε (-3 / 2) x + 3 * ε ^ 2 * x i * radiusPower ε (-5 / 2) x) := by
  have hd₁ : DifferentiableAt ℝ (fun z => 2 * radiusPower ε (-1 / 2) z) x :=
    ((radiusPower_smooth hε _ (n := 1)).differentiable one_ne_zero x).const_mul _
  have hd₂ : DifferentiableAt ℝ (fun z => ε ^ 2 * radiusPower ε (-3 / 2) z) x :=
    ((radiusPower_smooth hε _ (n := 1)).differentiable one_ne_zero x).const_mul _
  have he : regularizedScalarPotential ε = fun z => (8 * Real.pi)⁻¹ *
      (2 * radiusPower ε (-1 / 2) z + ε ^ 2 * radiusPower ε (-3 / 2) z) := by
    unfold regularizedScalarPotential
    rw [lap_regularized_radius hε]
  rw [he, partialD_scale]
  have href : partialD (fun z => 2 * radiusPower ε (-1 / 2) z + ε ^ 2 * radiusPower ε (-3 / 2) z) i x =
      partialD (fun z => 2 * radiusPower ε (-1 / 2) z) i x +
        partialD (fun z => ε ^ 2 * radiusPower ε (-3 / 2) z) i x := by
    rw [partialD, fderiv_fun_add hd₁ hd₂, add_apply]
    rfl
  dsimp only
  rw [href, partialD_scale, partialD_scale]
  dsimp only
  rw [partialD_radiusPower hε, partialD_radiusPower hε]
  have hh₁ : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
  have hh₂ : (-3 / 2 : ℝ) - 1 = -5 / 2 := by norm_num
  rw [hh₁, hh₂]
  ring

private theorem regularizedMass_surface {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : Space3) r, regularizedNewtonMass ε x) =
      r ^ 3 * (r ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ) +
        (3 / 2 : ℝ) * ε ^ 2 * (r ^ 3 * (r ^ 2 + ε ^ 2) ^ (-5 / 2 : ℝ)) := by
  let P (i : Axis) : Function3 := fun x => -partialD (regularizedScalarPotential ε) i x
  have hG : ContDiff ℝ 2 (regularizedScalarPotential ε) :=
    contDiff_const.mul (grad2_smooth_four (radiusPower_smooth hε _))
  have hP (i : Axis) : ContDiff ℝ 1 (P i) := (partialD_smooth (m := 1) hG i).neg
  have hEq : divergence P = regularizedNewtonMass ε := by
    funext x
    have he (i : Axis) : P i = fun x => (-1 : ℝ) * partialD (regularizedScalarPotential ε) i x :=
      funext fun y => (neg_one_mul _).symm
    have hd (i : Axis) : partialD (P i) i x = -partialD (partialD (regularizedScalarPotential ε) i) i x := by
      rw [he, partialD_scale]
      exact neg_one_mul _
    simp only [divergence, hd, Finset.sum_neg_distrib]
    change -grad2 (regularizedScalarPotential ε) x = _
    unfold regularizedScalarPotential
    rw [grad2_scale_at, bilaplacian_regularized_radius hε, regularizedNewtonMass]
    ring
  have hBall : (∫ x in ball (0 : Space3) r, regularizedNewtonMass ε x) = surfaceFlux P r := by
    rw [← hEq]
    exact divergence_ball hP (hEq.symm ▸ regularizedNewtonMass_integrable hε) hr
  have hn (n : UnitSphere) : normalComponent P r n =
      (8 * Real.pi)⁻¹ * r *
        (2 * (r ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ) +
          3 * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-5 / 2 : ℝ)) := by
    have hnorm : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    have hrn : ‖r • n.val‖ = r := by
      rw [norm_smul, hnorm, Real.norm_of_nonneg hr.le, mul_one]
    have he (i : Axis) : n.val i * P i (r • n.val) =
        ((8 * Real.pi)⁻¹ * r *
          (2 * (r ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ) + 3 * ε ^ 2 * (r ^ 2 + ε ^ 2) ^ (-5 / 2 : ℝ))) *
          n.val i ^ 2 := by
      simp only [P, partialD_regularizedScalarPotential hε, radiusPower, radiusSq, hrn,
        PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [normalComponent, he, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
      hnorm, one_pow, mul_one]
  rw [hBall, surfaceFlux]
  simp_rw [hn]
  rw [integral_const, smul_eq_mul, angular_mass]
  field_simp [Real.pi_ne_zero]
  ring

theorem integral_regularizedNewtonMass {ε : ℝ} (hε : 0 < ε) :
    (∫ x, regularizedNewtonMass ε x) = 1 := by
  let B (r : ℝ) := 1 + ε ^ 2 * r ^ (-2 : ℝ)
  have hInv : Tendsto (fun r : ℝ => r ^ (-2 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hB : Tendsto B atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := ε ^ 2)).mul hInv)
    simpa only [B, mul_zero, add_zero] using h
  have hp (p : ℝ) : Tendsto (fun r : ℝ => B r ^ p) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => B r ^ p) atTop (𝓝 ((1 : ℝ) ^ p)) :=
      (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hB
    rwa [Real.one_rpow] at h
  have hA : Tendsto (fun r : ℝ => B r ^ (-3 / 2 : ℝ) +
      ((3 / 2 : ℝ) * ε ^ 2) * (r ^ (-2 : ℝ) * B r ^ (-5 / 2 : ℝ))) atTop (𝓝 1) := by
    have h := (hp (-3 / 2)).add
      ((tendsto_const_nhds (x := (3 / 2 : ℝ) * ε ^ 2)).mul (hInv.mul (hp (-5 / 2))))
    simpa only [zero_mul, mul_zero, add_zero] using h
  refine tendsto_nhds_unique (ball_integral_limit (regularizedNewtonMass_integrable hε)) (hA.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have he : r ^ 2 + ε ^ 2 = r ^ 2 * B r := by
    rw [show B r = 1 + ε ^ 2 * r ^ (-2 : ℝ) from rfl, Real.rpow_neg hr.le, Real.rpow_two]
    field_simp [hr.ne']
  have hB₀ : 0 ≤ B r := by dsimp only [B]; positivity
  have hpow (p : ℝ) : r ^ 3 * (r ^ 2 + ε ^ 2) ^ p = r ^ (3 + 2 * p) * B r ^ p := by
    rw [he, Real.mul_rpow (sq_nonneg _) hB₀, ← Real.rpow_two r,
      ← Real.rpow_mul hr.le, ← mul_assoc, ← Real.rpow_ofNat r 3, ← Real.rpow_add hr]
  rw [regularizedMass_surface hε hr, hpow, hpow]
  norm_num

end QG.Scalar.Geometry.AuxiliaryPrice
