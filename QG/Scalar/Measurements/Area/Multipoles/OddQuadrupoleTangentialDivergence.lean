import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphereDivergence
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleFreeTT

/-! The projected TT divergence equation on a positive sphere. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open QG.Geometry (Current divergence divergence_ball_local surfaceFlux normalComponent partialD_sum partialD_mul)
open private polar_ball from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private quadrupoleMatrix from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private oddVectorPolynomial oddVectorPolynomial_eq oddVectorPolynomial_smooth
  oddVectorPolynomial_partial oddScreenPolynomial oddScreenPolynomial_eq oddScreenPolynomial_smooth
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleSphereDivergence
open private freePositionTT freePositionTT_smooth freePositionTT_divergence from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleFreeTT
open private freeMetricEntry_symm freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private velocityAngular velocityAngular_continuous from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVelocity
open private skyAntipode skyAntipodeEquiv skyAntipode_preserving from QG.Scalar.Measurements.Area.Modular.AreaFlux

set_option maxHeartbeats 600000

private theorem oddVectorPolynomial_scale (C : Mat3) (n : Space3) (r : ℝ) (i : Axis) :
    oddVectorPolynomial C (r • n) i = r^2 * oddVectorPolynomial C n i := by
  fin_cases i <;>
    simp [oddVectorPolynomial, Matrix.mulVec, Matrix.vecMul, dotProduct, crossMatrix,
      Fin.sum_univ_three, PiLp.smul_apply] <;> ring

/-- The angular mixed position moment vanishes at the vertex at every time. -/
theorem oddQuadrupoleMixedPosition_zero (c : Constants) (H : Harmonics) (j : Fin 5)
    (z : Amp) (t : ℝ) : oddQuadrupoleMixedPosition c H j z t 0 = 0 := by
  let C := (2 : ℝ) • quadrupoleMatrix H j
  let F (n : Angle) := ∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val *
    position (freeFlight t (toEnergy c z)) (tt a b) ((0 : ℝ) • n.val)
  have he (n : Angle) (a : Axis) :
      oddCurl (H.atMode (oddQuadrupoleMode j)) (-n.val) a =
        oddCurl (H.atMode (oddQuadrupoleMode j)) n.val a := by
    rw [← congrFun (oddVectorPolynomial_eq H j (-n.val)) a,
      ← congrFun (oddVectorPolynomial_eq H j n.val) a,
      ← neg_one_smul ℝ n.val, oddVectorPolynomial_scale C n.val (-1) a]
    norm_num [C]
  have hF (n : Angle) : F (skyAntipodeEquiv n) = -F n := by
    unfold F
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    change velocityAngular H j a b (-n.val) *
      position (freeFlight t (toEnergy c z)) (tt a b) ((0 : ℝ) • -n.val) = _
    simp [velocityAngular,he,PiLp.neg_apply]
  have h := skyAntipode_preserving.integral_comp' F
  change (∫ n, F (skyAntipodeEquiv n) ∂solid) = ∫ n, F n ∂solid at h
  simp_rw [hF, integral_neg] at h
  change (∫ n, F n ∂solid) = 0
  linarith

private theorem oddVectorPolynomial_partial_scale (C : Mat3) (n : Space3)
    (r : ℝ) (i j : Axis) :
    partialD (fun x => oddVectorPolynomial C x j) i (r • n) =
      r * partialD (fun x => oddVectorPolynomial C x j) i n := by
  simp only [oddVectorPolynomial_partial]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, crossMatrix,
      Fin.sum_univ_three, axis, PiLp.single_apply, PiLp.smul_apply] <;> ring

private theorem oddVectorPolynomial_symmPartial (C : Mat3) (n : Space3) (i j : Axis) :
    (partialD (fun x => oddVectorPolynomial C x j) i n +
      partialD (fun x => oddVectorPolynomial C x i) j n) / 2 =
      -oddScreenPolynomial C n i j + (n i * oddVectorPolynomial C n j +
        n j * oddVectorPolynomial C n i) / 2 := by
  simp only [oddVectorPolynomial_partial, oddScreenPolynomial, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, transpose_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, crossMatrix,
      Fin.sum_univ_three, axis, PiLp.single_apply] <;> ring

private theorem oddPolynomial_dot_partial (C Z : Mat3) (hZ : Z.IsSymm) (n : Space3) :
    (∑ i : Axis, ∑ j : Axis, Z i j * partialD (fun x => oddVectorPolynomial C x j) i n) =
      (∑ i : Axis, ∑ j : Axis, Z i j * (n i * oddVectorPolynomial C n j)) -
        dot3 Z (oddScreenPolynomial C n) := by
  let W (i j : Axis) := partialD (fun x => oddVectorPolynomial C x j) i n
  let X (i : Axis) := oddVectorPolynomial C n i
  have hSwap (V : Axis → Axis → ℝ) :
      (∑ i : Axis, ∑ j : Axis, Z i j * V j i) = ∑ i : Axis, ∑ j : Axis, Z i j * V i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hZ.apply i j]
  change (∑ i : Axis, ∑ j : Axis, Z i j * W i j) =
    (∑ i : Axis, ∑ j : Axis, Z i j * (n i * X j)) - dot3 Z (oddScreenPolynomial C n)
  have hEq (i j : Axis) : Z i j * (W i j + W j i) =
      -2 * (Z i j * oddScreenPolynomial C n i j) +
      Z i j * (n i * X j) + Z i j * (n j * X i) := by
    have hh := oddVectorPolynomial_symmPartial C n i j
    change (W i j + W j i) / 2 = _ at hh
    linear_combination 2 * (Z i j) * hh
  have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset Axis)) rfl fun i _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset Axis)) rfl fun j _ => hEq i j
  simp_rw [mul_add (Z _ _) (W _ _), Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [hSwap W, hSwap (fun i j => n i * X j)] at hh
  unfold dot3
  linarith

/-- The physical tensor strain satisfies the tangential divergence equation
at each positive radius and each fixed Cauchy time. -/
theorem oddQuadrupoleFreeStrain_eq_radial
    (c : Constants) (H : Harmonics) (j : Fin 5) (t : ℝ) {z : Amp} (hz : Annular z)
    {s b : ℝ} (hs : 0 < s) (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0)
    {r : ℝ} (hr : 0 < r) :
    oddQuadrupoleFreeStrain c H j z t r =
      -(r * deriv (oddQuadrupoleMixedPosition c H j z t) r +
        3 * oddQuadrupoleMixedPosition c H j z t r) / Real.sqrt 12 := by
  let C := (2 : ℝ) • quadrupoleMatrix H j
  let Q (x : Space3) : Mat3 := Matrix.of (fun a b => freePositionTT c z t a b x)
  let X (x : Space3) := oddVectorPolynomial C x
  let W : Vector3 := fun i x => ∑ j : Axis, Q x i j * X x j
  let q := oddQuadrupoleMixedPosition c H j z t
  let s := oddQuadrupoleFreeStrain c H j z t
  have hQ (i j : Axis) : ContDiff ℝ 1 (fun x => Q x i j) := freePositionTT_smooth c hz t i j
  have hQsymm (x : Space3) : (Q x).IsSymm := by
    ext i j
    have hh := freeMetricEntry_symm c hz (t,x) j i
    change c.kappa * Q x j i = c.kappa * Q x i j at hh
    exact mul_left_cancel₀ (QG.Geometry.kappa_pos c).ne' hh
  have hQdiv (j : Axis) (x : Space3) : (∑ i : Axis, partialD (fun y => Q y i j) i x) = 0 :=
    freePositionTT_divergence c hz t j x
  have hW : Current W := fun i => ContDiff.sum fun j _ =>
    (hQ i j).mul (oddVectorPolynomial_smooth C j 1)
  have hX (n : Angle) : X n.val = (oddCurl (H.atMode (oddQuadrupoleMode j)) n.val).ofLp :=
    oddVectorPolynomial_eq H j n.val
  have hS (n : Angle) :
      oddScreenPolynomial C n.val = Real.sqrt 12 • tensorHarmonic H (oddQuadrupoleMode j) n.val := by
    rw [oddScreenPolynomial_eq H j (mem_sphere_zero_iff_norm.mp n.property), smul_smul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)), one_smul]
  have hCurrent (u : ℝ) (n : Angle) :
      normalComponent W u n = u^2 * ∑ a : Axis, ∑ b : Axis,
        velocityAngular H j a b n.val * Q (u • n.val) a b := by
    simp only [normalComponent,W,X,oddVectorPolynomial_scale, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [show Q (u • n.val) b a = Q (u • n.val) a b from (hQsymm _).apply a b,
        show oddVectorPolynomial C n.val a = oddCurl (H.atMode (oddQuadrupoleMode j)) n.val a from
          congrFun (hX n) a]
      unfold velocityAngular
      ring
  have hDiv (x : Space3) : divergence W x =
      ∑ i : Axis, ∑ j : Axis, Q x i j * partialD (fun y => X y j) i x := by
    have he (i : Axis) :
        partialD (W i) i x = ∑ j : Axis,
          (partialD (fun y => Q y i j) i x * X x j +
            Q x i j * partialD (fun y => X y j) i x) := by
      unfold W
      rw [partialD_sum (f := fun j y => Q y i j * X y j) Finset.univ
        (fun j _ => ((hQ i j).differentiable one_ne_zero x).mul
          ((oddVectorPolynomial_smooth C j 1).differentiable one_ne_zero x))]
      exact Finset.sum_congr rfl fun j _ => by
        rw [partialD_mul (f := fun y => Q y i j) (g := fun y => X y j)
          ((hQ i j).differentiable one_ne_zero x)
          ((oddVectorPolynomial_smooth C j 1).differentiable one_ne_zero x)]
        ring
    simp_rw [divergence,he,Finset.sum_add_distrib]
    conv_lhs =>
      arg 1
      rw [Finset.sum_comm]
      arg 2
      intro j
      rw [← Finset.sum_mul, hQdiv j x, zero_mul]
    simp
  have hDivSphere (u : ℝ) (n : Angle) : divergence W (u • n.val) =
      u * ((∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val * Q (u • n.val) a b) -
        Real.sqrt 12 * dot3 (Q (u • n.val)) (tensorHarmonic H (oddQuadrupoleMode j) n.val)) := by
    rw [hDiv]
    have he (i b : Axis) : Q (u • n.val) i b *
        partialD (fun y => X y b) i (u • n.val) =
        u * (Q (u • n.val) i b * partialD (fun y => oddVectorPolynomial C y b) i n.val) := by
      rw [show partialD (fun y => X y b) i (u • n.val) =
        u * partialD (fun y => oddVectorPolynomial C y b) i n.val from
          oddVectorPolynomial_partial_scale C n.val u i b]
      ring
    simp_rw [he, ← Finset.mul_sum]
    rw [oddPolynomial_dot_partial C _ (hQsymm _), hS n]
    have heQ : (∑ a : Axis, ∑ b : Axis, Q (u • n.val) a b *
        (n.val a * oddVectorPolynomial C n.val b)) =
        ∑ a : Axis, ∑ b : Axis, velocityAngular H j a b n.val * Q (u • n.val) a b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [show Q (u • n.val) b a = Q (u • n.val) a b from (hQsymm _).apply a b,
          show oddVectorPolynomial C n.val a = oddCurl (H.atMode (oddQuadrupoleMode j)) n.val a from
            congrFun (hX n) a]
        unfold velocityAngular
        ring
    rw [heQ]
    simp only [dot3,Matrix.smul_apply,smul_eq_mul, ← Finset.mul_sum, mul_left_comm]
  let G (u : ℝ) := u^2 * ∫ n : Angle, divergence W (u • n.val) ∂solid
  have hK : Continuous (divergence W) := continuous_finsetSum _ fun i _ =>
    QG.Geometry.partialD_continuous (hW i) i
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hG : Continuous G := by
    have hh : Continuous (fun p : ℝ × Angle => divergence W (p.1 • p.2.val)) :=
      hK.comp (continuous_fst.smul continuous_snd.subtype_val)
    have he := continuous_parametric_integral_of_continuous (μ := solid)
      (f := fun t (n : Angle) => divergence W (t • n.val)) hh isCompact_univ
    simp only [setIntegral_univ] at he
    have hPow : Continuous (fun u : ℝ => u^2) := continuous_id.pow 2
    exact hPow.mul he
  have hFlux (u : ℝ) (hu : 0 < u) : (∫ t in 0..u, G t) = u^4 * q u := by
    rw [← polar_ball hK hu, divergence_ball_local hW hu]
    change u^2 * (∫ n : Angle, normalComponent W u n ∂solid) = _
    simp_rw [hCurrent]
    rw [integral_const_mul]
    change u^2 * (u^2 * q u) = _
    ring
  have hDeriv := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 r)
    hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have he : (fun u => u^4 * q u) =ᶠ[𝓝 r] (fun u => ∫ t in 0..u, G t) := by
    filter_upwards [Ioi_mem_nhds hr] with u hu
    exact (hFlux u hu).symm
  have hq : DifferentiableAt ℝ q r :=
    (oddQuadrupoleMixedPosition_hasDerivAt c H j t hz hs hSupp hr).differentiableAt
  have hd := (((hasDerivAt_id' r).pow 4).mul hq.hasDerivAt).unique
    (hDeriv.congr_of_eventuallyEq he)
  have hQsky : Continuous (fun n : Angle => ∑ a : Axis, ∑ b : Axis,
      velocityAngular H j a b n.val * Q (r • n.val) a b) := by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact ((velocityAngular_continuous H j a b).comp continuous_subtype_val).mul
      ((hQ a b).continuous.comp ((continuous_const_smul r).comp continuous_subtype_val))
  have hSsky : Continuous (fun n : Angle =>
      dot3 (Q (r • n.val)) (tensorHarmonic H (oddQuadrupoleMode j) n.val)) := by
    have hS' (a b : Axis) : Continuous (fun n : Angle =>
        tensorHarmonic H (oddQuadrupoleMode j) n.val a b) := by
      apply Continuous.congr
        ((continuous_const.mul ((oddScreenPolynomial_smooth C a b 0).continuous.comp
          continuous_subtype_val)) : Continuous (fun n : Angle =>
          (Real.sqrt 12)⁻¹ * oddScreenPolynomial C n.val a b))
      intro n
      rw [oddScreenPolynomial_eq H j (mem_sphere_zero_iff_norm.mp n.property),
        Matrix.smul_apply, smul_eq_mul]
      rfl
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hQ a b).continuous.comp ((continuous_const_smul r).comp continuous_subtype_val)).mul (hS' a b)
  have hG' : G r = r^3 * (q r - Real.sqrt 12 * s r) := by
    unfold G
    simp_rw [hDivSphere]
    rw [integral_const_mul, integral_sub
      (hQsky.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hSsky.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_const_mul]
    change r^2 * (r * (q r - Real.sqrt 12 * s r)) = _
    ring
  rw [hG'] at hd
  change 4 * r^3 * 1 * q r + r^4 * deriv q r = r^3 * (q r - Real.sqrt 12*s r) at hd
  have hh : 4 * q r + r * deriv q r = q r - Real.sqrt 12*s r := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hr.ne')
    linear_combination hd
  change s r = _
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 12)]
  linear_combination hh

end QG.Scalar.Laboratory
