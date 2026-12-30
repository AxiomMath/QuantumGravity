import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngularProjection

/-! Polynomial extension of the odd tensor harmonic on the unit sphere. -/

noncomputable section
open Filter MeasureTheory Matrix Set QG.ScalarModel QG.Geometry QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private quadrupoleMatrix quadrupoleMatrix_symm oddQuadraticScreen crossMatrix_mul_Project
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private project_as_rank_one from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private axis_decomposition from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAngularProjection

private def oddVectorPolynomial (C : Mat3) (n : Space3) : Axis → ℝ :=
  -(crossMatrix n * C) *ᵥ n.ofLp

private def oddScreenPolynomial (C : Mat3) (n : Space3) : Mat3 :=
  let M := crossMatrix n * C
  let X := oddVectorPolynomial C n
  (2 : ℝ)⁻¹ • (M + Mᵀ + vecMulVec X n.ofLp + vecMulVec n.ofLp X)

private theorem oddVectorPolynomial_eq (H : Harmonics) (j : Fin 5) (n : Space3) :
    oddVectorPolynomial ((2 : ℝ) • quadrupoleMatrix H j) n =
      (oddCurl (H.atMode (oddQuadrupoleMode j)) n).ofLp := by
  rw [oddQuadrupole_oddCurl_eq]
  let C := (2 : ℝ) • quadrupoleMatrix H j
  calc
    oddVectorPolynomial C n = -((crossMatrix n * C) *ᵥ n.ofLp) :=
      Matrix.neg_mulVec _ _
    _ = -(crossMatrix n *ᵥ (C *ᵥ n.ofLp)) := by rw [Matrix.mulVec_mulVec]
    _ = (-crossMatrix n) *ᵥ ((2 : ℝ) • (quadrupoleMatrix H j *ᵥ n.ofLp)) := by
      rw [Matrix.neg_mulVec, ← Matrix.smul_mulVec]

private theorem oddScreenPolynomial_eq (H : Harmonics) (j : Fin 5)
    {n : Space3} (hn : ‖n‖ = 1) :
    tensorHarmonic H (oddQuadrupoleMode j) n =
      (Real.sqrt 12)⁻¹ • oddScreenPolynomial ((2 : ℝ) • quadrupoleMatrix H j) n := by
  let C := (2 : ℝ) • quadrupoleMatrix H j
  let M := crossMatrix n * C
  let X := oddVectorPolynomial C n
  let a := (Project n * C).trace / 2
  have hD : crossMatrix n * TTproject n C = M + vecMulVec X n.ofLp - a • crossMatrix n := by
    simp only [TTproject, mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, crossMatrix_mul_Project]
    change M * Project n - a • crossMatrix n = _
    rw [project_as_rank_one n hn, mul_sub, mul_one, mul_vecMulVec]
    have he : vecMulVec X n.ofLp = -vecMulVec (M *ᵥ n.ofLp) n.ofLp := by
      rw [show X = -(M *ᵥ n.ofLp) from Matrix.neg_mulVec _ _, neg_vecMulVec]
    rw [he]
    abel
  rw [oddQuadrupole_tensorHarmonic_eq, one_div, Real.sqrt_inv]
  change (Real.sqrt 12)⁻¹ • ((2 : ℝ)⁻¹ •
    (crossMatrix n * TTproject n C + (crossMatrix n * TTproject n C)ᵀ)) = _
  rw [hD]
  unfold oddScreenPolynomial
  change _ = (Real.sqrt 12)⁻¹ • ((2 : ℝ)⁻¹ • (M + Mᵀ + vecMulVec X n.ofLp + vecMulVec n.ofLp X))
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_vecMulVec, crossMatrix_transpose,
    smul_neg, sub_neg_eq_add]
  abel_nf

open private coordinate_partial coordinate_smooth from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private rotationDeriv rotationDeriv_smooth rotationDeriv_mul rotationDeriv_adjoint
  solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

private theorem crossEntry_smooth (i j : Axis) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : Space3 => crossMatrix x i j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact contDiff_const | exact coordinate_smooth _ _ | exact (coordinate_smooth _ _).neg

private theorem crossEntry_partial (i j d : Axis) (x : Space3) :
    partialD (fun p => crossMatrix p i j) d x = crossMatrix (axis d) i j := by
  have hc (a : Axis) : partialD (fun p : Space3 => p a) d x = (axis d) a := by
    rw [coordinate_partial]
    simp [axis,PiLp.single_apply]
  have hn (a : Axis) : partialD (fun p : Space3 => -p a) d x = -(axis d) a := by
    exact congrFun (partialD_neg (fun p : Space3 => p a) d) x |>.trans (congrArg Neg.neg (hc a))
  have h0 : partialD (fun _ => 0) d x = 0 := by simp [partialD]
  fin_cases i <;> fin_cases j <;> first | exact hc _ | exact hn _ | exact h0

private theorem crossProduct_smooth (C : Mat3) (i j : Axis) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : Space3 => (crossMatrix x * C) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (crossEntry_smooth i k m).mul contDiff_const

private theorem crossProduct_partial (C : Mat3) (i j d : Axis) (x : Space3) :
    partialD (fun p => (crossMatrix p * C) i j) d x = (crossMatrix (axis d) * C) i j := by
  simp only [Matrix.mul_apply]
  rw [partialD_sum _ (fun k _ => ((crossEntry_smooth i k 1).differentiable one_ne_zero x).mul_const _) d]
  exact Finset.sum_congr rfl fun k _ => by
    rw [partialD_mul ((crossEntry_smooth i k 1).differentiable one_ne_zero x) (differentiableAt_const _) d,
      crossEntry_partial]
    simp [partialD, mul_comm]

private theorem matrix_times_point_smooth (C : Mat3) (i : Axis) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : Space3 => ((crossMatrix x * C) *ᵥ x.ofLp) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun k _ => (crossProduct_smooth C i k m).mul (coordinate_smooth k m)

private theorem oddVectorPolynomial_smooth (C : Mat3) (i : Axis) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : Space3 => oddVectorPolynomial C x i) := by
  simp only [oddVectorPolynomial, Matrix.neg_mulVec, Pi.neg_apply]
  exact (matrix_times_point_smooth C i m).neg

private theorem oddVectorPolynomial_partial (C : Mat3) (i d : Axis) (x : Space3) :
    partialD (fun p => oddVectorPolynomial C p i) d x =
      -(((crossMatrix (axis d) * C) *ᵥ x.ofLp) i + ((crossMatrix x * C) *ᵥ (axis d).ofLp) i) := by
  simp only [oddVectorPolynomial, Matrix.neg_mulVec, Pi.neg_apply]
  rw [show partialD (fun p => -((crossMatrix p * C) *ᵥ p.ofLp) i) d x =
      -partialD (fun p => ((crossMatrix p * C) *ᵥ p.ofLp) i) d x from
    congrFun (partialD_neg (fun p => ((crossMatrix p * C) *ᵥ p.ofLp) i) d) x]
  congr 1
  simp only [Matrix.mulVec, dotProduct]
  have hsum := partialD_sum (f := fun k p => (crossMatrix p * C) i k * p k) Finset.univ
    (fun k _ => ((crossProduct_smooth C i k 1).differentiable one_ne_zero x).mul
      ((coordinate_smooth k 1).differentiable one_ne_zero x)) d
  rw [hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [partialD_mul ((crossProduct_smooth C i k 1).differentiable one_ne_zero x)
      ((coordinate_smooth k 1).differentiable one_ne_zero x) d, crossProduct_partial, coordinate_partial]
    simp [axis, PiLp.single_apply, add_comm, mul_comm]

private theorem partialD_add_smooth {f g : Function3} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (d : Axis) (x : Space3) :
    partialD (fun y => f y + g y) d x = partialD f d x + partialD g d x := by
  unfold partialD
  rw [fderiv_fun_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x),
    _root_.add_apply]

private theorem oddScreenPolynomial_partial (C : Mat3) (i j d : Axis) (x : Space3) :
    let B := crossMatrix (axis d) * C
    let V := oddVectorPolynomial C x
    let W := fun k => -((B *ᵥ x.ofLp) k + ((crossMatrix x * C) *ᵥ (axis d).ofLp) k)
    partialD (fun p => oddScreenPolynomial C p i j) d x =
      (2 : ℝ)⁻¹ * (B i j + B j i + V i * (axis d) j + W i * x j +
        x i * W j + (axis d) i * V j) := by
  have hB (a b : Axis) := crossProduct_smooth C a b 1
  have hV (a : Axis) := oddVectorPolynomial_smooth C a 1
  have hz (a : Axis) := coordinate_smooth a 1
  simp only [oddScreenPolynomial, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    transpose_apply, vecMulVec_apply]
  rw [partialD_scale]
  dsimp only
  simp only [partialD_add_smooth (((hB i j).add (hB j i)).add ((hV i).mul (hz j)))
      ((hz i).mul (hV j)), partialD_add_smooth ((hB i j).add (hB j i)) ((hV i).mul (hz j)),
    partialD_add_smooth (hB i j) (hB j i), crossProduct_partial]
  rw [partialD_mul ((hV i).differentiable one_ne_zero x) ((hz j).differentiable one_ne_zero x),
    partialD_mul ((hz i).differentiable one_ne_zero x) ((hV j).differentiable one_ne_zero x),
    oddVectorPolynomial_partial, oddVectorPolynomial_partial, coordinate_partial, coordinate_partial]
  simp [axis, PiLp.single_apply, add_assoc]
  ring

private theorem oddScreenPolynomial_divergence_formula (C : Mat3) (hC : C.IsSymm)
    (n : Space3) (j : Axis) :
    (∑ i : Axis, (partialD (fun p => oddScreenPolynomial C p i j) i n -
      n i * ∑ d : Axis, n d * partialD (fun p => oddScreenPolynomial C p i j) d n)) =
      (7 / 2 - 3 / 2 * ∑ i : Axis, n i ^ 2) * oddVectorPolynomial C n j := by
  have h10 : C 1 0 = C 0 1 := hC.apply 0 1
  have h20 : C 2 0 = C 0 2 := hC.apply 0 2
  have h21 : C 2 1 = C 1 2 := hC.apply 1 2
  simp_rw [oddScreenPolynomial_partial]
  fin_cases j <;>
    simp [oddVectorPolynomial, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, crossMatrix,
      Fin.sum_univ_three, axis, PiLp.single_apply, h10, h20, h21] <;> ring

/-- Tangential divergence of the unnormalized odd screen polynomial.
Multiplying by the degree-two normalization gives the factor
\(2 / \sqrt{12}\) for the canonical harmonic. -/
theorem oddScreenPolynomial_sphereDivergence (C : Mat3) (hC : C.IsSymm)
    (n : Space3) (hn : ‖n‖ = 1) (j : Axis) :
    (∑ i : Axis, (partialD (fun p => oddScreenPolynomial C p i j) i n -
      n i * ∑ d : Axis, n d * partialD (fun p => oddScreenPolynomial C p i j) d n)) =
      2 * oddVectorPolynomial C n j := by
  have hNorm : (∑ i : Axis, n i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hn, one_pow]
  rw [oddScreenPolynomial_divergence_formula C hC n j, hNorm]
  norm_num

private theorem oddScreenPolynomial_smooth (C : Mat3) (i j : Axis) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x => oddScreenPolynomial C x i j) := by
  simp only [oddScreenPolynomial, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    transpose_apply, vecMulVec_apply]
  exact contDiff_const.mul (((crossProduct_smooth C i j m).add (crossProduct_smooth C j i m)).add
    ((oddVectorPolynomial_smooth C i m).mul (coordinate_smooth j m)) |>.add
    ((coordinate_smooth i m).mul (oddVectorPolynomial_smooth C j m)))

private theorem oddScreenPolynomial_normal (C : Mat3) (x : Space3) (hx : ‖x‖ = 1) (j : Axis) :
    (∑ i : Axis, x i * oddScreenPolynomial C x i j) = 0 := by
  have hn : (∑ i : Axis, x i ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  have he : (∑ i : Axis, x i * oddScreenPolynomial C x i j) =
      ((∑ i : Axis, x i ^ 2) - 1) * oddVectorPolynomial C x j / 2 := by
    simp only [oddScreenPolynomial, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, transpose_apply,
      vecMulVec_apply]
    fin_cases j <;>
      simp [oddVectorPolynomial, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply,
        dotProduct, crossMatrix, Fin.sum_univ_three] <;> ring
  rw [he, hn, sub_self, zero_mul, zero_div]

private def tangentPartial (f : Function3) (i : Axis) (x : Space3) : ℝ :=
  partialD f i x - x i * ∑ a : Axis, x a * partialD f a x

private theorem tangentPartial_eq_rotations (f : Function3) (i : Axis) {x : Space3}
    (hx : ‖x‖ = 1) :
    tangentPartial f i x = ∑ a : Axis, x a * rotationDeriv a i f x := by
  have hn : (∑ a : Axis, x a ^ 2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  unfold tangentPartial rotationDeriv
  simp_rw [mul_sub, Finset.sum_sub_distrib,
    show ∀ a : Axis, x a * (x a * partialD f i x) = x a ^ 2 * partialD f i x from
      fun a => by ring,
    show ∀ a : Axis, x a * (x i * partialD f a x) = x i * (x a * partialD f a x) from
      fun a => by ring, ← Finset.sum_mul, ← Finset.mul_sum, hn, one_mul]

private theorem tangentPartial_eq_screenAxis (f : Function3) (i : Axis) (x : Space3) :
    tangentPartial f i x = fderiv ℝ f x (screenAxis x i) := by
  unfold tangentPartial screenAxis
  rw [map_sub, map_smul]
  have he : fderiv ℝ f x x = ∑ a : Axis, x a * partialD f a x := by
    conv_lhs =>
      arg 2
      rw [← axis_decomposition x]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, partialD]
  change _ = partialD f i x - x i * fderiv ℝ f x x
  rw [he]

private theorem oddScreenPolynomial_rotationDivergence (C : Mat3) (hC : C.IsSymm)
    {x : Space3} (hx : ‖x‖ = 1) (j : Axis) :
    (∑ i : Axis, ∑ a : Axis, rotationDeriv a i (fun y => y a * oddScreenPolynomial C y i j) x) =
      2 * oddVectorPolynomial C x j := by
  have hrot (i a : Axis) : rotationDeriv a i (fun y => y a * oddScreenPolynomial C y i j) x =
      x a * rotationDeriv a i (fun y => oddScreenPolynomial C y i j) x +
        ((if a = i then x a else 0) - x i) * oddScreenPolynomial C x i j := by
    rw [rotationDeriv_mul a i ((coordinate_smooth a 1).differentiable one_ne_zero x)
      ((oddScreenPolynomial_smooth C i j 1).differentiable one_ne_zero x)]
    have he : rotationDeriv a i (fun y => y a) x = (if a = i then x a else 0) - x i := by
      unfold rotationDeriv
      rw [coordinate_partial, coordinate_partial, ite_eq_left rfl, mul_one]
      split_ifs <;> ring
    rw [he, mul_comm (oddScreenPolynomial C x i j)]
  have hsum (i : Axis) :
      (∑ a : Axis, ((if a = i then x a else 0) - x i) * oddScreenPolynomial C x i j) =
        -(2 * (x i * oddScreenPolynomial C x i j)) := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib]
    have hs : (∑ a : Axis, if a = i then x a else 0) = x i := by simp
    have hc : (∑ _ : Axis, x i) = 3 * x i := by norm_num [Finset.sum_const, Axis]
    rw [hs, hc, show x i - 3 * x i = -(2 * x i) by ring, neg_mul, mul_assoc]
  have hi (i : Axis) :
      (∑ a : Axis, rotationDeriv a i (fun y => y a * oddScreenPolynomial C y i j) x) =
      tangentPartial (fun y => oddScreenPolynomial C y i j) i x -
        2 * (x i * oddScreenPolynomial C x i j) := by
    simp_rw [hrot]
    rw [Finset.sum_add_distrib, hsum, tangentPartial_eq_rotations _ i hx, sub_eq_add_neg]
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, oddScreenPolynomial_normal C x hx j, mul_zero, sub_zero]
  exact oddScreenPolynomial_sphereDivergence C hC x hx j

private theorem oddScreenPolynomial_green (C : Mat3) (hC : C.IsSymm) (j : Axis)
    {f : Function3} (hf : ContDiff ℝ 1 f) :
    (∫ n : Angle, ∑ i : Axis, oddScreenPolynomial C n.val i j * tangentPartial f i n.val ∂solid) =
      -2 * ∫ n : Angle, oddVectorPolynomial C n.val j * f n.val ∂solid := by
  let S (i j : Axis) (x : Space3) := oddScreenPolynomial C x i j
  let F (i a : Axis) (x : Space3) := x a * S i j x
  have hF (i a : Axis) : ContDiff ℝ 1 (F i a) :=
    (coordinate_smooth a 1).mul (oddScreenPolynomial_smooth C i j 1)
  have hLeft (i a : Axis) :
      Integrable (fun n : Angle => F i a n.val * rotationDeriv a i f n.val) solid :=
    solid_continuous_integrable ((hF i a).continuous.mul (rotationDeriv_smooth hf a i).continuous)
  have hRight (i a : Axis) :
      Integrable (fun n : Angle => rotationDeriv a i (F i a) n.val * f n.val) solid :=
    solid_continuous_integrable ((rotationDeriv_smooth (hF i a) a i).continuous.mul hf.continuous)
  calc
    _ = ∫ n : Angle, ∑ i : Axis, ∑ a : Axis, F i a n.val * rotationDeriv a i f n.val ∂solid := by
      apply integral_congr_ae
      exact ae_of_all _ fun n => Finset.sum_congr rfl fun i _ => by
        rw [tangentPartial_eq_rotations f i (mem_sphere_zero_iff_norm.mp n.property), Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by dsimp [F,S]; ring
    _ = -(∫ n : Angle, ∑ i : Axis, ∑ a : Axis, rotationDeriv a i (F i a) n.val * f n.val ∂solid) := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => hLeft i a)),
        integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun a _ => hRight i a))]
      have hLi (i : Axis) := integral_finsetSum Finset.univ (fun a _ => hLeft i a)
      have hRi (i : Axis) := integral_finsetSum Finset.univ (fun a _ => hRight i a)
      simp_rw [hLi, hRi, rotationDeriv_adjoint (hF _ _) hf,
        Finset.sum_neg_distrib]
    _ = _ := by
      have he (n : Angle) : (∑ i : Axis, ∑ a : Axis, rotationDeriv a i (F i a) n.val * f n.val) =
          2 * (oddVectorPolynomial C n.val j * f n.val) := by
        simp_rw [← Finset.sum_mul]
        rw [show (∑ i : Axis, ∑ a : Axis, rotationDeriv a i (F i a) n.val) =
          2 * oddVectorPolynomial C n.val j from
            oddScreenPolynomial_rotationDivergence C hC (mem_sphere_zero_iff_norm.mp n.property) j,
          mul_assoc]
      rw [integral_congr_ae (ae_of_all _ he), integral_const_mul, neg_mul]

/-- Integration by parts against a column of the canonical odd tensor harmonic.
The derivative acts in the screen direction and the scalar need only be smooth
locally away from the origin. -/
theorem oddQuadrupole_screenGreen (H : Harmonics) (j : Fin 5) (b : Axis)
    {f : Function3} (hf : ∀ x : Space3, x ≠ 0 → ContDiffAt ℝ 1 f x) :
    (∫ n : Angle, ∑ i : Axis, tensorHarmonic H (oddQuadrupoleMode j) n.val i b *
      fderiv ℝ f n.val (screenAxis n.val i) ∂solid) =
      (-2 / Real.sqrt 12) * ∫ n : Angle,
        oddCurl (H.atMode (oddQuadrupoleMode j)) n.val b * f n.val ∂solid := by
  let C := (2 : ℝ) • quadrupoleMatrix H j
  have hC : C.IsSymm := by
    unfold C IsSymm
    rw [Matrix.transpose_smul, quadrupoleMatrix_symm H j]
  let u (x : Space3) := 4 * ‖x‖ ^ 2 - 1
  let F (x : Space3) := Real.smoothTransition (u x) * f x
  have hu : ContDiff ℝ 1 u :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const
  have hχ : ContDiff ℝ 1 (fun x => Real.smoothTransition (u x)) :=
    Real.smoothTransition.contDiff.comp hu
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hneg : ∀ᶠ x in 𝓝 (0 : Space3), u x < 0 :=
        hu.continuous.continuousAt.eventually_lt continuousAt_const (by norm_num [u])
      exact hneg.mono fun x hx => by simp [F,Real.smoothTransition.zero_of_nonpos hx.le]
    · exact hχ.contDiffAt.mul (hf x hx)
  have he (n : Angle) : F =ᶠ[𝓝 n.val] f := by
    have hpos : ∀ᶠ x in 𝓝 n.val, 1 < u x :=
      continuousAt_const.eventually_lt hu.continuous.continuousAt
        (by norm_num [u,mem_sphere_zero_iff_norm.mp n.property])
    exact hpos.mono fun x hx => by simp [F,Real.smoothTransition.one_of_one_le hx.le]
  have hLeft (n : Angle) :
      (∑ i : Axis, tensorHarmonic H (oddQuadrupoleMode j) n.val i b *
        fderiv ℝ f n.val (screenAxis n.val i)) =
      (Real.sqrt 12)⁻¹ * ∑ i : Axis, oddScreenPolynomial C n.val i b * tangentPartial F i n.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [oddScreenPolynomial_eq H j (mem_sphere_zero_iff_norm.mp n.property),
      Matrix.smul_apply, smul_eq_mul, tangentPartial_eq_screenAxis, (he n).fderiv_eq]
    ring
  have hRight (n : Angle) : oddVectorPolynomial C n.val b * F n.val =
      oddCurl (H.atMode (oddQuadrupoleMode j)) n.val b * f n.val := by
    rw [(he n).eq_of_nhds]
    exact congrArg (fun v : Axis → ℝ => v b * f n.val) (oddVectorPolynomial_eq H j n.val)
  rw [integral_congr_ae (ae_of_all _ hLeft), integral_const_mul,
    oddScreenPolynomial_green C hC b hF, integral_congr_ae (ae_of_all _ hRight)]
  ring

end QG.Scalar.Laboratory
