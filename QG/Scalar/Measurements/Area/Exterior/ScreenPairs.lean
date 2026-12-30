import QG.Scalar.Measurements.Area.Exterior.ScreenQuartic
import QG.Scalar.Measurements.Area.Exterior.ScreenRotation
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-! Paired Cartesian contractions on the original scalar and tensor screens. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Scalar.Barriers
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Exterior

open private screenPair screenPair_symmetric screenPair_transverse screenPair_trace screenPair_repr
  orthonormalBasis_product_sum from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsAxial
open private canonical_tensor_screen from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation
open private exists_screenTurn repr_planeGram turnScale turnScale_sq
  from QG.Scalar.Measurements.Area.Exterior.ScreenRotation

set_option maxHeartbeats 1000000

/-- The real Cartesian quadratic formed by a canonical angular row. -/
def tensorQuadratic (j : ModeIndex) (k d : Space3) : ℝ :=
  ∑ i : Axis, ∑ a : Axis, d i * d a * angularFiber modes j (‖k‖⁻¹ • k) (tt i a)

private theorem basisContraction (b : OrthonormalBasis Axis ℝ Space3)
    (f g : Axis → ℂ) :
    (∑ i : Axis, (∑ a : Axis, f a * (b i a : ℂ)) * (∑ a : Axis, g a * (b i a : ℂ))) =
     ∑ a, f a * g a := by
  let V (i a c : Axis) := f a * g c * ((b i a * b i c : ℝ) : ℂ)
  calc
    _ = ∑ i, ∑ a, ∑ c, V i a c := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      simp only [V, Complex.ofReal_mul]
      ring
    _ = ∑ a, ∑ c, ∑ i, V i a c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      simp only [V, ← Finset.mul_sum, ← Complex.ofReal_sum, orthonormalBasis_product_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp [apply_ite Complex.ofReal, mul_ite, eq_comm (a := a)]

private theorem screenPair_basisInner (b : OrthonormalBasis Axis ℝ Space3) (G H : Fibre) :
    (∑ i, ∑ j, screenPair G (b i) (b j) * screenPair H (b i) (b j)) =
      ∑ i : Axis, ∑ j : Axis, G (tt i j) * H (tt i j) := by
  have h (T : Fibre) (i j : Axis) :
      screenPair T (b i) (b j) = ∑ a : Axis, (∑ c : Axis, T (tt a c) * (b j c : ℂ)) * (b i a : ℂ) := by
    unfold screenPair
    simp only [Finset.sum_mul, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [Finset.sum_comm]
  simp_rw [h, basisContraction b]
  rw [Finset.sum_comm]
  simp_rw [basisContraction b]

private theorem screenPair_axis_normal {k : Space3} {T : Fibre} (hT : Screen k T)
    (b : OrthonormalBasis Axis ℝ Space3) (hb : b 0 = ‖k‖⁻¹ • k) (v : Space3) :
    screenPair T (b 0) v = 0 := by
  rw [hb]
  calc
    _ = ((‖k‖⁻¹ : ℝ) : ℂ) * screenPair T k v := by
      unfold screenPair
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [screenPair_transverse hT, mul_zero]

private theorem screenPair_axis_diagonal {k : Space3} {T : Fibre} (hT : Screen k T)
    (b : OrthonormalBasis Axis ℝ Space3) (hb : b 0 = ‖k‖⁻¹ • k) :
    screenPair T (b 2) (b 2) = -screenPair T (b 1) (b 1) := by
  have h := screenPair_trace hT b
  rw [Fin.sum_univ_three, screenPair_axis_normal hT b hb, zero_add] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem screenPair_transverse_coords {k : Space3} {T : Fibre} (hT : Screen k T)
    (b : OrthonormalBasis Axis ℝ Space3) (hb : b 0 = ‖k‖⁻¹ • k) (d : Space3) :
    screenPair T d d =
      screenPair T (b 1) (b 1) * ((b.repr d 1 : ℂ)^2 - (b.repr d 2 : ℂ)^2) +
        2 * screenPair T (b 1) (b 2) * (b.repr d 1 : ℂ) * (b.repr d 2 : ℂ) := by
  have h0 (v : Space3) : screenPair T (b 0) v = 0 := screenPair_axis_normal hT b hb v
  have h0' (v : Space3) : screenPair T v (b 0) = 0 :=
    (screenPair_symmetric hT v (b 0)).trans (h0 v)
  rw [screenPair_repr b T d d]
  simp only [Fin.sum_univ_three, h0, h0', zero_mul, zero_add,
    screenPair_axis_diagonal hT b hb, screenPair_symmetric hT (b 2) (b 1), Complex.ofReal_mul]
  ring

private theorem screenPair_turn_coords {k : Space3} {T : Fibre} (hT : Screen k T)
    (b : OrthonormalBasis Axis ℝ Space3) (hb : b 0 = ‖k‖⁻¹ • k)
    (J : Space3 ≃ₗᵢ[ℝ] Space3)
    (hJ : ∀ d : Space3, (b.repr (J d)).ofLp =
      ![b.repr d 0, turnScale * (b.repr d 1-b.repr d 2), turnScale * (b.repr d 1+b.repr d 2)])
    (d : Space3) :
    screenPair T (J d) (J d) =
      -2 * screenPair T (b 1) (b 1) * (b.repr d 1 : ℂ) * (b.repr d 2 : ℂ) +
        screenPair T (b 1) (b 2) * ((b.repr d 1 : ℂ)^2 - (b.repr d 2 : ℂ)^2) := by
  rw [screenPair_transverse_coords hT b hb]
  have h1 : b.repr (J d) 1 = turnScale * (b.repr d 1 - b.repr d 2) :=
    congrFun (hJ d) (1 : Axis)
  have h2 : b.repr (J d) 2 = turnScale * (b.repr d 1 + b.repr d 2) :=
    congrFun (hJ d) (2 : Axis)
  rw [h1, h2]
  push_cast
  have hs : (turnScale : ℂ)^2 = 1/2 := by
    have h := congrArg Complex.ofReal turnScale_sq
    push_cast at h
    exact h
  linear_combination
    (-4 * screenPair T (b 1) (b 1) * (b.repr d 1 : ℂ) * (b.repr d 2 : ℂ) +
      2 * screenPair T (b 1) (b 2) * ((b.repr d 1 : ℂ)^2 - (b.repr d 2 : ℂ)^2)) * hs

private theorem screenPair_double_contraction {k : Space3} (hk : k ≠ 0)
    {G H : Fibre} (hG : Screen k G) (hH : Screen k H)
    (b : OrthonormalBasis Axis ℝ Space3) (hb : b 0 = ‖k‖⁻¹ • k)
    (J : Space3 ≃ₗᵢ[ℝ] Space3)
    (hJ : ∀ d : Space3, (b.repr (J d)).ofLp =
      ![b.repr d 0, turnScale * (b.repr d 1-b.repr d 2), turnScale * (b.repr d 1+b.repr d 2)])
    (d : Space3) :
    2 * (‖k‖ : ℂ)^4 *
      (screenPair G d d * screenPair H d d + screenPair G (J d) (J d) * screenPair H (J d) (J d)) =
      (planeGram k d : ℂ)^2 * ∑ i : Axis, ∑ a : Axis, G (tt i a) * H (tt i a) := by
  have hInner :
      (∑ i : Axis, ∑ a : Axis, G (tt i a) * H (tt i a)) =
       2 * (screenPair G (b 1) (b 1) * screenPair H (b 1) (b 1) +
         screenPair G (b 1) (b 2) * screenPair H (b 1) (b 2)) := by
    rw [← screenPair_basisInner b G H]
    have hG0 (v : Space3) : screenPair G v (b 0) = 0 :=
      (screenPair_symmetric hG v (b 0)).trans (screenPair_axis_normal hG b hb v)
    have hH0 (v : Space3) : screenPair H v (b 0) = 0 :=
      (screenPair_symmetric hH v (b 0)).trans (screenPair_axis_normal hH b hb v)
    simp only [Fin.sum_univ_three, screenPair_axis_normal hG b hb, screenPair_axis_normal hH b hb,
      hG0, hH0, zero_mul, zero_add, screenPair_axis_diagonal hG b hb,
      screenPair_axis_diagonal hH b hb, screenPair_symmetric hG (b 2) (b 1),
      screenPair_symmetric hH (b 2) (b 1)]
    ring
  rw [screenPair_transverse_coords hG b hb d, screenPair_transverse_coords hH b hb d,
    screenPair_turn_coords hG b hb J hJ d, screenPair_turn_coords hH b hb J hJ d,
    hInner, repr_planeGram hk b hb]
  push_cast
  ring

private theorem weighted_integral_of_average (J : Space3 ≃ₗᵢ[ℝ] Space3)
    (w a b : Space3 → ℝ) (c e : ℝ) (hw : ∀ x, w (J x) = w x)
    (ha : Integrable (fun x => w x * a x) volume)
    (hAvg : ∀ x, c * (a x + a (J x)) = b x * e) :
    (∫ x, w x * ((2*c) * a x)) = (∫ x, w x * b x) * e := by
  let F := fun x => w x * a x
  have hP := J.measurePreserving
  have hComp : Integrable (fun x => F (J x)) volume := hP.integrable_comp_of_integrable ha
  have hMeasure := hP.integral_comp' (f := J.toMeasurableEquiv) F
  change (∫ x, F (J x)) = ∫ x, F x at hMeasure
  have hEq : (fun x => c * (F x + F (J x))) = fun x => w x * b x * e := by
    funext x
    change c * (w x * a x + w (J x) * a (J x)) = _
    rw [hw]
    calc
      _ = w x * (c * (a x + a (J x))) := by ring
      _ = _ := by rw [hAvg]; ring
  have h := congrArg (fun f : Space3 → ℝ => ∫ x, f x) hEq
  change (∫ x, c * (F x + F (J x))) = ∫ x, (w x * b x) * e at h
  rw [integral_const_mul, integral_add ha hComp, hMeasure, integral_mul_const] at h
  calc
    (∫ x, w x * ((2*c) * a x)) = ∫ x, (2*c) * F x := integral_congr_ae (ae_of_all _ fun x => by
      change w x * ((2*c) * a x) = (2*c) * (w x * a x)
      ring)
    _ = _ := by rw [integral_const_mul, ← h]; ring

/-- One rotation about the nonzero momentum gives the product identity for
every pair of nonscalar canonical rows. Its Lebesgue integral averages the
two polarizations for any invariant weight with integrable weighted product. -/
theorem exists_tensorQuadratic_quarterTurn {k : Space3} (hk : k ≠ 0) :
    ∃ J : Space3 ≃ₗᵢ[ℝ] Space3, J k = k ∧
      ∀ (j l : ModeIndex), j.type ≠ .scalar → l.type ≠ .scalar →
      let S := ∑ i : Axis, ∑ a : Axis,
        angularFiber modes j (‖k‖⁻¹ • k) (tt i a) * angularFiber modes l (‖k‖⁻¹ • k) (tt i a)
      (∀ d : Space3,
        2 * ‖k‖^4 * (tensorQuadratic j k d * tensorQuadratic l k d +
          tensorQuadratic j k (J d) * tensorQuadratic l k (J d)) = (planeGram k d)^2 * S) ∧
      (∀ w : Space3 → ℝ, (∀ d, w (J d) = w d) →
        Integrable (fun d => w d * (tensorQuadratic j k d * tensorQuadratic l k d)) volume →
        (∫ d, w d * (4 * ‖k‖^4 * (tensorQuadratic j k d * tensorQuadratic l k d))) =
          (∫ d, w d * (planeGram k d)^2) * S) := by
  obtain ⟨b, J, hb, hFix, hJ⟩ := exists_screenTurn hk
  refine ⟨J, hFix, ?_⟩
  intro j l hj hl S
  let n : Angle := ⟨‖k‖⁻¹ • k, mem_sphere_zero_iff_norm.mpr (by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)])⟩
  let F (m : ModeIndex) : Fibre := fun a => (angularFiber modes m n.val a : ℂ)
  have hScreen (m : ModeIndex) (hm : m.type ≠ .scalar) : Screen k (F m) :=
    QG.Scalar.Scattering.screen_of_smul
      (inv_ne_zero (norm_ne_zero_iff.mpr hk)) (canonical_tensor_screen m hm n)
  have hQ (m : ModeIndex) (d : Space3) :
      screenPair (F m) d d = (tensorQuadratic m k d : ℂ) := by
    simp only [screenPair, tensorQuadratic, F, n, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hS : (∑ i : Axis, ∑ a : Axis, F j (tt i a) * F l (tt i a)) = (S : ℂ) := by
    simp only [S, F, n, Complex.ofReal_sum, Complex.ofReal_mul]
  have hPoint (d : Space3) :
      2 * ‖k‖^4 * (tensorQuadratic j k d * tensorQuadratic l k d +
        tensorQuadratic j k (J d) * tensorQuadratic l k (J d)) = (planeGram k d)^2 * S := by
    have h := screenPair_double_contraction hk (hScreen j hj) (hScreen l hl) b hb J hJ d
    rw [hQ, hQ, hQ, hQ, hS] at h
    exact_mod_cast h
  refine ⟨hPoint, fun w hw ha => ?_⟩
  have h := weighted_integral_of_average J w (fun d => tensorQuadratic j k d * tensorQuadratic l k d)
    (fun d => (planeGram k d)^2) (2 * ‖k‖^4) S hw ha hPoint
  rwa [show 2 * (2 * ‖k‖^4) = 4 * ‖k‖^4 by ring] at h

end QG.Scalar.Measurements.Area.Exterior
