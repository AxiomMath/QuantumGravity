import QG.Scalar.Scattering.PhaseSpace.CollisionBoostEvaluation
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostSpin

/-! Exact Lorentz transport of the real external basis, modulo the one
transverse pure gauge seen by a Ward identity. -/

noncomputable section
open scoped Matrix InnerProductSpace ComplexConjugate Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass
open QG.Scalar.Fields (transverse real_inner_sum)
open private slotValue slotValue_lorentz slotValue_test slotValue_tt ttBasis_bilinear
  screenTest screenTest_orthogonal from QG.Scalar.Scattering.PhaseSpace.CollisionBoostEvaluation
open private basisMode_covariantScreen from QG.Scalar.Scattering.Collision.Occupation.MarkedLorentz
open private inner_axis_left inner_axis_right axis_coord minkowski_null_ortho from QG.Boson.Boost.Screen

private theorem transverse_null_eq {k : Space3} (hk : k ≠ 0) {p : Four}
    (hp : minkowski (nullVec k) p = 0) :
    transverse k p.2 = p.2 - (p.1 / ‖k‖) • k := by
  rw [transverse, minkowski_null_ortho hp]
  congr 2
  field_simp [norm_ne_zero_iff.mpr hk]

private theorem transverse_null_inner {k : Space3} (hk : k ≠ 0) {p q : Four}
    (hp : minkowski (nullVec k) p = 0)
    (hq : minkowski (nullVec k) q = 0) :
    ⟪transverse k p.2, q.2⟫_ℝ = minkowski p q := by
  rw [transverse_null_eq hk hp, inner_sub_left, real_inner_smul_left,
    minkowski_null_ortho hq, minkowski]
  field_simp [norm_ne_zero_iff.mpr hk]
  ring

private theorem screenTest_metric (k : Space3) (i j : Axis) :
    minkowski (screenTest k i) (screenTest k j) = Project k i j := by
  rw [minkowski, screenTest, screenTest, inner_axis_left, axis_coord]
  simp only [Project, Matrix.of_apply, kr]
  ring

private theorem transverse_inverse_test (A : Lorentz) (k : Space3) (i a : Axis) :
    transverse k (A.L.symm (screenTest (momentumMap A k) i)).2 a =
      screenMap A k a i := by
  let z : Four := (0, axis a - (k a / ‖k‖ ^ 2) • k)
  let y := screenTest (momentumMap A k) i
  have he : transverse k (A.L.symm y).2 a = minkowski z (A.L.symm y) := by
    simp only [transverse, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, minkowski,
      z, neg_zero, zero_mul, zero_add, inner_sub_left, real_inner_smul_left, inner_axis_left]
    ring
  calc
    _ = minkowski z (A.L.symm y) := he
    _ = minkowski (A.L z) y := by rw [← A.metric z (A.L.symm y), A.L.apply_symm_apply]
    _ = screenMap A k a i := by
      change -(A.L z).1 * (momentumMap A k i / ‖momentumMap A k‖) +
        ⟪(A.L z).2, axis i⟫_ℝ =
        ((A.L z).2 - ((A.L z).1 / (A.L (nullVec k)).1) • (A.L (nullVec k)).2) i
      rw [inner_axis_right, momentum_null]
      simp only [nullVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

private theorem ttBasis_screen_transport (A : Lorentz) {k : Space3} (hk : k ≠ 0)
    (a b i j : Axis) :
    (∑ r, ∑ s, screenMap A k a r * screenMap A k b s *
      ttBasisCoeff (momentumMap A k) i j r s) =
      (screenMap A k a i * screenMap A k b j + screenMap A k a j * screenMap A k b i -
        Project k a b * Project (momentumMap A k) i j) / 2 := by
  have he (r s : Axis) : ttBasisCoeff (momentumMap A k) i j r s =
      ttBasisCoeff (momentumMap A k) r s i j := by
    unfold ttBasisCoeff
    rw [project_symm _ i r, project_symm _ j s, project_symm _ i s, project_symm _ j r]
    ring
  have hT (c : Axis) : transverse (momentumMap A k) (screenMap A k c) = screenMap A k c := by
    rw [transverse, real_inner_sum, screenMap_orthogonal A hk, zero_div, zero_smul, sub_zero]
  rw [Finset.sum_comm]
  simp_rw [he, mul_right_comm (screenMap A k a _) (screenMap A k b _)]
  rw [ttBasis_bilinear, hT, hT, real_inner_sum, screenMap_gram A hk]
  simp only [Project, Matrix.of_apply, kr]
  ring

private theorem boosted_tt_entry (A : Lorentz) {k : Space3} (hk : k ≠ 0)
    (a b i j : Axis) :
    let l := momentumMap A k
    let T := (lorentzMode A (basisMode k (tt a b))).1
    spatialRepresentative (nullVec l) T i.succ j.succ =
      ((∑ r, ∑ s, screenMap A k a r * screenMap A k b s * ttBasisCoeff l i j r s : ℝ) : ℂ) := by
  intro l T
  let x (i : Axis) := A.L.symm (screenTest l i)
  have hx (i : Axis) : A.L (x i) = screenTest l i := A.L.apply_symm_apply _
  have ht (i : Axis) : minkowski (nullVec k) (x i) = 0 := by
    rw [← A.metric, momentum_null, hx]
    exact screenTest_orthogonal (momentum_ne_zero A hk) i
  have hT : CovariantScreen (nullVec l) T := by
    rw [show nullVec l = A.L (nullVec k) from (momentum_null A k).symm]
    exact lorentz_covariantScreen A _ (basisMode_covariantScreen hk (tt a b))
  rw [← slotValue_test (momentum_ne_zero A hk) T hT, ← hx, ← hx]
  change slotValue (lorentzMode A (basisMode k (tt a b))).1 (A.L (x i)) (A.L (x j)) = _
  rw [slotValue_lorentz, slotValue_tt, transverse_null_inner hk (ht i) (ht j),
    ← A.metric (x i), hx, hx, screenTest_metric, ttBasis_screen_transport A hk]
  simp only [x, l, transverse_inverse_test]
  ring

private def boostWeight (A : Lorentz) (k : Space3) : Component → Component → ℝ
  | .inr _, .inr _ => 1
  | .inl (a,b), .inl (i,j) => screenMap A k a i * screenMap A k b j
  | _, _ => 0

private theorem boostWeight_cast (A : Lorentz) (k : Space3) (a b : Component) :
    (boostWeight A k a b : ℂ) = componentTransport A.L k a b := by
  rcases a with ⟨r,s⟩ | u <;> rcases b with ⟨i,j⟩ | v <;>
    simp [boostWeight, componentTransport, screenMap, screenTransport]

private theorem boosted_basisMode (A : Lorentz) {k : Space3} (hk : k ≠ 0) (d : Component) :
    let l := momentumMap A k
    ∃ g : Index → ℂ, (∑ i : Index, (at4 (nullVec l) i : ℂ) * g i) = 0 ∧
      lorentzMode A (basisMode k d) =
        (∑ c, (boostWeight A k d c : ℂ) • basisMode l c) +
          (gaugeTensor (nullVec l) g, 0) := by
  intro l
  rcases d with ⟨a,b⟩ | ⟨⟩
  · let T := (lorentzMode A (basisMode k (tt a b))).1
    let S := spatialRepresentative (nullVec l) T
    have hT : CovariantScreen (nullVec l) T := by
      rw [show nullVec l = A.L (nullVec k) from (momentum_null A k).symm]
      exact lorentz_covariantScreen A _ (basisMode_covariantScreen hk (tt a b))
    have hS := spatialRepresentative_covariantScreen _ (minkowski_null_self l) _ hT
    have h0 (i : Index) : S 0 i = 0 :=
      spatialRepresentative_zero_left _ (norm_ne_zero_iff.mpr (momentum_ne_zero A hk)) T i
    have h1 (i : Index) : S i 0 = 0 := (hS.1 _ _).trans (h0 i)
    have he : (∑ c, (boostWeight A k (tt a b) c : ℂ) • basisMode l c) = (S, (0 : ℂ)) := by
      rw [Fintype.sum_sum_type]
      simp only [tt, boostWeight, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero,
        add_zero, Fintype.sum_prod_type]
      change (∑ i, ∑ j, (↑(screenMap A k a i * screenMap A k b j) : ℂ) •
        spatialPolarization (TTproject l (symmetricBasis i j))) = _
      apply Prod.ext
      · ext i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        all_goals simp only [Prod.fst_sum, Prod.smul_fst, Matrix.sum_apply, Matrix.smul_apply,
          spatialPolarization, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply,
          smul_eq_mul, mul_zero, Finset.sum_const_zero, h0, h1, ttBasis_apply]
        simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
          (boosted_tt_entry A hk a b i j).symm
      · simp [Prod.snd_sum, spatialPolarization]
    refine ⟨timeGaugeVector _ T, timeGaugeVector_transverse _ (minkowski_null_self l) T hT, ?_⟩
    rw [show Sum.inl (a,b) = tt a b from rfl, he]
    apply Prod.ext
    · exact (sub_add_cancel T (gaugeTensor (nullVec l) (timeGaugeVector _ T))).symm
    · simp [lorentzMode, tt, basisMode, spatialPolarization]
  · refine ⟨0, by simp, ?_⟩
    rw [lorentzMode_basisMode_scalar, Fintype.sum_sum_type]
    simp [boostWeight, gaugeTensor, l]
    ext i j
    rfl

end QG.Scalar.Scattering
