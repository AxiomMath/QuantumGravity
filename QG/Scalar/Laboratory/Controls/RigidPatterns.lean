import QG.Scalar.Laboratory.Controls.ScreenPatterns
import QG.Scalar.Laboratory.Dials.ClockOverlap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Compact test profiles with six independent infinitesimal rigid readings. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Lab QG.Geometry

private def coordinatePower (p : Space3) (i : Axis) (n : ℕ) (c : ℝ) : Function3 :=
  fun x => c * (x i - p i)^n

private theorem proj_axis (i a : Axis) : EuclideanSpace.proj i (axis a) = kr a i := by
  simp [axis, EuclideanSpace.single, PiLp.single_apply, kr, eq_comm]

private theorem testD_coordinatePower {p : Space3} {i : Axis} {n : ℕ} {c : ℝ} {f : Test}
    (h : (f : Function3) =ᶠ[𝓝 p] coordinatePower p i (n + 1) c) (a : Axis) :
    (testD a f : Function3) =ᶠ[𝓝 p] coordinatePower p i n (c * (n + 1) * kr a i) := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  have hd := (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).sub_const (p i)).pow (n + 1)
  have he := (hd.const_mul c).fderiv
  change fderiv ℝ f x (axis a) = _
  rw [hx, show fderiv ℝ (coordinatePower p i (n + 1) c) x = _ from he]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, proj_axis, coordinatePower,
    show EuclideanSpace.proj i x = x i from rfl]
  ring

private theorem testLap_coordinatePower {p : Space3} {i : Axis} {n : ℕ} {c : ℝ} {f : Test}
    (h : (f : Function3) =ᶠ[𝓝 p] coordinatePower p i (n + 2) c) :
    (testLap f : Function3) =ᶠ[𝓝 p] coordinatePower p i n (c * (n + 2) * (n + 1)) := by
  have hg (a : Axis) := testD_coordinatePower (testD_coordinatePower
    (n := n + 1) h a) a
  filter_upwards [eventually_all.mpr hg] with x hx
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, hx]
  have he (a : Axis) :
      coordinatePower p i n (c * (↑(n + 1) + 1) * kr a i * (n + 1) * kr a i) x =
        kr a i * coordinatePower p i n (c * (n + 2) * (n + 1)) x := by
    simp only [kr, coordinatePower, Nat.cast_add, Nat.cast_one]
    split_ifs <;> ring
  simp_rw [he, kr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def coordinatePlane (i a b : Axis) : ℝ := kr a b - kr a i * kr b i

private theorem transverseTest_coordinatePower {p : Space3} {i : Axis} {n : ℕ} {c : ℝ}
    {f : Test} (h : (f : Function3) =ᶠ[𝓝 p] coordinatePower p i (n + 2) c) (a b : Axis) :
    (transverseTest a b f : Function3) =ᶠ[𝓝 p]
      coordinatePower p i n (c * (n + 2) * (n + 1) * coordinatePlane i a b) := by
  have hD := testD_coordinatePower (testD_coordinatePower (n := n + 1) h b) a
  filter_upwards [testLap_coordinatePower h, hD] with x hx hd
  change kr a b * testLap f x - testD a (testD b f) x = _
  rw [hx, hd]
  simp only [coordinatePower, coordinatePlane, Nat.cast_add, Nat.cast_one]
  ring

private def readingStencil (j : Axis) (f : Test) : TT :=
  screenTensor (Matrix.single j j 1) f

private theorem readingStencil_eq (j : Axis) (f : Test) :
    readingStencil j f = transverseBlock j j (-testLap f) := by
  simp [readingStencil, screenTensor, Matrix.single_apply, eq_comm (a := j), ite_and, ite_smul]

private theorem readingStencil_germ {p : Space3} {i : Axis} {f : Test}
    (h : (f : Function3) =ᶠ[𝓝 p] coordinatePower p i 7 1) (j a b : Axis) :
    ((readingStencil j f).val a b : Function3) =ᶠ[𝓝 p]
      coordinatePower p i 1 (-2520 * (2 * coordinatePlane i a j * coordinatePlane i b j -
        coordinatePlane i a b * coordinatePlane i j j)) := by
  have h0 : (-(testLap f) : Test) =ᶠ[𝓝 p] coordinatePower p i 5 (-42) := by
    filter_upwards [testLap_coordinatePower (n := 5) h] with x hx
    change -testLap f x = _
    rw [hx]
    norm_num [coordinatePower]
  have h1 := transverseTest_coordinatePower (transverseTest_coordinatePower (n := 3) h0 b j) a j
  have h2 := transverseTest_coordinatePower (transverseTest_coordinatePower (n := 3) h0 j j) a b
  rw [readingStencil_eq, transverseBlock_apply]
  filter_upwards [h1, h2] with x hx hy
  change (2 : ℝ)⁻¹ * (transverseTest a j (transverseTest b j (-testLap f)) x +
    transverseTest a j (transverseTest b j (-testLap f)) x -
    transverseTest a b (transverseTest j j (-testLap f)) x) = _
  rw [hx, hy]
  norm_num [coordinatePower]
  ring

private def compactCoordinatePower (p : Space3) (i : Axis) (r : ℝ) (hr : 0 < r) : Test := by
  let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  exact (β.hasCompactSupport.mul_right (f' := coordinatePower p i 7 1)).toSchwartzMap
    (β.contDiff.mul (by unfold coordinatePower; fun_prop))

private theorem compactCoordinatePower_germ (p : Space3) (i : Axis) {r : ℝ} (hr : 0 < r) :
    (compactCoordinatePower p i r hr : Function3) =ᶠ[𝓝 p] coordinatePower p i 7 1 := by
  let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have h : β =ᶠ[𝓝 p] (fun _ => 1) :=
    β.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self β.rIn_pos)
  filter_upwards [h] with x hx
  change β x * coordinatePower p i 7 1 x = _
  rw [hx, one_mul]

private theorem compactCoordinatePower_tsupport (p : Space3) (i : Axis) {r : ℝ} (hr : 0 < r) :
    tsupport (compactCoordinatePower p i r hr : Function3) ⊆ Metric.ball p r := by
  let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  change tsupport ((β : Function3) * coordinatePower p i 7 1) ⊆ _
  exact tsupport_mul_subset_left.trans
    (β.tsupport_eq ▸ Metric.closedBall_subset_ball (show r / 2 < r by linarith))


private def readingCoordinate (a : Rigid) : Axis :=
  ⟨a.val % 3, by omega⟩

private def readingEntry (a : Rigid) : Axis :=
  ⟨(a.val + 1) % 3, by omega⟩

private theorem readingEntry_ne (a : Rigid) : readingEntry a ≠ readingCoordinate a := by
  intro h
  have he := congrArg Fin.val h
  dsimp [readingEntry, readingCoordinate] at he
  omega


private def fiducialDiagonal : Axis → ℝ := ![1, 2, 3]

/-- One symmetric screen with unequal diagonal entries on every coordinate plane. -/
def fiducialScreen : Mat3 := Matrix.diagonal fiducialDiagonal

theorem fiducialScreen_symm : fiducialScreen.IsSymm := Matrix.diagonal_transpose _

private theorem fiducialScreen_sum (f : Test) :
    screenTensor fiducialScreen f = ∑ k, fiducialDiagonal k • readingStencil k f := by
  simp only [screenTensor, fiducialScreen, Matrix.diagonal_apply, readingStencil_eq,
    ite_smul, zero_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private def screenCoefficient (d k i j : Axis) : ℝ :=
  -2520 * (2 * coordinatePlane d i k * coordinatePlane d j k -
    coordinatePlane d i j * coordinatePlane d k k)

private def seedScale (a : Rigid) : ℝ := if readingCoordinate a = 1 then 1/2 else -1

private def fixedCoefficient (a : Rigid) (i j : Axis) : ℝ :=
  seedScale a * ∑ k, fiducialDiagonal k * screenCoefficient (readingCoordinate a) k i j

private theorem fixedCoefficient_sample (a : Rigid) :
    fixedCoefficient a (readingEntry a) (readingEntry a) = -2520 := by
  fin_cases a <;> norm_num [fixedCoefficient, seedScale, fiducialDiagonal, screenCoefficient,
    readingCoordinate, readingEntry, coordinatePlane, kr, Fin.sum_univ_succ]

private theorem fixedStencil_germ {a : Rigid} {p : Space3} {f : Test}
    (h : (f : Function3) =ᶠ[𝓝 p] coordinatePower p (readingCoordinate a) 7 1) (i j : Axis) :
    (((seedScale a • screenTensor fiducialScreen f).val i j : Test) : Function3) =ᶠ[𝓝 p]
      coordinatePower p (readingCoordinate a) 1 (fixedCoefficient a i j) := by
  let entry : TT →ₗ[ℝ] Test :=
    (tensorEntry i j).toLinearMap.comp (LinearMap.inl ℝ TT Test)
  have hentry : (seedScale a • screenTensor fiducialScreen f).val i j =
      seedScale a • ∑ k, fiducialDiagonal k • (readingStencil k f).val i j := by
    change entry (seedScale a • screenTensor fiducialScreen f) =
      seedScale a • ∑ k, fiducialDiagonal k • entry (readingStencil k f)
    rw [fiducialScreen_sum]
    simp only [map_sum, map_smul]
  have hG (k : Axis) : ((readingStencil k f).val i j : Function3) =ᶠ[𝓝 p]
      coordinatePower p (readingCoordinate a) 1 (screenCoefficient (readingCoordinate a) k i j) :=
    readingStencil_germ h k i j
  filter_upwards [eventually_all.mpr hG] with x hx
  simp only [hentry, smul_apply, sum_apply, smul_eq_mul, hx, coordinatePower, fixedCoefficient]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  rw [mul_assoc]

private def screenOperator (C : Mat3) : Test →ₗ[ℝ] TT where
  toFun := screenTensor C
  map_add' f g := by
    have h (a b : Axis) :
        transverseBlock a b (-testLap (f + g)) =
          transverseBlock a b (-testLap f) + transverseBlock a b (-testLap g) := by
      apply Subtype.ext
      funext i j
      simp only [transverseBlock_apply, transverseTest, map_add, map_sub, map_smul, neg_add,
        Submodule.coe_add, Pi.add_apply, smul_add, smul_sub]
      abel
    simp only [screenTensor, h, smul_add, Finset.sum_add_distrib]
  map_smul' t f := by
    have h (a b : Axis) :
        transverseBlock a b (-testLap (t • f)) = t • transverseBlock a b (-testLap f) := by
      apply Subtype.ext
      funext i j
      simp only [transverseBlock_apply, transverseTest, map_smul, ← smul_neg, map_sub,
        Submodule.coe_smul, Pi.smul_apply, smul_sub, smul_add, smul_smul]
      module
    simp only [screenTensor, h, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact smul_comm _ _ _

private def readingCenter : Rigid → Space3 :=
  ![(1/8 : ℝ) • axis 0, (1/8 : ℝ) • axis 1, (1/8 : ℝ) • axis 2,
    (1/4 : ℝ) • axis 1, (1/4 : ℝ) • axis 2, (1/4 : ℝ) • axis 0]

private theorem readingCenter_injective : Function.Injective readingCenter := by
  intro a b h
  have he := congrArg (fun x : Space3 => x 0 + 3 * x 1 + 9 * x 2) h
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | norm_num [readingCenter, axis, EuclideanSpace.single, PiLp.single_apply] at he

private theorem readingCenter_mem (a : Rigid) : readingCenter a ∈ Metric.ball 0 (1/3) := by
  have h (i : Axis) : ‖axis i‖ = 1 := by simp [axis, EuclideanSpace.single, PiLp.norm_single]
  fin_cases a <;> norm_num [Metric.mem_ball, dist_zero_right, readingCenter, norm_smul, h]

private def rigidCoordinateAt (a : Rigid) (p : Space3) (l : Axis) : ℝ :=
  (if a.val < 3 then axis (readingCoordinate a)
    else (WithLp.toLp 2
      ((if a.val < 3 then (0 : Mat3) else crossOp (axis (readingCoordinate a))).mulVec
        ((p : Axis → ℝ) - (0 : Space3).ofLp)) : Space3)) l

private theorem rigidCoordinates_injective {t : Rigid → ℝ}
    (h : ∀ b, ∑ a, t a * rigidCoordinateAt a (readingCenter b) (readingCoordinate b) = 0) :
    ∀ a, t a = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [rigidCoordinateAt, readingCenter, readingCoordinate, axis, EuclideanSpace.single,
    PiLp.single_apply, Pi.single_apply, Fin.succ, crossOp, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  intro a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2
  · change t 3 = 0
    linarith
  · change t 4 = 0
    linarith
  · change t 5 = 0
    linarith

private structure FiducialLayout where
  center : Rigid → Space3
  distinct : Function.Injective center
  ballCenter : Space3
  radius : ℝ
  inside : ∀ a, center a ∈ Metric.ball ballCenter radius
  independent : ∀ {t : Rigid → ℝ},
    (∀ b, ∑ a, t a * rigidCoordinateAt a (center b) (readingCoordinate b) = 0) →
    ∀ a, t a = 0

private def centralLayout : FiducialLayout :=
  ⟨readingCenter, readingCenter_injective, 0, 1 / 3, readingCenter_mem, rigidCoordinates_injective⟩

private def secondCenter : Space3 := (-3/8 : ℝ) • axis 0

private def secondReadingCenter (a : Rigid) : Space3 := secondCenter + (1/100 : ℝ) • readingCenter a

private theorem secondReadingCenter_injective : Function.Injective secondReadingCenter := by
  intro a b h
  apply readingCenter_injective
  exact (smul_right_injective Space3 (show (1/100 : ℝ) ≠ 0 by norm_num))
    (add_left_cancel h)

private theorem secondReadingCenter_mem (a : Rigid) :
    secondReadingCenter a ∈ Metric.ball secondCenter (1 / 250) := by
  have hm := Metric.mem_ball.mp (readingCenter_mem a)
  rw [dist_zero_right] at hm
  rw [Metric.mem_ball, dist_eq_norm, secondReadingCenter, add_comm secondCenter,
    add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/100)]
  linarith

private theorem secondRigidCoordinates_injective {t : Rigid → ℝ}
    (h : ∀ b, ∑ a, t a * rigidCoordinateAt a (secondReadingCenter b) (readingCoordinate b) = 0) :
    ∀ a, t a = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [rigidCoordinateAt, secondReadingCenter, secondCenter, readingCenter, readingCoordinate,
    PiLp.add_apply, PiLp.smul_apply, axis, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply,
    Fin.succ, crossOp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  intro a
  fin_cases a
  · exact h0
  · change t 1 = 0
    linarith only [h0, h1, h3]
  · change t 2 = 0
    linarith only [h2, h5]
  · change t 3 = 0
    linarith only [h1, h4]
  · change t 4 = 0
    linarith only [h2, h5]
  · change t 5 = 0
    linarith only [h0, h3]

private def secondLayout : FiducialLayout :=
  ⟨secondReadingCenter, secondReadingCenter_injective, secondCenter, 1 / 250,
    secondReadingCenter_mem, secondRigidCoordinates_injective⟩

private def thirdCenter : Space3 := (3/8 : ℝ) • axis 1

private def thirdReadingCenter (a : Rigid) : Space3 := thirdCenter + (1/100 : ℝ) • readingCenter a

private theorem thirdReadingCenter_injective : Function.Injective thirdReadingCenter := by
  intro a b h
  apply readingCenter_injective
  exact (smul_right_injective Space3 (show (1/100 : ℝ) ≠ 0 by norm_num))
    (add_left_cancel h)

private theorem thirdReadingCenter_mem (a : Rigid) :
    thirdReadingCenter a ∈ Metric.ball thirdCenter (1 / 250) := by
  have hm := Metric.mem_ball.mp (readingCenter_mem a)
  rw [dist_zero_right] at hm
  rw [Metric.mem_ball, dist_eq_norm, thirdReadingCenter, add_comm thirdCenter,
    add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/100)]
  linarith

private theorem thirdRigidCoordinates_injective {t : Rigid → ℝ}
    (h : ∀ b, ∑ a, t a * rigidCoordinateAt a (thirdReadingCenter b) (readingCoordinate b) = 0) :
    ∀ a, t a = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [rigidCoordinateAt, thirdReadingCenter, thirdCenter, readingCenter, readingCoordinate,
    PiLp.add_apply, PiLp.smul_apply, axis, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply,
    Fin.succ, crossOp, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  intro a
  fin_cases a
  · change t 0 = 0
    linarith only [h0, h3]
  · exact h1
  · change t 2 = 0
    linarith only [h1, h2, h4]
  · change t 3 = 0
    linarith only [h1, h4]
  · change t 4 = 0
    linarith only [h2, h5]
  · change t 5 = 0
    linarith only [h0, h3]

private def thirdLayout : FiducialLayout :=
  ⟨thirdReadingCenter, thirdReadingCenter_injective, thirdCenter, 1 / 250,
    thirdReadingCenter_mem, thirdRigidCoordinates_injective⟩

private theorem exists_readingRadius (D : FiducialLayout) (a : Rigid) :
    ∃ r > 0, Metric.ball (D.center a) r ⊆ Metric.ball D.ballCenter D.radius ∧
      ∀ b ≠ a, D.center b ∉ Metric.ball (D.center a) r := by
  let excluded : Set Space3 := D.center '' {b | b ≠ a}
  have hClosed : IsClosed excluded := ((Set.toFinite {b : Rigid | b ≠ a}).image _).isClosed
  have hIn : D.center a ∈ Metric.ball D.ballCenter D.radius \ excluded := by
    refine ⟨D.inside a, ?_⟩
    rintro ⟨b, hb, he⟩
    exact hb (D.distinct he)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.sdiff hClosed) _ hIn
  refine ⟨r, hr, fun x hx => (hsub hx).1, ?_⟩
  intro b hb hBall
  exact (hsub hBall).2 ⟨b, hb, rfl⟩


private def readingRadius (D : FiducialLayout) (a : Rigid) : ℝ := (exists_readingRadius D a).choose

private theorem readingRadius_spec (D : FiducialLayout) (a : Rigid) :
    0 < readingRadius D a ∧ Metric.ball (D.center a) (readingRadius D a) ⊆
      Metric.ball D.ballCenter D.radius ∧
      ∀ b ≠ a, D.center b ∉ Metric.ball (D.center a) (readingRadius D a) :=
  (exists_readingRadius D a).choose_spec

private def readingSeed (D : FiducialLayout) (a : Rigid) : Test :=
  compactCoordinatePower (D.center a) (readingCoordinate a) (readingRadius D a)
    (readingRadius_spec D a).1

private def readingTensor (D : FiducialLayout) (a : Rigid) : TT :=
  seedScale a • screenTensor fiducialScreen (readingSeed D a)

private theorem readingTensor_tsupport (D : FiducialLayout) (a : Rigid) (i j : Axis) :
    tsupport ((readingTensor D a).val i j : Function3) ⊆
      Metric.ball (D.center a) (readingRadius D a) :=
  (tsupport_smul_subset_right (fun _ => seedScale a) _).trans
    ((screenTensor_tsupport _ _ _ _).trans (compactCoordinatePower_tsupport _ _ _))

private def rawFiducial (D : FiducialLayout) : TT := ∑ a, readingTensor D a

private theorem rawFiducial_apply (D : FiducialLayout) (i j : Axis) :
    (rawFiducial D).val i j = ∑ a, (readingTensor D a).val i j := by
  let entry : TT →ₗ[ℝ] Test :=
    (tensorEntry i j).toLinearMap.comp (LinearMap.inl ℝ TT Test)
  change entry (∑ a, readingTensor D a) = _
  rw [map_sum]
  rfl

private theorem rawFiducial_germ (D : FiducialLayout) (a : Rigid) (i j : Axis) :
    ((rawFiducial D).val i j : Function3) =ᶠ[𝓝 (D.center a)]
      ((readingTensor D a).val i j : Function3) := by
  have he (b : Rigid) : ∀ᶠ x in 𝓝 (D.center a),
      b ≠ a → (readingTensor D b).val i j x = 0 := by
    by_cases h : b = a
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hn : D.center a ∉ tsupport ((readingTensor D b).val i j : Function3) :=
        fun hx => (readingRadius_spec D b).2.2 a (Ne.symm h) (readingTensor_tsupport D b i j hx)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with x hx _
      exact image_eq_zero_of_notMem_tsupport hx
  filter_upwards [eventually_all.mpr he] with x hx
  rw [rawFiducial_apply, sum_apply]
  exact Finset.sum_eq_single a (fun b _ hb => hx b hb) (by simp)

private theorem rawFiducial_tsupport (D : FiducialLayout) (i j : Axis) :
    tsupport ((rawFiducial D).val i j : Function3) ⊆ Metric.closedBall D.ballCenter D.radius := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hx'
  apply hx
  rw [rawFiducial_apply, sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply image_eq_zero_of_notMem_tsupport
  intro h
  exact hx' (Metric.ball_subset_closedBall ((readingRadius_spec D a).2.1
    (readingTensor_tsupport D a i j h)))

private theorem rawFiducial_coordinatePower (D : FiducialLayout) (a : Rigid) (i j : Axis) :
    ((rawFiducial D).val i j : Function3) =ᶠ[𝓝 (D.center a)]
      coordinatePower (D.center a) (readingCoordinate a) 1 (fixedCoefficient a i j) :=
  (rawFiducial_germ D a i j).trans
    (fixedStencil_germ (compactCoordinatePower_germ _ _ _) i j)

private theorem rawFiducial_value (D : FiducialLayout) (b : Rigid) (i j : Axis) :
    (rawFiducial D).val i j (D.center b) = 0 := by
  rw [(rawFiducial_coordinatePower D b i j).eq_of_nhds]
  simp [coordinatePower]

private theorem rawFiducial_partial (D : FiducialLayout) (b : Rigid) (l : Axis) :
    partialD ((rawFiducial D).val (readingEntry b) (readingEntry b)) l (D.center b) =
      -2520 * kr l (readingCoordinate b) := by
  have hg := rawFiducial_coordinatePower D b (readingEntry b) (readingEntry b)
  rw [fixedCoefficient_sample] at hg
  have hd := (testD_coordinatePower (n := 0) hg l).eq_of_nhds
  simpa [testD_apply, coordinatePower] using hd

private theorem rawFiducial_rigidRate (D : FiducialLayout) (a b : Rigid) :
    rigidRate 0 1 (rawFiducial D) a (readingEntry b) (readingEntry b) (D.center b) =
      2520 * rigidCoordinateAt a (D.center b) (readingCoordinate b) := by
  have hM : (Matrix.of fun i j => (rawFiducial D).val i j (D.center b)) = (0 : Mat3) := by
    ext i j
    exact rawFiducial_value D b i j
  simp only [rigidRate, hM, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply,
    zero_add, zero_sub, one_smul, rawFiducial_partial]
  change -(∑ l, rigidCoordinateAt a (D.center b) l * (-2520 * kr l (readingCoordinate b))) = _
  simp [kr, mul_ite]
  ring

private theorem rawFiducial_independent (D : FiducialLayout) :
    LinearIndependent ℝ (fun a => rigidRate 0 1 (rawFiducial D) a) := by
  rw [Fintype.linearIndependent_iff]
  intro t ht
  apply D.independent
  intro b
  have h := congrArg (fun F : Axis → Axis → Function3 =>
    F (readingEntry b) (readingEntry b) (D.center b)) ht
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    rawFiducial_rigidRate D] at h
  have ht' (a : Rigid) :
      t a * (2520 * rigidCoordinateAt a (D.center b) (readingCoordinate b)) =
        2520 * (t a * rigidCoordinateAt a (D.center b) (readingCoordinate b)) := by ring
  simp_rw [ht', ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)


private theorem rawFiducial_ne_zero (D : FiducialLayout) : rawFiducial D ≠ 0 := by
  intro h
  have he := rawFiducial_partial D 0 (readingCoordinate 0)
  rw [h] at he
  norm_num [partialD, kr] at he

private def pureTensor (q : TT) : Slice := (q, 0)

private def fiducialNorm (D : FiducialLayout) : ℝ := Real.sqrt (flat (pureTensor (rawFiducial D)) (pureTensor (rawFiducial D)))

private theorem fiducialNorm_pos (D : FiducialLayout) : 0 < fiducialNorm D :=
  Real.sqrt_pos_of_pos (QG.Approximation.flat_pos _ (fun h =>
    rawFiducial_ne_zero D (congrArg Prod.fst h)))

/-- The unit fiducial formed from six separated compact tensor stencils. -/
private def normalizedFiducial (D : FiducialLayout) : TT := (fiducialNorm D)⁻¹ • rawFiducial D

private theorem normalizedFiducial_unit (D : FiducialLayout) : flat (normalizedFiducial D, 0) (normalizedFiducial D, 0) = 1 := by
  have hflat : flat (pureTensor (rawFiducial D)) (pureTensor (rawFiducial D)) = (fiducialNorm D) ^ 2 :=
    (Real.sq_sqrt (QG.Approximation.flat_pos _ (fun h =>
      rawFiducial_ne_zero D (congrArg Prod.fst h))).le).symm
  have he : ((normalizedFiducial D, 0) : Slice) = (fiducialNorm D)⁻¹ • pureTensor (rawFiducial D) := by
    exact Prod.ext rfl (by simp [pureTensor])
  rw [he]
  have hscale : flat ((fiducialNorm D)⁻¹ • pureTensor (rawFiducial D))
      ((fiducialNorm D)⁻¹ • pureTensor (rawFiducial D)) =
        (fiducialNorm D)⁻¹ ^ 2 * flat (pureTensor (rawFiducial D)) (pureTensor (rawFiducial D)) := by
    simp only [QG.Approximation.flat_eq_inner, map_smul, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hscale, hflat, ← mul_pow, inv_mul_cancel₀ (fiducialNorm_pos D).ne', one_pow]

private theorem normalizedFiducial_closedSupport (D : FiducialLayout) :
    SliceSupport (normalizedFiducial D, 0) (Metric.closedBall D.ballCenter D.radius) := by
  refine ⟨by simp, fun i j => ?_⟩
  change tsupport ((fiducialNorm D)⁻¹ • ((rawFiducial D).val i j : Function3)) ⊆ _
  exact (tsupport_smul_subset_right (fun _ => (fiducialNorm D)⁻¹) _).trans (rawFiducial_tsupport D i j)

/-- The unit fiducial formed from six separated compact tensor stencils. -/
def rigidFiducial : TT := normalizedFiducial centralLayout

private def fiducialSeed (D : FiducialLayout) : Test :=
  (fiducialNorm D)⁻¹ • ∑ a, seedScale a • readingSeed D a

private theorem fiducialSeed_compact (D : FiducialLayout) :
    HasCompactSupport (fiducialSeed D : Function3) := by
  refine (isCompact_closedBall D.ballCenter D.radius).of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hout
  apply hx
  simp only [fiducialSeed, smul_apply, sum_apply]
  have hz (a : Rigid) : readingSeed D a x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hs => hout (Metric.ball_subset_closedBall
      ((readingRadius_spec D a).2.1 (compactCoordinatePower_tsupport _ _ _ hs))))
  simp [hz]

private theorem normalizedFiducial_screen (D : FiducialLayout) :
    QG.Canonical.CellPatterns.Screen fiducialScreen (normalizedFiducial D) := by
  have he : normalizedFiducial D = screenOperator fiducialScreen (fiducialSeed D) := by
    simp only [normalizedFiducial, fiducialSeed, map_smul, map_sum, rawFiducial, readingTensor]
    rfl
  rw [he]
  exact screenTensor_screen _ fiducialScreen_symm (fiducialSeed_compact D)

theorem rigidFiducial_screen : QG.Canonical.CellPatterns.Screen fiducialScreen rigidFiducial :=
  normalizedFiducial_screen centralLayout

theorem rigidFiducial_unit : flat (rigidFiducial, 0) (rigidFiducial, 0) = 1 :=
  normalizedFiducial_unit centralLayout

theorem rigidFiducial_closedSupport :
    SliceSupport (rigidFiducial, 0) (Metric.closedBall 0 (1/3)) :=
  normalizedFiducial_closedSupport centralLayout

theorem rigidFiducial_support : SliceSupport (rigidFiducial, 0) (Metric.ball 0 0.4) := by
  have h := Metric.closedBall_subset_ball (x := (0 : Space3)) (show (1/3 : ℝ) < 0.4 by norm_num)
  exact ⟨rigidFiducial_closedSupport.1.trans h, fun i j => (rigidFiducial_closedSupport.2 i j).trans h⟩

/-- A second compact unit fiducial whose readings fit in a disjoint subcell. -/
def secondRigidFiducial : TT := normalizedFiducial secondLayout

theorem secondRigidFiducial_screen :
    QG.Canonical.CellPatterns.Screen fiducialScreen secondRigidFiducial :=
  normalizedFiducial_screen secondLayout

theorem secondRigidFiducial_unit : flat (secondRigidFiducial, 0) (secondRigidFiducial, 0) = 1 :=
  normalizedFiducial_unit secondLayout

theorem secondRigidFiducial_closedSupport :
    SliceSupport (secondRigidFiducial, 0) (Metric.closedBall ((-3/8 : ℝ) • axis 0) (1/250)) :=
  normalizedFiducial_closedSupport secondLayout

/-- A third compact unit fiducial whose readings fit in a disjoint subcell. -/
def thirdRigidFiducial : TT := normalizedFiducial thirdLayout

theorem thirdRigidFiducial_screen :
    QG.Canonical.CellPatterns.Screen fiducialScreen thirdRigidFiducial :=
  normalizedFiducial_screen thirdLayout

theorem thirdRigidFiducial_unit : flat (thirdRigidFiducial, 0) (thirdRigidFiducial, 0) = 1 :=
  normalizedFiducial_unit thirdLayout

theorem thirdRigidFiducial_closedSupport :
    SliceSupport (thirdRigidFiducial, 0) (Metric.closedBall ((3/8 : ℝ) • axis 1) (1/250)) :=
  normalizedFiducial_closedSupport thirdLayout

private theorem rigidRate_smul (t : ℝ) (q : TT) (a : Rigid) :
    rigidRate 0 1 (t • q) a = t • rigidRate 0 1 q a := by
  funext i j x
  have hM : Matrix.of (fun i j => (t • q).val i j x) = t • Matrix.of (fun i j => q.val i j x) := rfl
  have hD (l : Axis) :
      partialD ((t • q).val i j) l x = t * partialD (q.val i j) l x :=
    congrFun (partialD_scale t (q.val i j) l) x
  simp only [rigidRate, hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply,
    hD, smul_eq_mul]
  simp_rw [mul_left_comm _ t, ← Finset.mul_sum]
  ring

private theorem normalizedFiducial_independent (D : FiducialLayout) :
    LinearIndependent ℝ (fun a => rigidRate 0 1 (normalizedFiducial D) a) := by
  let n := Units.mk0 (fiducialNorm D)⁻¹ (inv_ne_zero (fiducialNorm_pos D).ne')
  have h := (rawFiducial_independent D).units_smul (fun _ => n)
  change LinearIndependent ℝ (fun a => (fiducialNorm D)⁻¹ • rigidRate 0 1 (rawFiducial D) a) at h
  simpa only [normalizedFiducial, rigidRate_smul] using h

theorem rigidFiducial_independent :
    LinearIndependent ℝ (fun a => rigidRate 0 1 rigidFiducial a) :=
  normalizedFiducial_independent centralLayout

theorem secondRigidFiducial_independent :
    LinearIndependent ℝ (fun a => rigidRate 0 1 secondRigidFiducial a) :=
  normalizedFiducial_independent secondLayout

theorem thirdRigidFiducial_independent :
    LinearIndependent ℝ (fun a => rigidRate 0 1 thirdRigidFiducial a) :=
  normalizedFiducial_independent thirdLayout

private def rigidMatrix (a : Rigid) : Mat3 :=
  if a.val < 3 then 0 else crossOp (axis (readingCoordinate a))

private theorem rigidMatrix_skew (a : Rigid) (i j : Axis) :
    rigidMatrix a i j = -rigidMatrix a j i := by
  by_cases h : a.val < 3
  · simp [rigidMatrix, h]
  · fin_cases i <;> fin_cases j <;> simp [rigidMatrix, h, crossOp]

private def velocityLinear (a : Rigid) (l : Axis) : Space3 →L[ℝ] ℝ :=
  ∑ m, rigidMatrix a l m • EuclideanSpace.proj m

private def velocity (a : Rigid) (l : Axis) (x : Space3) : ℝ :=
  velocityLinear a l x + if a.val < 3 then axis (readingCoordinate a) l else 0

private theorem velocity_partial (a : Rigid) (l i : Axis) (x : Space3) :
    partialD (velocity a l) i x = rigidMatrix a l i := by
  have hF : HasFDerivAt (velocity a l) (velocityLinear a l) x :=
    (velocityLinear a l).hasFDerivAt.add_const _
  rw [partialD, hF.fderiv]
  simp [velocityLinear, axis, EuclideanSpace.single, PiLp.single_apply, mul_ite]

private theorem velocity_eq (a : Rigid) (x : Space3) (l : Axis) :
    velocity a l x = rigidCoordinateAt a x l := by
  unfold velocity velocityLinear rigidCoordinateAt
  have hproj (m : Axis) : EuclideanSpace.proj m x = x m := rfl
  by_cases h : a.val < 3
  · simp [rigidMatrix, h]
  · simp [rigidMatrix, h, Matrix.mulVec, dotProduct, hproj]

private def velocityMultiply (a : Rigid) (l : Axis) : Test →L[ℝ] Test :=
  SchwartzMap.smulLeftCLM ℝ (velocity a l)

private theorem velocityMultiply_apply (a : Rigid) (l : Axis) (f : Test) (x : Space3) :
    velocityMultiply a l f x = velocity a l x * f x := by
  have ht : (velocity a l).HasTemperateGrowth :=
    (velocityLinear a l).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)
  rw [velocityMultiply, SchwartzMap.smulLeftCLM_apply_apply ht, smul_eq_mul]

private theorem testD_velocityMultiply (a : Rigid) (l i : Axis) (f : Test) :
    testD i (velocityMultiply a l f) =
      rigidMatrix a l i • f + velocityMultiply a l (testD i f) := by
  have he : (velocityMultiply a l f : Function3) = fun x => velocity a l x * f x :=
    funext (velocityMultiply_apply a l f)
  ext x
  have hF : DifferentiableAt ℝ (velocity a l) x :=
    (velocityLinear a l).differentiableAt.add_const _
  rw [testD_apply, he, partialD_mul hF (f.differentiable x), velocity_partial,
    add_apply, smul_apply, velocityMultiply_apply,
    testD_apply, smul_eq_mul, mul_comm (f x), add_comm]

private def rotationTest (q : TT) (a : Rigid) (i j : Axis) : Test :=
  ∑ l, rigidMatrix a i l • q.val l j

private def transportTest (q : TT) (a : Rigid) (i j : Axis) : Test :=
  ∑ l, velocityMultiply a l (testD l (q.val i j))

private def rateTest (q : TT) (a : Rigid) (i j : Axis) : Test :=
  rotationTest q a i j + rotationTest q a j i - transportTest q a i j

private theorem rateTest_apply (q : TT) (a : Rigid) (i j : Axis) (x : Space3) :
    rateTest q a i j x = rigidRate 0 1 q a i j x := by
  have he (l : Axis) : q.val l i = q.val i l := (tt_spec q).1 l i
  simp only [rateTest, rotationTest, transportTest, sub_apply, add_apply, sum_apply, smul_apply,
    smul_eq_mul, velocityMultiply_apply, velocity_eq, testD_apply, rigidRate, Matrix.add_apply,
    Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, one_smul, rigidMatrix,
    readingCoordinate, rigidCoordinateAt]
  rw [show (∑ l, (if a.val < 3 then 0 else crossOp (axis ⟨a.val % 3, by omega⟩)) j l * q.val l i x) =
    ∑ l, q.val i l x * (if a.val < 3 then 0 else crossOp (axis ⟨a.val % 3, by omega⟩)) j l by
      exact Finset.sum_congr rfl (fun l _ => by rw [he l, mul_comm])]

private theorem rotationTest_trace (q : TT) (a : Rigid) : ∑ i, rotationTest q a i i = 0 := by
  ext x
  simp only [rotationTest, sum_apply, smul_apply, smul_eq_mul, FunLike.coe_zero, Pi.zero_apply]
  have he : ∑ i, ∑ l, rigidMatrix a i l * q.val l i x =
      -(∑ i, ∑ l, rigidMatrix a i l * q.val l i x) := by
    calc
      _ = ∑ i, ∑ l, rigidMatrix a l i * q.val i l x := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun l _ => by
          rw [rigidMatrix_skew a l i, (tt_spec q).1 i l, neg_mul])
  linarith

private theorem transportTest_trace (q : TT) (a : Rigid) : ∑ i, transportTest q a i i = 0 := by
  unfold transportTest
  rw [Finset.sum_comm]
  simp_rw [← map_sum, tt_trace, map_zero, Finset.sum_const_zero]

private theorem rateTest_div (q : TT) (a : Rigid) (j : Axis) :
    ∑ i, testD i (rateTest q a i j) = 0 := by
  have hRight : ∑ i, testD i (rotationTest q a j i) = 0 := by
    simp only [rotationTest, map_sum, map_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    have he : ∑ i, testD i (q.val l i) = 0 := by
      calc
        _ = ∑ i, testD i (q.val i l) := Finset.sum_congr rfl (fun i _ => by rw [(tt_spec q).1 l i])
        _ = 0 := tt_div q l
    rw [← Finset.smul_sum, he, smul_zero]
  have hLeft : ∑ i, testD i (rotationTest q a i j) =
      ∑ i, ∑ l, rigidMatrix a l i • testD l (q.val i j) := by
    simp only [rotationTest, map_sum, map_smul]
    exact Finset.sum_comm
  have hMotion : ∑ i, ∑ l, velocityMultiply a l (testD i (testD l (q.val i j))) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    calc
      _ = ∑ i, velocityMultiply a l (testD l (testD i (q.val i j))) :=
        Finset.sum_congr rfl (fun i _ => by rw [testD_comm (q.val i j) i l])
      _ = velocityMultiply a l (testD l (∑ i, testD i (q.val i j))) := by simp only [map_sum]
      _ = 0 := by rw [tt_div, map_zero, map_zero]
  have hTransport : ∑ i, testD i (transportTest q a i j) =
      ∑ i, ∑ l, rigidMatrix a l i • testD l (q.val i j) := by
    simp only [transportTest, map_sum, testD_velocityMultiply, Finset.sum_add_distrib]
    rw [hMotion, add_zero]
  simp only [rateTest, map_sub, map_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hRight, add_zero, hLeft, hTransport, sub_self]

/-- The infinitesimal rigid motion of a TT test as a Schwartz TT test. -/
def rigidRateTensor (q : TT) (a : Rigid) : TT := by
  refine ⟨rateTest q a, Submodule.subset_span ⟨?_, ?_, ?_⟩⟩
  · intro i j
    have he : transportTest q a i j = transportTest q a j i := by
      unfold transportTest
      exact Finset.sum_congr rfl (fun l _ => by rw [(tt_spec q).1 i j])
    simp only [rateTest, he, add_comm]
  · intro x
    have h : ∑ i, rateTest q a i i = 0 := by
      simp only [rateTest, Finset.sum_sub_distrib, Finset.sum_add_distrib, rotationTest_trace,
        transportTest_trace, add_zero, sub_zero]
    simpa only [sum_apply, FunLike.coe_zero, Pi.zero_apply] using congrArg (fun f : Test => f x) h
  · intro j x
    simpa only [sum_apply, testD_apply, FunLike.coe_zero, Pi.zero_apply]
      using congrArg (fun f : Test => f x) (rateTest_div q a j)

theorem rigidRateTensor_apply (q : TT) (a : Rigid) (i j : Axis) (x : Space3) :
    (rigidRateTensor q a).val i j x = rigidRate 0 1 q a i j x :=
  rateTest_apply q a i j x

theorem rigidRateTensor_support {q : TT} {O : Set Space3} (h : SliceSupport (q, 0) O)
    (a : Rigid) : SliceSupport (rigidRateTensor q a, 0) O := by
  refine ⟨by simp, fun i j x hx => ?_⟩
  by_contra hout
  have hf (l m : Axis) : (q.val l m : Function3) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hs => hout (h.2 l m hs))
  have hd (l : Axis) : (testD l (q.val i j) : Function3) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun hs => hout (h.2 i j
      (SchwartzMap.tsupport_lineDerivOp_subset (axis l) (q.val i j) hs)))
  have he : ((rigidRateTensor q a).val i j : Function3) =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_all.mpr (fun l => eventually_all.mpr (hf l)),
      eventually_all.mpr hd] with y hy hdy
    simp only [rigidRateTensor, rateTest, rotationTest, transportTest, sub_apply,
      add_apply, sum_apply, smul_apply, velocityMultiply_apply, hy, hdy, Pi.zero_apply,
      smul_zero, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
  exact (notMem_tsupport_iff_eventuallyEq.mpr he) hx


open scoped InnerProductSpace
open InnerProductSpace
open QG.Canonical.CellPatterns (Pose)

private def tensorImage : TT →ₗ[ℝ] QG.Approximation.SliceL2 :=
  QG.Approximation.inL2.toLinearMap.comp (LinearMap.inl ℝ TT Test)

private theorem tensorImage_injective : Function.Injective tensorImage := by
  intro q s h
  exact congrArg Prod.fst (QG.Approximation.inL2_injective h)

private theorem tensorImage_inner (q s : TT) :
    ⟪tensorImage q, tensorImage s⟫_ℝ = flat (q, 0) (s, 0) :=
  (QG.Approximation.flat_eq_inner _ _).symm

/-- The six-rate data of a compact, independently certified fiducial. -/
structure RigidStencil where
  fiducial : TT
  independent : LinearIndependent ℝ (fun a => rigidRate 0 1 fiducial a)

def centralRigidStencil : RigidStencil := ⟨rigidFiducial, rigidFiducial_independent⟩

def secondRigidStencil : RigidStencil := ⟨secondRigidFiducial, secondRigidFiducial_independent⟩

def thirdRigidStencil : RigidStencil := ⟨thirdRigidFiducial, thirdRigidFiducial_independent⟩

namespace RigidStencil

variable (S : RigidStencil)

private def rates (a : Rigid) : TT := rigidRateTensor S.fiducial a

private theorem rates_independent : LinearIndependent ℝ S.rates := by
  let eval : TT →ₗ[ℝ] (Axis → Axis → Function3) :=
    ⟨⟨fun q i j x => q.val i j x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  apply LinearIndependent.of_comp eval
  have he : eval ∘ S.rates = fun a => rigidRate 0 1 S.fiducial a := by
    funext a i j x
    exact rigidRateTensor_apply _ _ _ _ _
  rw [he]
  exact S.independent

private def rateSpace : Submodule ℝ TT := Submodule.span ℝ (Set.range S.rates)

private def rowImage : Rigid → QG.Approximation.SliceL2 :=
  gramSchmidtNormed ℝ (tensorImage ∘ S.rates)

private theorem rowImage_orthonormal : Orthonormal ℝ S.rowImage :=
  gramSchmidtNormed_orthonormal
    (S.rates_independent.map' _ (LinearMap.ker_eq_bot.mpr tensorImage_injective))

private theorem rowImage_span :
    Submodule.span ℝ (Set.range S.rowImage) = S.rateSpace.map tensorImage := by
  rw [rowImage, span_gramSchmidtNormed_range, span_gramSchmidt, rateSpace,
    Submodule.map_span, Set.range_comp]

private theorem rowImage_lift (a : Rigid) :
    ∃ q ∈ S.rateSpace, tensorImage q = S.rowImage a := by
  apply Submodule.mem_map.mp
  rw [← S.rowImage_span]
  exact Submodule.subset_span (Set.mem_range_self a)

/-- The normalized Gram–Schmidt rows lifted to the compact TT rate span. -/
def rows (a : Rigid) : TT := (S.rowImage_lift a).choose

private theorem rows_mem (a : Rigid) : S.rows a ∈ S.rateSpace :=
  (S.rowImage_lift a).choose_spec.1

private theorem rows_image (a : Rigid) : tensorImage (S.rows a) = S.rowImage a :=
  (S.rowImage_lift a).choose_spec.2

theorem rows_orthonormal (i j : Rigid) :
    flat (S.rows i, 0) (S.rows j, 0) = if i = j then 1 else 0 := by
  rw [← tensorImage_inner, S.rows_image, S.rows_image]
  exact (orthonormal_iff_ite.mp S.rowImage_orthonormal) i j

private theorem rateSpace_support {O : Set Space3}
    (hS : SliceSupport (S.fiducial, 0) O) {q : TT} (hq : q ∈ S.rateSpace) :
    SliceSupport (q, 0) O := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨a, rfl⟩ := hq
    exact rigidRateTensor_support hS a
  | zero => exact ⟨by simp, fun i j => by simp⟩
  | add x y _ _ hx hy =>
    refine ⟨by simp, fun i j => ?_⟩
    change tsupport ((x.val i j : Function3) + (y.val i j : Function3)) ⊆ _
    exact (tsupport_add _ _).trans (union_subset (hx.2 i j) (hy.2 i j))
  | smul t q _ h =>
    refine ⟨by simp, fun i j => ?_⟩
    change tsupport (t • (q.val i j : Function3)) ⊆ _
    exact (tsupport_smul_subset_right (fun _ => t) _).trans (h.2 i j)

theorem rows_support {O : Set Space3} (hS : SliceSupport (S.fiducial, 0) O) (a : Rigid) :
    SliceSupport (S.rows a, 0) O :=
  S.rateSpace_support hS (S.rows_mem a)

/-- Coefficients of the rigid rates in their orthonormal tensor basis. -/
def rowMatrix : Matrix Rigid Rigid ℝ :=
  Matrix.of fun a j => flat (S.rows j, 0) (S.rates a, 0)

private def projectRows : QG.Approximation.SliceL2 →ₗ[ℝ] QG.Approximation.SliceL2 :=
  ∑ i, ((innerSL ℝ (S.rowImage i)).toLinearMap).smulRight (S.rowImage i)

private theorem projectRows_apply (q : QG.Approximation.SliceL2) :
    S.projectRows q = ∑ i, ⟪S.rowImage i, q⟫_ℝ • S.rowImage i := by
  simp only [projectRows, LinearMap.sum_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply]

private theorem projectRows_fix_rate (a : Rigid) :
    S.projectRows (tensorImage (S.rates a)) = tensorImage (S.rates a) := by
  have hspan : Submodule.span ℝ (Set.range S.rowImage) ≤ LinearMap.eqLocus S.projectRows LinearMap.id := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change S.projectRows (S.rowImage j) = S.rowImage j
    rw [S.projectRows_apply]
    simp only [orthonormal_iff_ite.mp S.rowImage_orthonormal, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply hspan
  rw [S.rowImage_span]
  exact Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self a))

private theorem rate_expansion (a : Rigid) :
    S.rates a = ∑ j, S.rowMatrix a j • S.rows j := by
  apply tensorImage_injective
  simp only [map_sum, map_smul, rowMatrix, Matrix.of_apply, ← tensorImage_inner,
    rows_image, ← projectRows_apply, projectRows_fix_rate]

theorem rows_expansion (a : Rigid) (i j : Axis) (x : Space3) :
    rigidRate 0 1 S.fiducial a i j x = ∑ l, S.rowMatrix a l * (S.rows l).val i j x := by
  let entry : TT →ₗ[ℝ] Test :=
    (tensorEntry i j).toLinearMap.comp (LinearMap.inl ℝ TT Test)
  have h := congrArg (fun q : TT => entry q x) (S.rate_expansion a)
  change entry (S.rates a) x = _ at h
  rw [show entry (S.rates a) x = rigidRate 0 1 S.fiducial a i j x from
    rigidRateTensor_apply _ _ _ _ _] at h
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] at h
  change rigidRate 0 1 S.fiducial a i j x =
    ∑ l, S.rowMatrix a l * (S.rows l).val i j x at h
  exact h

private def coordinates : Pose →ₗ[ℝ] Pose where
  toFun v := WithLp.toLp 2 (fun j => ∑ i, v i * S.rowMatrix i j)
  map_add' v w := by
    ext j
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' t v := by
    ext j
    simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem coordinates_ker : LinearMap.ker S.coordinates = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have he (j : Rigid) : ∑ i, v i * S.rowMatrix i j = 0 :=
    congrArg (fun x : Pose => x j) hv
  have hs : (∑ i, v i • S.rates i) = 0 := by
    calc
      _ = ∑ i, ∑ j, (v i * S.rowMatrix i j) • S.rows j := by
        simp_rw [rate_expansion, Finset.smul_sum, smul_smul]
      _ = ∑ j, (∑ i, v i * S.rowMatrix i j) • S.rows j := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      _ = 0 := by simp only [he, zero_smul, Finset.sum_const_zero]
  ext a
  exact (Fintype.linearIndependent_iff.mp S.rates_independent _ hs) a

/-- The six Euclidean rigid coordinates are controlled by the row matrix. -/
theorem rows_control : ∃ C > (0 : ℝ), ∀ t : Rigid → ℝ,
    (∑ i, t i ^ 2) ≤ C ^ 2 * ∑ j, (∑ i, t i * S.rowMatrix i j) ^ 2 := by
  obtain ⟨C, hC, h⟩ := S.coordinates.exists_antilipschitzWith S.coordinates_ker
  refine ⟨C, hC, fun t => ?_⟩
  let v : Pose := WithLp.toLp 2 t
  have hv : ‖v‖ ≤ (C : ℝ) * ‖S.coordinates v‖ := by
    simpa only [map_zero, dist_zero_right] using h.le_mul_dist v 0
  have hs := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hs
  exact hs

end RigidStencil

/-- The six printed rows of the central rigid fiducial. -/
def rigidRows : Rigid → TT := centralRigidStencil.rows

theorem rigidRows_orthonormal (i j : Rigid) :
    flat (rigidRows i, 0) (rigidRows j, 0) = if i = j then 1 else 0 :=
  centralRigidStencil.rows_orthonormal i j

theorem rigidRows_support (a : Rigid) : SliceSupport (rigidRows a, 0) (Metric.ball 0 0.4) :=
  centralRigidStencil.rows_support rigidFiducial_support a

def rigidRowMatrix : Matrix Rigid Rigid ℝ := centralRigidStencil.rowMatrix

theorem rigidRows_expansion (a : Rigid) (i j : Axis) (x : Space3) :
    rigidRate 0 1 rigidFiducial a i j x = ∑ l, rigidRowMatrix a l * (rigidRows l).val i j x :=
  centralRigidStencil.rows_expansion a i j x

theorem rigidRows_control : ∃ C > (0 : ℝ), ∀ t : Rigid → ℝ,
    (∑ i, t i ^ 2) ≤ C ^ 2 * ∑ j, (∑ i, t i * rigidRowMatrix i j) ^ 2 :=
  centralRigidStencil.rows_control

/-- Any clock, tag and enable profiles with the same cell support complete
the printed-pilot relation for this fiducial and these six rows. -/
theorem rigidRows_printed {ι : Type} (F : ι → Slice) (L : Pilot ι)
    (hinj : Function.Injective L)
    (hcompact : ∀ i, (F (L i)).2 = 0 ∧ SliceSupport (F (L i)) (Metric.ball 0 0.4))
    (hfiducial : F (L 0) = (rigidFiducial, 0))
    (hrows : ∀ j : Rigid, F (L ⟨j.val + 1, by omega⟩) = (rigidRows j, 0)) :
    ∃ C > (0 : ℝ), printed F L 0 1 C := by
  obtain ⟨C, hC, hbound⟩ := rigidRows_control
  refine ⟨C, hC, hinj, ?_, rigidRowMatrix, hbound, ?_⟩
  · simpa only [mul_one] using hcompact
  · intro a i k r
    simp only [hfiducial, hrows]
    exact rigidRows_expansion a i k r


open MeasureTheory
open ClockOverlap QG.Canonical.CellPatterns

private theorem contDiff_matrix_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X → Mat3} (hA : ∀ i j, ContDiff ℝ 1 (fun x => A x i j))
    (hB : ∀ i j, ContDiff ℝ 1 (fun x => B x i j)) (i j : Axis) :
    ContDiff ℝ 1 (fun x => (A x * B x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun k _ => (hA i k).mul (hB k j))

private theorem poseMatrix_contDiff (i j : Axis) :
    ContDiff ℝ 1 (fun p : Pose => poseMatrix p i j) := by
  apply contDiff_matrix_mul (contDiff_matrix_mul _ _) _
  all_goals
    intro i' j'
    fin_cases i' <;> fin_cases j' <;> simp [turnX, turnY, turnZ] <;> fun_prop

private theorem poseShift_contDiff (i : Axis) :
    ContDiff ℝ 1 (fun p : Pose => poseShift p i) := by
  fin_cases i <;> simp [poseShift] <;> fun_prop

private theorem movedPoint_contDiff :
    ContDiff ℝ 1 (fun z : Pose × Space3 => movedPoint z.1 z.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ 1 (fun z : Pose × Space3 =>
    ∑ j, poseMatrix z.1 j i * (z.2 j - poseShift z.1 j))
  apply ContDiff.sum
  intro j _
  have h : ContDiff ℝ 1 (fun z : Pose × Space3 => z.2 j) :=
    ((EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff (n := 1)).comp
      (contDiff_snd : ContDiff ℝ 1 (Prod.snd : Pose × Space3 → Space3))
  exact ((poseMatrix_contDiff j i).comp contDiff_fst).mul
    (h.sub ((poseShift_contDiff j).comp contDiff_fst))

private theorem overlapDensity_contDiff (f g : Slice) :
    ContDiff ℝ 1 (fun z : Pose × Space3 => overlapDensity f g z.1 z.2) := by
  have hMid (i j : Axis) :
      ContDiff ℝ 1 (fun z : Pose × Space3 =>
        Matrix.of (fun k l => g.1.val k l (movedPoint z.1 z.2)) i j) :=
    ((g.1.val i j).smooth 1).comp movedPoint_contDiff
  have hA (i j : Axis) := (poseMatrix_contDiff i j).comp
    (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Pose × Space3 → Pose))
  have hT (i j : Axis) :
      ContDiff ℝ 1 (fun z : Pose × Space3 => (poseMatrix z.1).transpose i j) := hA j i
  exact ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
    (((f.1.val i j).smooth 1).comp contDiff_snd).mul
      (contDiff_matrix_mul (contDiff_matrix_mul hA hMid) hT i j)))

private def posePartial (F : Pose × Space3 → ℝ) (z : Pose × Space3) : Pose →L[ℝ] ℝ :=
  fderiv ℝ F z ∘L ContinuousLinearMap.inl ℝ Pose Space3

private theorem posePartial_hasFDerivAt {F : Pose × Space3 → ℝ} (hF : ContDiff ℝ 1 F)
    (p : Pose) (y : Space3) :
    HasFDerivAt (fun q => F (q, y)) (posePartial F (p, y)) p := by
  have hPair : HasFDerivAt (fun q : Pose => (q, y)) (ContinuousLinearMap.inl ℝ Pose Space3) p := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      ((ContinuousLinearMap.inl ℝ Pose Space3).hasFDerivAt (x := p)).add_const (0, y)
  exact ((hF.differentiable one_ne_zero (p, y)).hasFDerivAt.comp p hPair)

private theorem posePartial_continuous {F : Pose × Space3 → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (posePartial F) :=
  (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

private theorem compactPose_integrable {E : Type*} [NormedAddCommGroup E]
    {K : Set Space3} (hK : IsCompact K) {F : Pose × Space3 → E}
    (hF : Continuous F) (p : Pose) :
    IntegrableOn (fun y => F (p, y)) K :=
  ((hF.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact hK

private theorem compactPoseIntegral_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set Space3} (hK : IsCompact K)
    {F : Pose × Space3 → E} (hF : Continuous F) :
    Continuous (fun p => ∫ y in K, F (p, y)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let U := Metric.closedBall p 1
  have hU : U ∈ 𝓝 p := Metric.closedBall_mem_nhds p one_pos
  let μ := (volume : Measure Space3).restrict K
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p 1).prod hK).bddAbove_image hF.norm.continuousOn
  apply continuousAt_of_dominated (μ := μ) (bound := fun _ => M)
  · exact Eventually.of_forall (fun q => (compactPose_integrable hK hF q).aestronglyMeasurable)
  · exact Filter.mem_of_superset hU (fun q hq =>
      (ae_restrict_mem hK.measurableSet).mono (fun y hy => hM ⟨(q, y), ⟨hq, hy⟩, rfl⟩))
  · exact integrable_const M
  · exact Eventually.of_forall (fun y =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

private theorem compactPoseIntegral_hasFDerivAt {K : Set Space3} (hK : IsCompact K)
    {F : Pose × Space3 → ℝ} (hF : ContDiff ℝ 1 F) (p : Pose) :
    HasFDerivAt (fun q => ∫ y in K, F (q, y)) (∫ y in K, posePartial F (p, y)) p := by
  let U := Metric.closedBall p 1
  have hU : U ∈ 𝓝 p := Metric.closedBall_mem_nhds p one_pos
  let μ := (volume : Measure Space3).restrict K
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hD := posePartial_continuous hF
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p 1).prod hK).bddAbove_image hD.norm.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (bound := fun _ => M) hU
  · exact Eventually.of_forall (fun q =>
      (compactPose_integrable hK hF.continuous q).aestronglyMeasurable)
  · exact compactPose_integrable hK hF.continuous p
  · exact (compactPose_integrable hK hD p).aestronglyMeasurable
  · exact (ae_restrict_mem hK.measurableSet).mono
      (fun y hy q hq => hM ⟨(q, y), ⟨hq, hy⟩, rfl⟩)
  · exact integrable_const M
  · exact Eventually.of_forall (fun y q _ => posePartial_hasFDerivAt hF q y)

private def cellClosedBall : Set Space3 := Metric.closedBall 0 0.4

private theorem poseOverlap_eq_compact (f g : Slice) (hf : SliceSupport f (Metric.ball 0 0.4)) :
    poseOverlap f g = fun p => ∫ y in cellClosedBall, overlapDensity f g p y := by
  funext p
  change (∫ y, overlapDensity f g p y) = _
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz (i j : Axis) : f.1.val i j y = 0 := image_eq_zero_of_notMem_tsupport
    (fun hs => hy (Metric.ball_subset_closedBall (hf.2 i j hs)))
  simp [overlapDensity, hz]

private theorem poseOverlap_hasFDerivAt (f g : Slice) (hf : SliceSupport f (Metric.ball 0 0.4))
    (p : Pose) :
    HasFDerivAt (poseOverlap f g)
      (∫ y in cellClosedBall, posePartial (fun z => overlapDensity f g z.1 z.2) (p, y)) p := by
  rw [poseOverlap_eq_compact f g hf]
  exact compactPoseIntegral_hasFDerivAt (isCompact_closedBall _ _) (overlapDensity_contDiff f g) p

theorem poseOverlap_contDiff (f g : Slice) (hf : SliceSupport f (Metric.ball 0 0.4)) :
    ContDiff ℝ 1 (poseOverlap f g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (poseOverlap_hasFDerivAt f g hf p).differentiableAt, ?_⟩
  have he : fderiv ℝ (poseOverlap f g) = fun p =>
      ∫ y in cellClosedBall, posePartial (fun z => overlapDensity f g z.1 z.2) (p, y) :=
    funext (fun p => (poseOverlap_hasFDerivAt f g hf p).fderiv)
  rw [he]
  exact compactPoseIntegral_continuous (isCompact_closedBall _ _)
    (posePartial_continuous (overlapDensity_contDiff f g))

private def poseAxis (a : Rigid) : Pose := EuclideanSpace.single a 1

private def poseLine (a : Rigid) (t : ℝ) : Pose := t • poseAxis a

private theorem poseLine_apply (a b : Rigid) (t : ℝ) :
    poseLine a t b = if a = b then t else 0 := by
  rw [poseLine, PiLp.smul_apply]
  by_cases h : a = b <;> simp [poseAxis, EuclideanSpace.single, h]

private theorem poseLine_zero (a : Rigid) : poseLine a 0 = 0 := zero_smul _ _

private theorem poseLine_hasDerivAt (a : Rigid) : HasDerivAt (poseLine a) (poseAxis a) 0 := by
  change HasDerivAt (fun t => t • poseAxis a) (poseAxis a) 0
  simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (poseAxis a)

private def shiftDirection (a : Rigid) : Space3 :=
  if a.val < 3 then axis (readingCoordinate a) else 0

private theorem poseShift_line (a : Rigid) (t : ℝ) :
    poseShift (poseLine a t) = t • shiftDirection a := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases a <;> fin_cases i <;>
    norm_num [poseShift, poseLine_apply, shiftDirection, readingCoordinate, axis,
      EuclideanSpace.single, PiLp.single_apply, PiLp.smul_apply]

private theorem poseMatrix_line_hasDerivAt (a : Rigid) (i j : Axis) :
    HasDerivAt (fun t => poseMatrix (poseLine a t) i j) (rigidMatrix a i j) 0 := by
  have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  fin_cases a <;>
    simp [poseMatrix, poseLine_apply, turnX_zero, turnY_zero, turnZ_zero, rigidMatrix,
      readingCoordinate] <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [turnX, turnY, turnZ, crossOp, axis, EuclideanSpace.single, PiLp.single_apply] <;>
    first
    | exact hcos
    | exact hsin
    | exact hsin.neg
    | exact hasDerivAt_const _ _

private theorem matrixProduct_line_hasDerivAt {A B : ℝ → Mat3} {A' B' : Mat3}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' i j) 0) (i j : Axis) :
    HasDerivAt (fun t => (A t * B t) i j) ((A' * B 0 + A 0 * B') i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  exact (hA i k).mul (hB k j)

private theorem coordinate_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, v i • EuclideanSpace.single i 1 = v := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

private theorem movedPoint_line_hasDerivAt (a : Rigid) (y : Space3) :
    HasDerivAt (fun t => movedPoint (poseLine a t) y)
      (-WithLp.toLp 2 ((rigidMatrix a).mulVec y) - shiftDirection a) 0 := by
  let d : Space3 := -WithLp.toLp 2 ((rigidMatrix a).mulVec y) - shiftDirection a
  change HasDerivAt _ d 0
  have h (i : Axis) : HasDerivAt (fun t => movedPoint (poseLine a t) y i) (d i) 0 := by
    have hshift (j : Axis) : HasDerivAt (fun t : ℝ => y j - t * shiftDirection a j)
        (-(shiftDirection a j)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (shiftDirection a j)).const_sub (y j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (poseMatrix_line_hasDerivAt a j i).mul (hshift j))
    have hf : (fun t => movedPoint (poseLine a t) y i) = fun t =>
        ∑ j, poseMatrix (poseLine a t) j i * (y j - t * shiftDirection a j) := by
      funext t
      simp [movedPoint, poseShift_line, Matrix.mulVec, dotProduct]
    have hd : (∑ j, (rigidMatrix a j i * (y j - 0 * shiftDirection a j) +
        poseMatrix (poseLine a 0) j i * -shiftDirection a j)) = d i := by
      simp only [zero_mul, sub_zero, poseLine_zero, poseMatrix_zero, Finset.sum_add_distrib]
      simp_rw [rigidMatrix_skew a _ i, neg_mul, Finset.sum_neg_distrib]
      simp [d, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg,
        Finset.sum_ite_eq', Finset.mem_univ]
    rwa [hf, ← hd]
  let D : ℝ →L[ℝ] Space3 := (1 : ℝ →L[ℝ] ℝ).smulRight d
  have hF : HasFDerivAt (fun t => movedPoint (poseLine a t) y) D 0 := by
    apply hasFDerivWithinAt_univ.mp
    apply (hasFDerivWithinAt_piLp 2).mpr
    intro i
    have he : PiLp.proj 2 (fun _ : Axis => ℝ) i ∘L D =
        (1 : ℝ →L[ℝ] ℝ).smulRight (d i) := by
      apply ContinuousLinearMap.ext
      intro t
      rfl
    rw [he]
    exact (h i).hasFDerivAt.hasFDerivWithinAt
  simpa [D] using hF.hasDerivAt

private theorem movedPoint_line_direction (a : Rigid) (y : Space3) (l : Axis) :
    (-WithLp.toLp 2 ((rigidMatrix a).mulVec y) - shiftDirection a : Space3) l =
      -rigidCoordinateAt a y l := by
  by_cases h : a.val < 3 <;>
    simp [rigidMatrix, shiftDirection, rigidCoordinateAt, readingCoordinate, h]

private theorem movedTensor_line_hasDerivAt (q : TT) (a : Rigid) (y : Space3) (i j : Axis) :
    HasDerivAt (fun t => movedTensor (q, 0) (poseLine a t) y i j)
      (rigidRate 0 1 q a i j y) 0 := by
  let A : ℝ → Mat3 := fun t => poseMatrix (poseLine a t)
  let B : ℝ → Mat3 := fun t => Matrix.of (fun i j => q.val i j (movedPoint (poseLine a t) y))
  let C : Mat3 := Matrix.of (fun i j => -(∑ l, rigidCoordinateAt a y l * partialD (q.val i j) l y))
  have hB (k l : Axis) : HasDerivAt (fun t => B t k l) (C k l) 0 := by
    have hD := (movedPoint_line_hasDerivAt a y)
    have hz : movedPoint (poseLine a 0) y = y := by rw [poseLine_zero, movedPoint_zero]
    have hQ : HasFDerivAt (q.val k l : Function3) (fderiv ℝ (q.val k l) y) y :=
      ((q.val k l).differentiable y).hasFDerivAt
    have hd := hQ.comp_hasDerivAt_of_eq 0 hD hz.symm
    have H : fderiv ℝ (q.val k l : Function3) y
        (-WithLp.toLp 2 ((rigidMatrix a).mulVec y) - shiftDirection a) = C k l := by
      let v : Space3 := -WithLp.toLp 2 ((rigidMatrix a).mulVec y) - shiftDirection a
      change fderiv ℝ (q.val k l : Function3) y v = C k l
      conv_lhs =>
        arg 2
        rw [← coordinate_sum v]
      simp only [map_sum, map_smul, smul_eq_mul, C, Matrix.of_apply,
        v, movedPoint_line_direction, neg_mul, Finset.sum_neg_distrib, partialD, axis]
    change HasDerivAt (fun t => B t k l) _ 0 at hd
    rwa [H] at hd
  have hA (i j : Axis) : HasDerivAt (fun t => A t i j) (rigidMatrix a i j) 0 :=
    poseMatrix_line_hasDerivAt a i j
  have hAt (i j : Axis) :
      HasDerivAt (fun t => (A t).transpose i j) ((rigidMatrix a).transpose i j) 0 := hA j i
  have h := matrixProduct_line_hasDerivAt (matrixProduct_line_hasDerivAt hA hB) hAt i j
  have hA0 : A 0 = 1 := by simp [A, poseLine_zero, poseMatrix_zero]
  have hB0 : B 0 = Matrix.of (fun i j => q.val i j y) := by
    simp [B, poseLine_zero, movedPoint_zero]
  have he : ((rigidMatrix a * B 0 + A 0 * C) * (A 0).transpose +
        (A 0 * B 0) * (rigidMatrix a).transpose) i j = rigidRate 0 1 q a i j y := by
    simp only [hA0, hB0, Matrix.transpose_one, mul_one, one_mul, Matrix.add_apply,
      C, Matrix.of_apply, rigidRate, rigidMatrix, readingCoordinate, rigidCoordinateAt,
      one_smul, sub_eq_add_neg]
    ring
  rw [he] at h
  exact h

private theorem overlapDensity_line_hasDerivAt (f : Slice) (q : TT) (a : Rigid) (y : Space3) :
    HasDerivAt (fun t => overlapDensity f (q, 0) (poseLine a t) y)
      (∑ i, ∑ j, f.1.val i j y * (rigidRateTensor q a).val i j y) 0 := by
  unfold overlapDensity
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  simpa only [rigidRateTensor_apply] using
    (movedTensor_line_hasDerivAt q a y i j).const_mul (f.1.val i j y)

private theorem poseOverlap_fderiv_basis (f : Slice) (q : TT)
    (hf : SliceSupport f (Metric.ball 0 0.4)) (hf0 : f.2 = 0) (a : Rigid) :
    fderiv ℝ (poseOverlap f (q, 0)) 0 (poseAxis a) = flat f (rigidRateTensor q a, 0) := by
  rw [(poseOverlap_hasFDerivAt f (q, 0) hf 0).fderiv]
  have hK : IsCompact cellClosedBall := isCompact_closedBall _ _
  rw [ContinuousLinearMap.integral_apply
    (compactPose_integrable hK (posePartial_continuous (overlapDensity_contDiff f (q, 0))) 0)]
  have hDerivative (y : Space3) :
      posePartial (fun z => overlapDensity f (q, 0) z.1 z.2) (0, y) (poseAxis a) =
        ∑ i, ∑ j, f.1.val i j y * (rigidRateTensor q a).val i j y := by
    have hpartial := posePartial_hasFDerivAt (overlapDensity_contDiff f (q, 0)) 0 y
    have hd := hpartial.comp_hasDerivAt_of_eq 0 (poseLine_hasDerivAt a) (poseLine_zero a).symm
    change HasDerivAt (fun t => overlapDensity f (q, 0) (poseLine a t) y) _ 0 at hd
    exact hd.deriv.symm.trans (overlapDensity_line_hasDerivAt f q a y).deriv
  simp_rw [hDerivative]
  rw [flat, hf0]
  simp only [zero_apply, zero_mul, zero_add]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hz (i j : Axis) : f.1.val i j y = 0 := image_eq_zero_of_notMem_tsupport
    (fun hs => hy (Metric.ball_subset_closedBall (hf.2 i j hs)))
  simp [hz]

theorem poseRows_contDiff (u : Fin 10 → Slice)
    (h : ∀ j : Rigid, SliceSupport (u ⟨j.val + 1, by omega⟩) (Metric.ball 0 0.4)) :
    ContDiff ℝ 1 (poseRows u) := by
  apply (contDiff_piLp 2).mpr
  exact fun j => poseOverlap_contDiff _ _ (h j)

private theorem poseRows_fderiv_basis (S : RigidStencil) (u : Fin 10 → Slice)
    (hc : ∀ j : Rigid, SliceSupport (u ⟨j.val + 1, by omega⟩) (Metric.ball 0 0.4))
    (hs : ∀ j : Rigid, (u ⟨j.val + 1, by omega⟩).2 = 0)
    (hf : u 0 = (S.fiducial, 0))
    (hr : ∀ j : Rigid, u ⟨j.val + 1, by omega⟩ = (S.rows j, 0))
    (a j : Rigid) :
    fderiv ℝ (poseRows u) 0 (poseAxis a) j = S.rowMatrix a j := by
  let π : Pose →L[ℝ] ℝ := EuclideanSpace.proj j
  have hd := π.hasFDerivAt.comp (0 : Pose) ((poseRows_contDiff u hc).differentiable one_ne_zero 0).hasFDerivAt
  have he :=
    congrArg (fun D : Pose →L[ℝ] ℝ => D (poseAxis a)) hd.fderiv
  change fderiv ℝ (poseOverlap (u ⟨j.val + 1, by omega⟩) (u 0)) 0 (poseAxis a) =
    fderiv ℝ (poseRows u) 0 (poseAxis a) j at he
  rw [← he, hf, poseOverlap_fderiv_basis _ _ (hc j) (hs j), hr]
  rfl

private theorem poseRows_fderiv_eq_coordinates (S : RigidStencil)
    (hS : SliceSupport (S.fiducial, 0) (Metric.ball 0 0.4)) (u : Fin 10 → Slice)
    (hf : u 0 = (S.fiducial, 0))
    (hr : ∀ j : Rigid, u ⟨j.val + 1, by omega⟩ = (S.rows j, 0)) (v : Pose) :
    fderiv ℝ (poseRows u) 0 v = S.coordinates v := by
  have hc (j : Rigid) : SliceSupport (u ⟨j.val + 1, by omega⟩) (Metric.ball 0 0.4) :=
    hr j ▸ S.rows_support hS j
  have hs (j : Rigid) : (u ⟨j.val + 1, by omega⟩).2 = 0 := by rw [hr j]
  calc
    fderiv ℝ (poseRows u) 0 v =
        fderiv ℝ (poseRows u) 0 (∑ a, v a • poseAxis a) :=
      congrArg (fun x => fderiv ℝ (poseRows u) 0 x) (coordinate_sum v).symm
    _ = S.coordinates v := by
      ext j
      simp only [map_sum, map_smul]
      change (∑ a, v a * fderiv ℝ (poseRows u) 0 (poseAxis a) j) =
        (∑ a, v a * S.rowMatrix a j)
      simp_rw [poseRows_fderiv_basis S u hc hs hf hr]

/-- The same control as in the printed matrix inequality bounds the derivative
of the six Euclidean pose readings. The three auxiliary pilot slots are free. -/
theorem RigidStencil.inverseSlope (S : RigidStencil)
    (hS : SliceSupport (S.fiducial, 0) (Metric.ball 0 0.4)) (u : Fin 10 → Slice)
    (hf : u 0 = (S.fiducial, 0))
    (hr : ∀ j : Rigid, u ⟨j.val + 1, by omega⟩ = (S.rows j, 0))
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ t : Rigid → ℝ,
      (∑ i, t i ^ 2) ≤ C ^ 2 * ∑ j, (∑ i, t i * S.rowMatrix i j) ^ 2) (v : Pose) :
    ‖v‖ ≤ C * ‖fderiv ℝ (poseRows u) 0 v‖ := by
  rw [poseRows_fderiv_eq_coordinates S hS u hf hr]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact hbound (fun i => v i)

theorem rigidPoseRows_inverseSlope (u : Fin 10 → Slice)
    (hf : u 0 = (rigidFiducial, 0))
    (hr : ∀ j : Rigid, u ⟨j.val + 1, by omega⟩ = (rigidRows j, 0))
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ t : Rigid → ℝ,
      (∑ i, t i ^ 2) ≤ C ^ 2 * ∑ j, (∑ i, t i * rigidRowMatrix i j) ^ 2) (v : Pose) :
    ‖v‖ ≤ C * ‖fderiv ℝ (poseRows u) 0 v‖ :=
  centralRigidStencil.inverseSlope rigidFiducial_support u hf hr hC hbound v

/-- Finitely many sets of compact rows have a common patch for the
continuity bound in the canonical library. -/
theorem poseRows_patch {ι : Type*} [Fintype ι] (u : ι → Fin 10 → Slice)
    (hc : ∀ i (j : Rigid), SliceSupport ((u i) ⟨j.val + 1, by omega⟩) (Metric.ball 0 0.4))
    {C : ℝ} (hC : 0 < C) :
    ∃ r > (0 : ℝ), ∀ i p, ‖p‖ < r → DifferentiableAt ℝ (poseRows (u i)) p ∧
      ‖fderiv ℝ (poseRows (u i)) p - fderiv ℝ (poseRows (u i)) 0‖ ≤ (2 * C)⁻¹ := by
  have hD (i : ι) := poseRows_contDiff (u i) (hc i)
  have hOne (i : ι) : ∀ᶠ p in 𝓝 (0 : Pose),
      ‖fderiv ℝ (poseRows (u i)) p - fderiv ℝ (poseRows (u i)) 0‖ ≤ (2 * C)⁻¹ := by
    have hF : Continuous (fun p =>
        ‖fderiv ℝ (poseRows (u i)) p - fderiv ℝ (poseRows (u i)) 0‖) :=
      (((hD i).continuous_fderiv one_ne_zero).sub continuous_const).norm
    have hp : 0 < (2 * C)⁻¹ := by positivity
    exact ((hF.continuousAt.eventually_lt continuousAt_const
      (show ‖fderiv ℝ (poseRows (u i)) 0 - fderiv ℝ (poseRows (u i)) 0‖ < (2 * C)⁻¹ by
        simpa only [sub_self, norm_zero] using hp))).mono (fun _ h => h.le)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr hOne)
  exact ⟨r, hr, fun i p hp => ⟨(hD i).differentiable one_ne_zero p,
    hball (by simpa [Metric.mem_ball, dist_zero_right] using hp) i⟩⟩

/-- The printed rows, overlap slope and clock visibility hold with one control
and one positive radius for finitely many pilots built from these rigid profiles. -/
theorem rigidPilot_posePatch {ι κ : Type} [Fintype κ] (F : ι → Slice) (L : κ → Pilot ι)
    (hinj : ∀ i, Function.Injective (L i))
    (hc : ∀ i j, (F (L i j)).2 = 0 ∧ SliceSupport (F (L i j)) (Metric.ball 0 0.4))
    (hfiducial : ∀ i, F (L i 0) = (rigidFiducial, 0))
    (hrows : ∀ i (j : Rigid), F (L i ⟨j.val + 1, by omega⟩) = (rigidRows j, 0))
    (hclock : ∀ i, flat (F (L i 7)) (F (L i 7)) = 1) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ),
      (∀ i, printed F (L i) 0 1 C) ∧
      (∀ i (v : Pose), ‖v‖ ≤ C * ‖fderiv ℝ (poseRows (F ∘ L i)) 0 v‖) ∧
      (∀ i p, ‖p‖ < r → DifferentiableAt ℝ (poseRows (F ∘ L i)) p ∧
        ‖fderiv ℝ (poseRows (F ∘ L i)) p - fderiv ℝ (poseRows (F ∘ L i)) 0‖ ≤ (2 * C)⁻¹) ∧
      (∀ i p, ‖p‖ < r → (1 / 2 : ℝ) ≤ poseOverlap (F (L i 7)) (F (L i 7)) p) := by
  obtain ⟨C, hC, hbound⟩ := rigidRows_control
  obtain ⟨r₁, hr₁, hslope⟩ := poseRows_patch (fun i => F ∘ L i) (fun i j => (hc i _).2) hC
  obtain ⟨r₂, hr₂, hvisible⟩ := clockOverlap_patch (fun i => F (L i 7)) (fun i => (hc i 7).1) hclock
  refine ⟨C, hC, min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hinj i, ?_, rigidRowMatrix, hbound, ?_⟩
    · simpa only [mul_one] using hc i
    · intro a j k x
      simp only [hfiducial, hrows]
      exact rigidRows_expansion a j k x
  · exact fun i => rigidPoseRows_inverseSlope (F ∘ L i) (hfiducial i) (hrows i) hC hbound
  · exact fun i p hp => hslope i p ((lt_min_iff.mp hp).1)
  · exact fun i p hp => hvisible i p ((lt_min_iff.mp hp).2)

/-- Finitely many independently normalized fiducials, each with its own
six printed rates, admit one common inverse and visibility patch. -/
theorem rigidStencils_posePatch {ι κ : Type} [Fintype κ] (F : ι → Slice) (L : κ → Pilot ι)
    (S : κ → RigidStencil)
    (hinj : ∀ i, Function.Injective (L i))
    (hc : ∀ i j, (F (L i j)).2 = 0 ∧ SliceSupport (F (L i j)) (Metric.ball 0 0.4))
    (hfiducial : ∀ i, F (L i 0) = ((S i).fiducial, 0))
    (hrows : ∀ i (j : Rigid), F (L i ⟨j.val + 1, by omega⟩) = ((S i).rows j, 0))
    (hclock : ∀ i, flat (F (L i 7)) (F (L i 7)) = 1) :
    ∃ C > (0 : ℝ), ∃ r > (0 : ℝ),
      (∀ i, printed F (L i) 0 1 C) ∧
      (∀ i (v : Pose), ‖v‖ ≤ C * ‖fderiv ℝ (poseRows (F ∘ L i)) 0 v‖) ∧
      (∀ i p, ‖p‖ < r → DifferentiableAt ℝ (poseRows (F ∘ L i)) p ∧
        ‖fderiv ℝ (poseRows (F ∘ L i)) p - fderiv ℝ (poseRows (F ∘ L i)) 0‖ ≤ (2 * C)⁻¹) ∧
      (∀ i p, ‖p‖ < r → (1 / 2 : ℝ) ≤ poseOverlap (F (L i 7)) (F (L i 7)) p) := by
  classical
  choose C₀ hC₀ hbound₀ using fun i => (S i).rows_control
  let C := 1 + ∑ i, C₀ i
  have hSum : 0 ≤ ∑ i, C₀ i := Finset.sum_nonneg (fun i _ => (hC₀ i).le)
  have hC : 0 < C := by dsimp [C]; linarith
  have hle (i : κ) : C₀ i ≤ C :=
    (Finset.single_le_sum (f := C₀) (fun j _ => (hC₀ j).le) (Finset.mem_univ i)).trans
      (by dsimp [C]; linarith)
  have hbound (i : κ) (t : Rigid → ℝ) :
      (∑ a, t a ^ 2) ≤ C ^ 2 * ∑ j, (∑ a, t a * (S i).rowMatrix a j) ^ 2 :=
    (hbound₀ i t).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hC₀ i).le (hle i) 2) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  obtain ⟨r₁, hr₁, hslope⟩ := poseRows_patch (fun i => F ∘ L i) (fun i j => (hc i _).2) hC
  obtain ⟨r₂, hr₂, hvisible⟩ := clockOverlap_patch (fun i => F (L i 7)) (fun i => (hc i 7).1) hclock
  refine ⟨C, hC, min r₁ r₂, lt_min hr₁ hr₂, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hinj i, ?_, (S i).rowMatrix, hbound i, ?_⟩
    · simpa only [mul_one] using hc i
    · intro a j k x
      simp only [hfiducial, hrows]
      exact (S i).rows_expansion a j k x
  · intro i
    exact (S i).inverseSlope (hfiducial i ▸ (hc i 0).2) (F ∘ L i)
      (hfiducial i) (hrows i) hC (hbound i)
  · exact fun i p hp => hslope i p ((lt_min_iff.mp hp).1)
  · exact fun i p hp => hvisible i p ((lt_min_iff.mp hp).2)

end QG.Scalar.Laboratory
