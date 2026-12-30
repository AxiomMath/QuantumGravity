import QG.Canonical.CellPatterns
import QG.Geometry.Constraints.TransverseTest
import QG.Approximation.Symbols.Fourier

noncomputable section

namespace QG.Scalar.Laboratory

open QG.ScalarModel

/-- The diagonal and off-diagonal screen forms transverse to the third axis. -/
def screenForm : Bool → Mat3
  | false => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | true => !![0, 1, 0; 1, 0, 0; 0, 0, 0]

theorem screenForm_symm (b : Bool) : (screenForm b).IsSymm := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

private theorem project_axis_two : Project (axis 2) =
    !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  have hn : ‖axis 2‖ = 1 := by simp [axis, EuclideanSpace.single, PiLp.norm_single]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Project, hn, kr, axis, EuclideanSpace.single, PiLp.single_apply]

theorem ttproject_screenForm (b : Bool) : TTproject (axis 2) (screenForm b) = screenForm b := by
  rw [TTproject, project_axis_two]
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [screenForm, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_succ]

theorem screenForm_independent : LinearIndependent ℝ (fun b => TTproject (axis 2) (screenForm b)) := by
  simp only [ttproject_screenForm, Fintype.linearIndependent_iff]
  intro a ha b
  rw [Fintype.sum_bool] at ha
  cases b
  · have he := congrArg (fun M : Mat3 => M 0 0) ha
    simpa [screenForm] using he
  · have he := congrArg (fun M : Mat3 => M 0 1) ha
    simpa [screenForm] using he

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace
open QG.Geometry

private def transformAt (k : Space3) : Test →ₗ[ℝ] ℂ where
  toFun f := transform f k
  map_add' f g := by
    simp only [QG.Approximation.transform_eq, QG.Approximation.complexify, map_add,
      FourierTransform.fourier_add, add_apply, mul_add]
  map_smul' r f := by
    simp only [RingHom.id_apply, QG.Approximation.transform_eq, QG.Approximation.complexify,
      map_smul, FourierTransform.fourier_smul, smul_apply, Complex.real_smul]
    ring

private theorem transformAt_apply (k : Space3) (f : Test) : transformAt k f = transform f k := rfl

private theorem transformAt_testD (k : Space3) (i : Axis) (f : Test) :
    transformAt k (testD i f) = Complex.I * (k i : ℂ) * transformAt k f := by
  simp only [transformAt_apply, QG.Approximation.transform_eq]
  change ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) *
    (𝓕 (complexTest (testD i f))) (QG.Approximation.angularScale k) = _
  rw [fourier_testD]
  rw [show QG.Approximation.angularScale k i = (2 * Real.pi)⁻¹ * k i from rfl]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ]
  rfl

private theorem transformAt_testLap (k : Space3) (f : Test) :
    transformAt k (testLap f) = -((‖k‖ ^ 2 : ℝ) : ℂ) * transformAt k f := by
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, map_sum, transformAt_testD,
    EuclideanSpace.real_norm_sq_eq, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  push_cast
  linear_combination (Complex.I_mul_I) * (k a : ℂ)^2 * transformAt k f

private theorem weightedProject (k : Space3) (i j : Axis) :
    ‖k‖ ^ 2 * Project k i j = kr i j * ‖k‖ ^ 2 - k i * k j := by
  by_cases hk : k = 0
  · simp [hk]
  · change ‖k‖ ^ 2 * (kr i j - k i * k j / ‖k‖ ^ 2) = _
    have hn := norm_ne_zero_iff.mpr hk
    field_simp

private theorem transformAt_transverseTest (k : Space3) (i j : Axis) (f : Test) :
    transformAt k (transverseTest i j f) =
      -((‖k‖ ^ 2 * Project k i j : ℝ) : ℂ) * transformAt k f := by
  rw [transverseTest, map_sub, map_smul, transformAt_testLap, transformAt_testD,
    transformAt_testD, weightedProject]
  simp only [Complex.real_smul]
  push_cast
  linear_combination -(Complex.I_mul_I) * (k i : ℂ) * (k j : ℂ) * transformAt k f

private theorem project_symm (k : Space3) (i j : Axis) : Project k i j = Project k j i := by
  change kr i j - k i * k j / ‖k‖ ^ 2 = kr j i - k j * k i / ‖k‖ ^ 2
  rw [mul_comm (k i), show kr i j = kr j i by simp [kr, eq_comm]]

private def projectedBlock (k : Space3) (a b i j : Axis) : ℝ :=
  (Project k i a * Project k j b + Project k i b * Project k j a -
    Project k i j * Project k a b) / 2

private theorem transformAt_transverseBlock (k : Space3) (a b i j : Axis) (f : Test) :
    transformAt k ((transverseBlock a b (-testLap f)).val i j) =
      ((‖k‖ ^ 6 * projectedBlock k a b i j : ℝ) : ℂ) * transformAt k f := by
  simp only [transverseBlock_apply, map_smul, map_add, map_sub, transformAt_transverseTest,
    map_neg, transformAt_testLap, projectedBlock, Complex.real_smul]
  push_cast
  ring

private theorem sum_projectedBlock (C : Mat3) (hC : C.IsSymm) (k : Space3) (i j : Axis) :
    ∑ a, ∑ b, C a b * projectedBlock k a b i j = TTproject k C i j := by
  let P := Project k
  have hprod : ∑ a, ∑ b, C a b * (P i a * P j b) = (P * C * P) i j := by
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
    rw [show P j b = P b j from project_symm k j b]
    ring
  have hswap : ∑ a, ∑ b, C a b * (P i b * P j a) = (P * C * P) i j := by
    rw [Finset.sum_comm, ← hprod]
    exact Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => by rw [hC.apply b a]))
  have htr : ∑ a, ∑ b, C a b * P a b = (P * C).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => by rw [hC.apply b a, mul_comm]))
  change (∑ a, ∑ b, C a b * ((P i a * P j b + P i b * P j a - P i j * P a b) / 2)) =
    (P * C * P - ((P * C).trace / 2) • P) i j
  have hterm (a b : Axis) :
      C a b * ((P i a * P j b + P i b * P j a - P i j * P a b) / 2) =
        (C a b * (P i a * P j b) + C a b * (P i b * P j a) -
          P i j * (C a b * P a b)) / 2 := by ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [hprod, hswap, htr]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Apply the sixth-order compact screen operator to a real scalar test. -/
def screenTensor (C : Mat3) (f : Test) : TT :=
  ∑ a, ∑ b, C a b • transverseBlock a b (-testLap f)

private theorem screenTensor_entry (C : Mat3) (f : Test) (i j : Axis) :
    (screenTensor C f).val i j = ∑ a, ∑ b, C a b • (transverseBlock a b (-testLap f)).val i j := by
  let entry : TT →ₗ[ℝ] Test :=
    (tensorEntry i j).toLinearMap.comp (LinearMap.inl ℝ TT Test)
  change entry (screenTensor C f) = _
  simp only [screenTensor, map_sum, map_smul]
  rfl

theorem screenTensor_transform (C : Mat3) (hC : C.IsSymm) (f : Test)
    (i j : Axis) (k : Space3) :
    transform ((screenTensor C f).val i j) k =
      ‖k‖^6 * TTproject k C i j * transform f k := by
  change transformAt k ((screenTensor C f).val i j) = _ * transformAt k f
  rw [screenTensor_entry]
  simp only [map_sum, map_smul, transformAt_transverseBlock, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_pow]
  simp_rw [show ∀ a b : Axis,
      (C a b : ℂ) * (‖k‖ ^ 6 * (projectedBlock k a b i j : ℂ) * transformAt k f) =
        ‖k‖ ^ 6 * ((C a b : ℂ) * (projectedBlock k a b i j : ℂ)) * transformAt k f
    from fun _ _ => by ring, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, sum_projectedBlock C hC]

theorem screenTensor_screen (C : Mat3) (hC : C.IsSymm) {f : Test} (hf : HasCompactSupport ⇑f) :
    QG.Canonical.CellPatterns.Screen C (screenTensor C f) :=
  ⟨f, hf, screenTensor_transform C hC f⟩


private theorem tsupport_test_sum {ι : Type*} [Fintype ι] (f : ι → Test) {K : Set Space3}
    (hK : IsClosed K) (hf : ∀ i, tsupport (f i : Function3) ⊆ K) :
    tsupport (⇑(∑ i, f i)) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hn
  apply hx
  rw [sum_apply]
  exact Finset.sum_eq_zero (fun i _ => image_eq_zero_of_notMem_tsupport (fun h => hn (hf i h)))

private theorem tsupport_testD (f : Test) (i : Axis) :
    tsupport (testD i f : Function3) ⊆ tsupport (f : Function3) :=
  SchwartzMap.tsupport_lineDerivOp_subset (axis i) f

private theorem tsupport_testLap (f : Test) :
    tsupport (testLap f : Function3) ⊆ tsupport (f : Function3) := by
  have h : testLap f = ∑ i, testD i (testD i f) := by
    simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply]
  rw [h]
  exact tsupport_test_sum _ isClosed_closure (fun i =>
    (tsupport_testD (testD i f) i).trans (tsupport_testD f i))

private theorem tsupport_const_smul (t : ℝ) (g : Function3) :
    tsupport (t • g) ⊆ tsupport g :=
  tsupport_smul_subset_right (fun _ => t) g

private theorem tsupport_transverseTest (f : Test) (i j : Axis) :
    tsupport (transverseTest i j f : Function3) ⊆ tsupport (f : Function3) := by
  change tsupport (kr i j • (testLap f : Function3) - (testD i (testD j f) : Function3)) ⊆ _
  exact (tsupport_sub _ _).trans (union_subset
    ((tsupport_const_smul _ _).trans (tsupport_testLap f))
    ((tsupport_testD (testD j f) i).trans (tsupport_testD f j)))

private theorem tsupport_transverseBlock (f : Test) (a b i j : Axis) :
    tsupport ((transverseBlock a b f).val i j : Function3) ⊆ tsupport (f : Function3) := by
  rw [transverseBlock_apply]
  change tsupport ((2 : ℝ)⁻¹ • ((transverseTest i a (transverseTest j b f) : Function3) +
    (transverseTest i b (transverseTest j a f) : Function3) -
    (transverseTest i j (transverseTest a b f) : Function3))) ⊆ _
  apply (tsupport_const_smul _ _).trans
  apply (tsupport_sub _ _).trans
  exact union_subset ((tsupport_add _ _).trans (union_subset
    ((tsupport_transverseTest _ i a).trans (tsupport_transverseTest f j b))
    ((tsupport_transverseTest _ i b).trans (tsupport_transverseTest f j a))))
    ((tsupport_transverseTest _ i j).trans (tsupport_transverseTest f a b))

theorem screenTensor_tsupport (C : Mat3) (f : Test) (i j : Axis) :
    tsupport ((screenTensor C f).val i j : Function3) ⊆ tsupport (f : Function3) := by
  rw [screenTensor_entry]
  apply tsupport_test_sum _ isClosed_closure
  intro a
  apply tsupport_test_sum _ isClosed_closure
  intro b
  apply (tsupport_const_smul _ _).trans
  apply (tsupport_transverseBlock (-testLap f) a b i j).trans
  change tsupport (-(testLap f : Function3)) ⊆ _
  rw [tsupport_neg]
  exact tsupport_testLap f

private theorem screen_smul (C : Mat3) (t : ℝ) {q : TT} (h : QG.Canonical.CellPatterns.Screen C q) :
    QG.Canonical.CellPatterns.Screen C (t • q) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨t • f, ?_, ?_⟩
  · change HasCompactSupport (t • (f : Function3))
    exact hf.smul_left (f := fun _ => t)
  · intro i j k
    change transformAt k (t • q.val i j) = _ * transformAt k (t • f)
    rw [map_smul, map_smul, transformAt_apply, h]
    change t • (_ * transform f k) = _ * (t • transform f k)
    simp only [Complex.real_smul]
    ring

private theorem project_smul (k : Space3) {t : ℝ} (ht : t ≠ 0) :
    Project (t • k) = Project k := by
  by_cases hk : k = 0
  · simp [hk]
  ext i j
  simp only [Project, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  have hn := norm_ne_zero_iff.mpr hk
  field_simp

private theorem nonzero_screenTensor (b : Bool) (f : Test) (hf : transform f 0 ≠ 0) :
    screenTensor (screenForm b) f ≠ 0 := by
  have hOpen : IsOpen {k | transform f k ≠ 0} := by
    simp only [← QG.Approximation.frequency_apply]
    exact isOpen_ne_fun (QG.Approximation.frequency f).continuous continuous_const
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hOpen 0 hf
  let k : Space3 := (δ / 2) • axis 2
  have hAxis : ‖axis 2‖ = 1 := by simp [axis, EuclideanSpace.single, PiLp.norm_single]
  have hkNorm : ‖k‖ = δ / 2 := by
    change ‖(δ / 2) • axis 2‖ = _
    rw [norm_smul, hAxis, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
  have hk : transform f k ≠ 0 := hsub (by
    rw [Metric.mem_ball, dist_zero_right, hkNorm]
    linarith)
  have hproject : TTproject k (screenForm b) = screenForm b := by
    simp only [k, TTproject, project_smul _ (half_pos hδ).ne']
    exact ttproject_screenForm b
  let j : Axis := if b then 1 else 0
  have hentry : screenForm b 0 j = 1 := by cases b <;> rfl
  intro hz
  have ht := screenTensor_transform (screenForm b) (screenForm_symm b) f 0 j k
  rw [hz, hproject, hentry, hkNorm] at ht
  have hzero : transform (0 : Test) k = 0 := by
    change transformAt k 0 = 0
    exact map_zero _
  change transform (0 : Test) k = _ at ht
  apply hk
  rw [hzero] at ht
  simpa [hδ.ne'] using ht.symm

/-- A unit purely tensor profile of either screen form fits inside any open ball. -/
theorem exists_screenPattern (b : Bool) (p : Space3) {r : ℝ} (hr : 0 < r) :
    ∃ u : Slice, u.2 = 0 ∧ QG.Canonical.CellPatterns.Screen (screenForm b) u.1 ∧
      SliceSupport u (Metric.ball p r) ∧ flat u u = 1 := by
  let β : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let f : Test := β.hasCompactSupport.toSchwartzMap β.contDiff
  have hfSupport : HasCompactSupport (f : Function3) := β.hasCompactSupport
  have hfBall : tsupport (f : Function3) ⊆ Metric.ball p r := by
    change tsupport (β : Function3) ⊆ _
    rw [β.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [β]; linarith)
  have hIntegral : 0 < ∫ x, f x := by
    apply integral_pos_of_integrable_nonneg_nonzero (x := p) f.continuous f.integrable
    · exact β.nonneg'
    · change β p ≠ 0
      exact (β.pos_of_mem_ball (Metric.mem_ball_self β.rOut_pos)).ne'
  have hfZero : transform f 0 ≠ 0 := by
    simp only [transform, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [integral_complex_ofReal]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
      (Complex.ofReal_ne_zero.mpr hIntegral.ne')
  let u : Slice := (screenTensor (screenForm b) f, 0)
  have hu : u ≠ 0 := fun h =>
    nonzero_screenTensor b f hfZero (congrArg Prod.fst h)
  have hmass := QG.Approximation.flat_pos u hu
  let t : ℝ := (Real.sqrt (flat u u))⁻¹
  have ht : 0 < Real.sqrt (flat u u) := Real.sqrt_pos_of_pos hmass
  refine ⟨t • u, ?_, screen_smul _ t (screenTensor_screen _ (screenForm_symm b) hfSupport), ?_, ?_⟩
  · change t • (0 : Test) = 0
    exact smul_zero _
  · constructor
    · change tsupport (t • (0 : Function3)) ⊆ _
      simp
    · intro i j
      change tsupport (t • ((screenTensor (screenForm b) f).val i j : Function3)) ⊆ _
      exact (tsupport_const_smul _ _).trans ((screenTensor_tsupport _ _ _ _).trans hfBall)
  · have hscale : flat (t • u) (t • u) = t ^ 2 * flat u u := by
      simp only [QG.Approximation.flat_eq_inner, map_smul, real_inner_smul_left,
        real_inner_smul_right]
      ring
    rw [hscale]
    change (Real.sqrt (flat u u))⁻¹ ^ 2 * flat u u = 1
    calc
      _ = (Real.sqrt (flat u u))⁻¹ ^ 2 * (Real.sqrt (flat u u)) ^ 2 :=
        congrArg ((Real.sqrt (flat u u))⁻¹ ^ 2 * ·) (Real.sq_sqrt hmass.le).symm
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht.ne', one_pow]

end QG.Scalar.Laboratory
