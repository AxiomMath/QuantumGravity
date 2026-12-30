import QG.Canonical.Scattering

/-! Screen and smoothness properties of the tensor basis contraction. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem sum_mul_kr (f : Axis → ℝ) (i : Axis) :
    ∑ a, f a * kr i a = f i := by
  simp [kr, mul_ite]

private theorem kr_symm (i j : Axis) : kr i j = kr j i := by
  simp [kr, eq_comm]

theorem project_symm (k : Space3) (i j : Axis) : Project k i j = Project k j i := by
  simp only [Project, Matrix.of_apply, kr_symm i j, mul_comm (k i) (k j)]

private theorem project_transverse {k : Space3} (hk : k ≠ 0) (j : Axis) :
    ∑ i, k i * Project k i j = 0 := by
  have term (i : Axis) : k i * Project k i j =
      k i * kr j i - (k i) ^ 2 * (k j / ‖k‖ ^ 2) := by
    simp only [Project, Matrix.of_apply, kr_symm i j]
    ring
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mul_kr,
    ← EuclideanSpace.real_norm_sq_eq]
  field_simp [norm_ne_zero_iff.mpr hk]
  ring

theorem project_idempotent {k : Space3} (hk : k ≠ 0) (a b : Axis) :
    ∑ i, Project k a i * Project k i b = Project k a b := by
  have term (i : Axis) : Project k a i * Project k i b =
      Project k a i * kr b i - (k i * Project k i a) * (k b / ‖k‖ ^ 2) := by
    rw [show Project k i b = kr i b - k i * k b / ‖k‖ ^ 2 from rfl,
      kr_symm i b, project_symm k i a]
    ring
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mul_kr,
    project_transverse hk, zero_mul, sub_zero]

theorem project_trace {k : Space3} (hk : k ≠ 0) :
    ∑ i, Project k i i = 2 := by
  calc
    _ = (∑ _ : Axis, (1 : ℝ)) - (∑ i, (k i) ^ 2) / ‖k‖ ^ 2 := by
      simp only [Project, Matrix.of_apply, kr, ite_true, Finset.sum_sub_distrib,
        ← Finset.sum_div, pow_two]
    _ = _ := by
      rw [← EuclideanSpace.real_norm_sq_eq, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))]
      norm_num [Axis]

def symmetricBasis (i j : Axis) : Mat3 :=
  Matrix.of fun a b => (kr i a * kr j b + kr i b * kr j a) / 2

private theorem project_basis_left (k : Space3) (a b i j : Axis) :
    (Project k * symmetricBasis i j) a b =
      (Project k a i * kr j b + Project k a j * kr i b) / 2 := by
  calc
    _ = ∑ r, (Project k a r * kr i r * kr j b + Project k a r * kr j r * kr i b) / 2 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro r _
      simp only [symmetricBasis, Matrix.of_apply]
      ring
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_mul_kr, sum_mul_kr]

def ttBasisCoeff (k : Space3) (a b i j : Axis) : ℝ :=
  (Project k a i * Project k b j + Project k a j * Project k b i -
    Project k a b * Project k i j) / 2

theorem ttBasis_apply (k : Space3) (a b i j : Axis) :
    TTproject k (symmetricBasis i j) a b = ttBasisCoeff k a b i j := by
  have hmul : (Project k * symmetricBasis i j * Project k) a b =
      (Project k a i * Project k j b + Project k a j * Project k i b) / 2 := by
    rw [Matrix.mul_apply]
    simp_rw [project_basis_left, div_mul_eq_mul_div, add_mul, mul_assoc, ← Finset.sum_div,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (kr j _), mul_comm (kr i _), sum_mul_kr]
  have htrace : (Project k * symmetricBasis i j).trace = Project k i j := by
    simp_rw [Matrix.trace, Matrix.diag_apply, project_basis_left, ← Finset.sum_div,
      Finset.sum_add_distrib, sum_mul_kr, project_symm k j i]
    ring
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hmul, htrace,
    ttBasisCoeff, project_symm k j b, project_symm k i b]
  ring

private theorem ttBasisCoeff_symm (k : Space3) (a b i j : Axis) :
    ttBasisCoeff k a b i j = ttBasisCoeff k a b j i := by
  unfold ttBasisCoeff
  rw [project_symm k j i]
  ring

private theorem ttBasisCoeff_trace {k : Space3} (hk : k ≠ 0) (a b : Axis) :
    ∑ i, ttBasisCoeff k a b i i = 0 := by
  have hid : (∑ i, Project k a i * Project k b i) = Project k a b := by
    simp_rw [project_symm k b]
    exact project_idempotent hk a b
  simp only [ttBasisCoeff, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hid, project_trace hk]
  ring

private theorem ttBasisCoeff_transverse {k : Space3} (hk : k ≠ 0) (a b j : Axis) :
    ∑ i, k i * ttBasisCoeff k a b i j = 0 := by
  have term (i : Axis) : k i * ttBasisCoeff k a b i j =
      ((k i * Project k i a) * Project k b j + (k i * Project k i b) * Project k a j -
        (k i * Project k i j) * Project k a b) / 2 := by
    unfold ttBasisCoeff
    rw [project_symm k a i, project_symm k b i]
    ring
  simp_rw [term, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, project_transverse hk]
  simp

theorem ttBasis_real_screen {k : Space3} (hk : k ≠ 0) (a b : Axis) :
    (∀ i j, ttBasisCoeff k i j a b = ttBasisCoeff k j i a b) ∧
    (∑ i, ttBasisCoeff k i i a b) = 0 ∧
    (∀ j, ∑ i, k i * ttBasisCoeff k i j a b = 0) := by
  have h (i j : Axis) : ttBasisCoeff k i j a b = ttBasisCoeff k a b i j := by
    unfold ttBasisCoeff
    rw [project_symm k i a, project_symm k j b, project_symm k i b, project_symm k j a]
    ring
  simp only [h]
  exact ⟨ttBasisCoeff_symm k a b, ttBasisCoeff_trace hk a b, ttBasisCoeff_transverse hk a b⟩

theorem traceWith_tensor (k : Space3) (T : CTensor) (i j : Axis) :
    traceWith (basisMode k (tt i j)).1 T =
      ∑ a : Axis, ∑ b : Axis, (ttBasisCoeff k a b i j : ℂ) * T a.succ b.succ := by
  simp only [traceWith, tt, basisMode, spatialPolarization, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Fin.cases_succ]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ]
  apply Finset.sum_congr rfl
  intro b _
  change (TTproject k (symmetricBasis i j) a b : ℂ) * T a.succ b.succ = _
  rw [ttBasis_apply]

theorem screen_traceWith (k : Space3) (hk : k ≠ 0) (T : CTensor) :
    Screen k (fun a => traceWith (basisMode k a).1 T) := by
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · simp only [traceWith_tensor]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_congr rfl fun b _ => by rw [ttBasisCoeff_symm]
  · simp_rw [traceWith_tensor]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, ttBasisCoeff_trace hk,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  · simp_rw [traceWith_tensor, Finset.mul_sum, ← mul_assoc, ← Complex.ofReal_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, ttBasisCoeff_transverse hk,
      Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

private theorem smooth_project (k : Space3) (hk : k ≠ 0) (n : ℕ) (i j : Axis) :
    ContDiffAt ℝ n (fun p => Project p i j) k := by
  have coord (a : Axis) : ContDiffAt ℝ n (fun p : Space3 => p a) k :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) a).contDiff.contDiffAt
  have hnorm : ContDiffAt ℝ n (fun p : Space3 => ‖p‖ ^ 2) k := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact ContDiffAt.sum fun a _ => (coord a).pow 2
  simp only [Project, Matrix.of_apply]
  exact contDiffAt_const.sub (((coord i).mul (coord j)).div hnorm
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hk)))

theorem smooth_traceWith (k : Space3) (hk : k ≠ 0) (T : CTensor)
    (a : Component) (n : ℕ) :
    ContDiffAt ℝ n (fun p => traceWith (basisMode p a).1 T) k := by
  rcases a with ⟨i, j⟩ | a
  · change ContDiffAt ℝ n (fun p => traceWith (basisMode p (tt i j)).1 T) k
    simp_rw [traceWith_tensor]
    have hcoef (a b : Axis) : ContDiffAt ℝ n (fun p => (ttBasisCoeff p a b i j : ℂ)) k := by
      apply Complex.ofRealCLM.contDiff.contDiffAt.comp k
      apply ContDiffAt.div_const
      exact (((smooth_project k hk n a i).mul (smooth_project k hk n b j)).add
        ((smooth_project k hk n a j).mul (smooth_project k hk n b i))).sub
        ((smooth_project k hk n a b).mul (smooth_project k hk n i j))
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hcoef a b).mul contDiffAt_const
  · change ContDiffAt ℝ n (fun _ : Space3 => traceWith (0 : CTensor) T) k
    exact contDiffAt_const

end QG.Scalar.Scattering
