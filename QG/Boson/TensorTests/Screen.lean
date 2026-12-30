import QG.Boson.Sectors

/-! Real coordinate projections onto the transverse trace-free screen
and the scalar line. Coordinate recovery uses nonzero momentum. -/

noncomputable section
open scoped ComplexConjugate ContDiff
namespace QG.Boson.TensorTests
open ScalarModel

private def kronecker (i j : Axis) : ℝ := if i = j then 1 else 0

private def momentumSquare (k : Space3) : ℝ := ∑ i, (k i)^2

private theorem momentumSquare_ne {k : Space3} (hk : k ≠ 0) : momentumSquare k ≠ 0 := by
  intro h
  apply hk
  ext i
  have hle : (k i)^2 ≤ momentumSquare k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i)
  have hi : k i = 0 := by rw [h] at hle; nlinarith
  simpa using hi

private def plane (k : Space3) (x i : Axis) : ℝ :=
  kronecker x i - k i * (k x / momentumSquare k)

private theorem plane_symm (k : Space3) (x i : Axis) : plane k x i = plane k i x := by
  unfold plane kronecker
  by_cases h : x = i
  · subst i
    rfl
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
    ring

private theorem sum_plane_momentum {k : Space3} (hk : k ≠ 0) (x : Axis) :
    ∑ i, k i * plane k x i = 0 := by
  have term (i : Axis) : k i * plane k x i =
      k i * kronecker x i - (k i)^2 * (k x / momentumSquare k) := by
    unfold plane
    ring
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ i, k i * kronecker x i) - momentumSquare k * (k x / momentumSquare k) = 0
  have hd : (∑ i, k i * kronecker x i) = k x := by
    simp [kronecker, mul_ite]
  rw [hd]
  field_simp [momentumSquare_ne hk]
  ring

private theorem sum_plane_mul_plane {k : Space3} (hk : k ≠ 0) (x y : Axis) :
    ∑ i, plane k x i * plane k y i = plane k x y := by
  have term (i : Axis) : plane k x i * plane k y i =
      plane k x i * kronecker y i - (k i * plane k x i) * (k y / momentumSquare k) := by
    rw [show plane k y i = kronecker y i - k i * (k y / momentumSquare k) from rfl]
    ring
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp [kronecker, mul_ite, sum_plane_momentum hk x]

private theorem plane_trace {k : Space3} (hk : k ≠ 0) : ∑ i, plane k i i = 2 := by
  have term (i : Axis) : plane k i i = 1 - (k i)^2 / momentumSquare k := by
    unfold plane kronecker
    simp
    ring
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.sum_div]
  change (∑ _ : Axis, (1 : ℝ)) - momentumSquare k / momentumSquare k = 2
  norm_num [div_self (momentumSquare_ne hk), Axis]

private def tensorCoeff (k : Space3) (x y i j : Axis) : ℝ :=
  (plane k x i * plane k y j + plane k y i * plane k x j -
    plane k x y * plane k i j) / 2

private theorem tensorCoeff_symm (k : Space3) (x y i j : Axis) :
    tensorCoeff k x y i j = tensorCoeff k x y j i := by
  unfold tensorCoeff
  rw [plane_symm k i j]
  ring

private theorem tensorCoeff_trace {k : Space3} (hk : k ≠ 0) (x y : Axis) :
    ∑ i, tensorCoeff k x y i i = 0 := by
  simp only [tensorCoeff, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_plane_mul_plane hk, plane_trace hk]
  rw [plane_symm k y x]
  ring

private theorem tensorCoeff_transverse {k : Space3} (hk : k ≠ 0) (x y j : Axis) :
    ∑ i, k i * tensorCoeff k x y i j = 0 := by
  have term (i : Axis) : k i * tensorCoeff k x y i j =
    ((k i * plane k x i) * plane k y j + (k i * plane k y i) * plane k x j -
      (k i * plane k j i) * plane k x y) / 2 := by
    unfold tensorCoeff
    rw [plane_symm k i j]
    ring
  simp_rw [term, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  simp [sum_plane_momentum hk]

/-- The real scalar and transverse traceless projections of the coordinate vectors. -/
def screenCoordinate (a : Component) (k : Space3) (b : Component) : ℂ :=
  match a, b with
  | .inl (x, y), .inl (i, j) => if k = 0 then 0 else (tensorCoeff k x y i j : ℂ)
  | .inr _, .inr _ => 1
  | _, _ => 0

theorem screenCoordinate_screen (a : Component) (k : Space3) :
    Screen k (screenCoordinate a k) := by
  cases a with
  | inr a => simp [Screen, tt, screenCoordinate]
  | inl a =>
    rcases a with ⟨x, y⟩
    by_cases hk : k = 0
    · simp [Screen, tt, screenCoordinate, hk]
    · refine ⟨?_, ?_, ?_⟩
      · intro i j
        simp [tt, screenCoordinate, hk, tensorCoeff_symm]
      · simp only [tt, screenCoordinate, ite_eq_right hk, ← Complex.ofReal_sum,
          tensorCoeff_trace hk, Complex.ofReal_zero]
      · intro j
        simp only [tt, screenCoordinate, ite_eq_right hk, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
          tensorCoeff_transverse hk, Complex.ofReal_zero]

private theorem measurable_plane (x i : Axis) : Measurable fun k => plane k x i := by
  have coord (i : Axis) : Measurable fun (k : Space3) => k i :=
    (PiLp.continuous_apply 2 _ i).measurable
  unfold plane momentumSquare
  fun_prop

theorem measurable_screenCoordinate (a b : Component) :
    Measurable fun k => screenCoordinate a k b := by
  rcases a with a | a <;> rcases b with b | b
  · rcases a with ⟨x, y⟩
    rcases b with ⟨i, j⟩
    change Measurable (fun k : Space3 => if k ∈ ({0} : Set Space3) then 0
      else (tensorCoeff k x y i j : ℂ))
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    unfold tensorCoeff
    have h := measurable_plane
    fun_prop
  all_goals exact measurable_const

private theorem sum_plane_screen_row {k : Space3} {w : Fibre} (hw : Screen k w)
    (i y : Axis) : ∑ j, (plane k y j : ℂ) * w (tt i j) = w (tt i y) := by
  have term (j : Axis) : (plane k y j : ℂ) * w (tt i j) =
      (kronecker y j : ℂ) * w (tt i j) -
      (k y / momentumSquare k : ℝ) * ((k j : ℂ) * w (tt j i)) := by
    rw [plane, Complex.ofReal_sub, Complex.ofReal_mul, hw.1 j i]
    ring
  simp_rw [term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [kronecker, apply_ite Complex.ofReal, ite_mul, hw.2.2 i]

private theorem sum_planes_screen {k : Space3} {w : Fibre} (hw : Screen k w)
    (x y : Axis) :
    ∑ i, ∑ j, (plane k x i : ℂ) * (plane k y j : ℂ) * w (tt i j) = w (tt x y) := by
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_plane_screen_row hw]
  simpa only [hw.1 _ y] using sum_plane_screen_row hw y x

private theorem sum_plane_screen_trace {k : Space3} {w : Fibre} (hw : Screen k w) :
    ∑ i, ∑ j, (plane k i j : ℂ) * w (tt i j) = 0 := by
  simp_rw [sum_plane_screen_row hw]
  exact hw.2.1

theorem screenCoordinate_pair {k : Space3} (hk : k ≠ 0) {w : Fibre} (hw : Screen k w)
    (a : Component) : ∑ b, conj (screenCoordinate a k b) * w b = w a := by
  rcases a with a | a
  · rcases a with ⟨x, y⟩
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, screenCoordinate, ite_eq_right hk,
      Complex.conj_ofReal, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    change (∑ i, ∑ j, (tensorCoeff k x y i j : ℂ) * w (tt i j)) = w (tt x y)
    have term (i j : Axis) : (tensorCoeff k x y i j : ℂ) * w (tt i j) =
        (((plane k x i : ℂ) * (plane k y j : ℂ) * w (tt i j) +
          (plane k y i : ℂ) * (plane k x j : ℂ) * w (tt i j)) -
          (plane k x y : ℂ) * ((plane k i j : ℂ) * w (tt i j))) / 2 := by
      push_cast [tensorCoeff]
      ring
    simp_rw [term, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_planes_screen hw, sum_plane_screen_trace hw]
    rw [hw.1 y x]
    ring
  · cases a
    simp [Fintype.sum_sum_type, screenCoordinate]

private theorem contDiffAt_plane (x i : Axis) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => plane q x i) k := by
  have coord (j : Axis) : ContDiffAt ℝ ∞ (fun q : Space3 => q j) k :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Axis => ℝ) j).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ momentumSquare k := by
    unfold momentumSquare
    exact ContDiffAt.sum (fun j _ => (coord j).pow 2)
  exact contDiffAt_const.sub ((coord i).mul ((coord x).div hd (momentumSquare_ne hk)))

/-- The projected coordinate section is smooth away from the zero momentum. -/
theorem contDiffAt_screenCoordinate (a b : Component) {k : Space3} (hk : k ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => screenCoordinate a q b) k := by
  rcases a with ⟨x, y⟩ | a <;> rcases b with ⟨i, j⟩ | b
  · have ht : ContDiffAt ℝ ∞ (fun q => tensorCoeff q x y i j) k := by
      unfold tensorCoeff
      apply ContDiffAt.div_const
      exact (((contDiffAt_plane x i hk).mul (contDiffAt_plane y j hk)).add
        ((contDiffAt_plane y i hk).mul (contDiffAt_plane x j hk))).sub
        ((contDiffAt_plane x y hk).mul (contDiffAt_plane i j hk))
    have hcomplex : ContDiffAt ℝ ∞ (fun q => (tensorCoeff q x y i j : ℂ)) k :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp k ht
    refine hcomplex.congr_of_eventuallyEq ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show k ∉ ({0} : Set Space3) from hk)]
      with q hq
    have hq' : q ≠ 0 := hq
    simp [screenCoordinate, hq']
  all_goals exact contDiffAt_const

end QG.Boson.TensorTests
