import QG.Scalar.Geometry.Dirichlet.InverseForm
import QG.Geometry.Hamiltonian.GradientL2

/-! The Dirichlet estimate for the polarized vacuum form. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace NNReal ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

namespace Dirichlet

abbrev TestAux := (Test × (Axis → Test)) × (Test × (Axis → Test))

def testAux (a : TestAux) : Aux :=
  ((a.1.1, fun i => a.1.2 i), a.2.1, fun i => a.2.2 i)

def compactAux (a : TestAux) : Prop := QG.ScalarModel.variation (testAux a)

private theorem compactAux_iff (a : TestAux) :
    compactAux a ↔ HasCompactSupport (a.1.1 : Function3) ∧
      HasCompactSupport (a.2.1 : Function3) ∧
      (∀ i, HasCompactSupport (a.1.2 i : Function3)) ∧
      (∀ i, HasCompactSupport (a.2.2 i : Function3)) := by
  constructor
  · intro h
    refine ⟨(h _ (by simp [testAux, auxFields])).1, (h _ (by simp [testAux, auxFields])).1,
      fun i => (h _ ?_).1, fun i => (h _ ?_).1⟩
    · simp only [testAux, auxFields, List.mem_append, List.mem_ofFn]
      exact Or.inl (Or.inr ⟨i, rfl⟩)
    · simp only [testAux, auxFields, List.mem_append, List.mem_ofFn]
      exact Or.inr ⟨i, rfl⟩
  · rintro ⟨hu, hn, hY, hV⟩ f hf
    simp only [testAux, auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn] at hf
    rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨hu, fun n => (a.1.1).smooth n⟩
    · exact ⟨hn, fun n => (a.2.1).smooth n⟩
    · exact ⟨hY i, fun n => (a.1.2 i).smooth n⟩
    · exact ⟨hV i, fun n => (a.2.2 i).smooth n⟩

theorem exists_testAux {v : Aux} (hv : QG.ScalarModel.variation v) :
    ∃ a : TestAux, testAux a = v := by
  let make (f : Function3) (h : f ∈ auxFields v) : Test :=
    (hv f h).1.toSchwartzMap (contDiff_infty.mpr (hv f h).2)
  have hvu : v.1.1 ∈ auxFields v := by simp [auxFields]
  have hvn : v.2.1 ∈ auxFields v := by simp [auxFields]
  have hvY (i : Axis) : v.1.2 i ∈ auxFields v := by
    simp only [auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  have hvV (i : Axis) : v.2.2 i ∈ auxFields v := by
    simp only [auxFields, List.mem_append, List.mem_ofFn]
    exact Or.inr ⟨i, rfl⟩
  exact ⟨((make _ hvu, fun i => make _ (hvY i)), make _ hvn, fun i => make _ (hvV i)), rfl⟩

def scalarGradient : Test →L[ℝ] TensorL2 :=
  tensorL2 ∘L ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j => if j = 0 then testD i else 0

def longGradient : (Axis → Test) →L[ℝ] TensorL2 := longitudinalL2 ∘L vectorGradient

private theorem scalar_inner (f g : Test) :
    ⟪scalarGradient f, scalarGradient g⟫_ℝ = ∫ x, flatScalarPair f g x := by
  change ⟪tensorL2 _, tensorL2 _⟫_ℝ = _
  rw [tensorL2_inner]
  apply integral_congr_ae (.of_forall fun x => ?_)
  simp only [flatScalarPair]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (0 : Axis)]
  · simp [testD_apply]
  · intro j _ h
    simp [h]
  · simp

private def longTest (Y : Axis → Test) : TensorTest := fun i j =>
  testD i (Y j) + testD j (Y i) - (2 / 3 * kr i j) • ∑ k, testD k (Y k)

private theorem longTest_apply (Y : Axis → Test) (i j : Axis) (x : Space3) :
    longTest Y i j x = longitudinal (fun k => Y k) i j x := by
  simp only [longTest, longitudinal, divergence, sub_apply, add_apply, smul_apply,
    sum_apply, smul_eq_mul, testD_apply]

private theorem long_eq (Y : Axis → Test) : longGradient Y = tensorL2 (longTest Y) := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  simp only [longGradient, ContinuousLinearMap.comp_apply, longitudinalL2_apply, vectorGradient_apply,
    tensorL2_apply, longTest, map_sub, map_add, map_smul, map_sum]

private theorem vector_inner (Y V : Axis → Test) :
    ⟪longGradient Y, longGradient V⟫_ℝ = ∫ x, flatVectorPair (fun i => Y i) (fun i => V i) x := by
  rw [long_eq, long_eq, tensorL2_inner]
  simp only [longTest_apply, flatVectorPair]

private theorem scalar_inner_integrable (f g : Test) : Integrable (flatScalarPair f g) := by
  apply integrable_finsetSum
  intro i _
  change Integrable (fun x => (testD i f) x * (testD i g) x)
  exact ((testD i f).memLp 2 volume).integrable_mul ((testD i g).memLp 2 volume)

private theorem vector_inner_integrable (Y V : Axis → Test) :
    Integrable (flatVectorPair (fun i => Y i) (fun i => V i)) := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  change Integrable (fun x => longitudinal (fun i => Y i) i j x * longitudinal (fun i => V i) i j x)
  simp_rw [← longTest_apply]
  exact ((longTest Y i j).memLp 2 volume).integrable_mul ((longTest V i j).memLp 2 volume)

private theorem scalar_norm (f : Test) :
    ‖scalarGradient f‖ ^ 2 = ∑ i, ∫ x, (partialD f i x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, scalar_inner]
  unfold flatScalarPair
  rw [integral_finsetSum _]
  · simp only [pow_two]
  · intro i _
    change Integrable (fun x => (testD i f) x * (testD i f) x)
    exact ((testD i f).memLp 2 volume).integrable_mul ((testD i f).memLp 2 volume)

private theorem vector_norm (Y : Axis → Test) :
    ‖vectorGradient Y‖ ^ 2 = ∑ j, ∑ i, ∫ x, (partialD (Y j) i x) ^ 2 := by
  have hY : vectorGradient Y = tensorL2 (fun i j => testD i (Y j)) := by
    apply PiLp.ext
    rintro ⟨i,j⟩
    exact (vectorGradient_apply Y i j).trans (tensorL2_apply (fun i j => testD i (Y j)) i j).symm
  rw [← real_inner_self_eq_norm_sq, hY, tensorL2_inner]
  simp only [testD_apply, pow_two]
  have hi (i j : Axis) :
      Integrable (fun x => partialD (Y j) i x * partialD (Y j) i x) := by
    change Integrable (fun x => (testD i (Y j)) x * (testD i (Y j)) x)
    exact ((testD i (Y j)).memLp 2 volume).integrable_mul ((testD i (Y j)).memLp 2 volume)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  rw [Finset.sum_comm]

theorem dir_sq (a : TestAux) :
    dirichlet (testAux a) ^ 2 = ‖scalarGradient a.1.1‖ ^ 2 + ‖scalarGradient a.2.1‖ ^ 2 +
      ‖vectorGradient a.1.2‖ ^ 2 + ‖vectorGradient a.2.2‖ ^ 2 := by
  rw [scalar_norm, scalar_norm, vector_norm, vector_norm]
  simp only [dirichlet, auxFields, testAux, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.map_ofFn, List.sum_ofFn, add_zero, Function.comp_apply]
  rw [Real.sq_sqrt]
  have h (f : Function3) : 0 ≤ ∑ i, ∫ x, (partialD f i x)^2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  exact add_nonneg (add_nonneg (add_nonneg (h _) (h _))
    (Finset.sum_nonneg fun _ _ => h _)) (Finset.sum_nonneg fun _ _ => h _)

private theorem norm_slots (a : TestAux) : ‖scalarGradient a.1.1‖ ≤ dirichlet (testAux a) ∧
      ‖scalarGradient a.2.1‖ ≤ dirichlet (testAux a) ∧
      ‖vectorGradient a.1.2‖ ≤ dirichlet (testAux a) ∧
      ‖vectorGradient a.2.2‖ ≤ dirichlet (testAux a) := by
  have hd := dir_sq a
  have hn := dirichlet_nonneg (testAux a)
  refine ⟨le_of_sq_le_sq ?_ hn, le_of_sq_le_sq ?_ hn, le_of_sq_le_sq ?_ hn, le_of_sq_le_sq ?_ hn⟩ <;>
    rw [hd] <;> linarith only [sq_nonneg ‖scalarGradient a.1.1‖, sq_nonneg ‖scalarGradient a.2.1‖,
      sq_nonneg ‖vectorGradient a.1.2‖, sq_nonneg ‖vectorGradient a.2.2‖]

def hilbertForm (c : Constants) (a b : TestAux) : ℝ :=
  2 * c.gamma * ⟪longGradient a.1.2, longGradient b.1.2⟫_ℝ +
    ⟪longGradient a.1.2, longGradient b.2.2⟫_ℝ + ⟪longGradient a.2.2, longGradient b.1.2⟫_ℝ -
    c.gamma⁻¹ * ⟪scalarGradient a.1.1, scalarGradient b.1.1⟫_ℝ -
    (2 / c.gamma) * (⟪scalarGradient a.1.1, scalarGradient b.2.1⟫_ℝ +
      ⟪scalarGradient a.2.1, scalarGradient b.1.1⟫_ℝ)

theorem hilbertForm_integral (c : Constants) (a b : TestAux) :
    hilbertForm c a b = ∫ x, flatMixedDensity c (testAux a) (testAux b) x := by
  let y := flatVectorPair (fun i => a.1.2 i) (fun i => b.1.2 i)
  let yv := flatVectorPair (fun i => a.1.2 i) (fun i => b.2.2 i)
  let vy := flatVectorPair (fun i => a.2.2 i) (fun i => b.1.2 i)
  let u := flatScalarPair (a.1.1 : Function3) b.1.1
  let un := flatScalarPair (a.1.1 : Function3) b.2.1
  let nu := flatScalarPair (a.2.1 : Function3) b.1.1
  have hy : Integrable y := vector_inner_integrable a.1.2 b.1.2
  have hyv : Integrable yv := vector_inner_integrable a.1.2 b.2.2
  have hvy : Integrable vy := vector_inner_integrable a.2.2 b.1.2
  have hu : Integrable u := scalar_inner_integrable a.1.1 b.1.1
  have hun : Integrable un := scalar_inner_integrable a.1.1 b.2.1
  have hnu : Integrable nu := scalar_inner_integrable a.2.1 b.1.1
  simp only [hilbertForm, scalar_inner, vector_inner]
  let y' := fun x => 2*c.gamma*y x
  let u' := fun x => c.gamma⁻¹*u x
  let n' := fun x => (2/c.gamma)*(un+nu) x
  change _ = ∫ x, (y' + yv + vy - u' - n') x
  have hy' : Integrable y' := hy.const_mul _
  have hu' : Integrable u' := hu.const_mul _
  have hn' : Integrable n' := (hun.add hnu).const_mul _
  calc
    _ = (∫ x, y' x) + (∫ x, yv x) + (∫ x, vy x) - (∫ x, u' x) - (∫ x, n' x) := by
      dsimp only [y', u', n']
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add hun hnu]
    _ = _ := by
      have h₁ := integral_add hy' hyv
      have h₂ := integral_add (hy'.add hyv) hvy
      have h₃ := integral_sub ((hy'.add hyv).add hvy) hu'
      have h₄ := integral_sub (((hy'.add hyv).add hvy).sub hu') hn'
      simp only [Pi.add_apply, Pi.sub_apply] at h₂ h₃ h₄ ⊢
      rw [← h₁, ← h₂, ← h₃, ← h₄]

theorem hessian_eq (c : Constants) {a b : TestAux} (ha : compactAux a) (hb : compactAux b) :
    auxiliaryHessian (Energy.action c 0 0) 0 (testAux a) (testAux b) = hilbertForm c a b := by
  rw [hilbertForm_integral]
  exact (vacuum_mixed_hessian c ha hb).2

theorem long_bound (Y : Axis → Test) : ‖vectorGradient Y‖ ≤ ‖longGradient Y‖ :=
  gradient_bound (Submodule.le_topologicalClosure _ ⟨Y, rfl⟩)

private theorem hessian_upper (c : Constants) (a b : TestAux) :
    |hilbertForm c a b| ≤
      ((2*c.gamma + 2) * ‖longitudinalL2‖ ^ 2 + 5 / c.gamma) *
        dirichlet (testAux a) * dirichlet (testAux b) := by
  let d := dirichlet (testAux a)
  let e := dirichlet (testAux b)
  let M := ‖longitudinalL2‖
  have hd : 0 ≤ d := dirichlet_nonneg _
  have he : 0 ≤ e := dirichlet_nonneg _
  have hM : 0 ≤ M := norm_nonneg _
  have hγ := gamma_pos c
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := norm_slots a
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := norm_slots b
  have hL {Y : Axis → Test} {r : ℝ} (h : ‖vectorGradient Y‖ ≤ r) : ‖longGradient Y‖ ≤ M*r :=
    (longitudinalL2.le_opNorm (vectorGradient Y)).trans (mul_le_mul_of_nonneg_left h hM)
  have hpair {u v : TensorL2} {r s : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ s) :
      |⟪u, v⟫_ℝ| ≤ r*s := (abs_real_inner_le_norm u v).trans
        (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))
  have h₁ := mul_le_mul_of_nonneg_left (hpair (hL ha₃) (hL hb₃)) (by positivity : 0 ≤ 2*c.gamma)
  have h₂ := hpair (hL ha₃) (hL hb₄)
  have h₃ := hpair (hL ha₄) (hL hb₃)
  have h₄ := mul_le_mul_of_nonneg_left (hpair ha₁ hb₁) (inv_nonneg.mpr (gamma_pos c).le)
  have h₅ := mul_le_mul_of_nonneg_left (hpair ha₁ hb₂) (by positivity : 0 ≤ 2/c.gamma)
  have h₆ := mul_le_mul_of_nonneg_left (hpair ha₂ hb₁) (by positivity : 0 ≤ 2/c.gamma)
  have hsub (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  unfold hilbertForm
  rw [mul_add]
  calc
    _ ≤ |2*c.gamma*⟪longGradient a.1.2, longGradient b.1.2⟫_ℝ| + |⟪longGradient a.1.2, longGradient b.2.2⟫_ℝ| +
        |⟪longGradient a.2.2, longGradient b.1.2⟫_ℝ| + |c.gamma⁻¹*⟪scalarGradient a.1.1, scalarGradient b.1.1⟫_ℝ| +
        (|(2/c.gamma)*⟪scalarGradient a.1.1, scalarGradient b.2.1⟫_ℝ| +
          |(2/c.gamma)*⟪scalarGradient a.2.1, scalarGradient b.1.1⟫_ℝ|) := by
          refine (hsub _ _).trans (add_le_add ?_ (abs_add_le _ _))
          refine (hsub _ _).trans (add_le_add ?_ le_rfl)
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_nonneg hγ.le,
        abs_of_nonneg (inv_nonneg.mpr hγ.le), abs_of_nonneg (show 0 ≤ 2/c.gamma by positivity)]
      change _ ≤ ((2*c.gamma+2)*M^2+5/c.gamma)*d*e
      simp only [div_eq_mul_inv] at h₅ h₆ ⊢
      dsimp only [d, e]
      nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆]

private def inverseRotation (c : Constants) (a : TestAux) : TestAux :=
  (((-c.gamma/2) • a.2.1, a.2.2),
    (-c.gamma/2) • a.1.1 + (c.gamma/4) • a.2.1, a.1.2 + (-2*c.gamma) • a.2.2)

private theorem compact_smul (t : ℝ) {f : Test} (hf : HasCompactSupport (f : Function3)) :
    HasCompactSupport (↑(t • f) : Function3) :=
  hf.smul_left (f := fun _ : Space3 => t)

private theorem inverseRotation_compact (c : Constants) {a : TestAux} (ha : compactAux a) :
    compactAux (inverseRotation c a) := by
  obtain ⟨hu, hn, hY, hV⟩ := (compactAux_iff a).mp ha
  apply (compactAux_iff _).mpr
  exact ⟨compact_smul _ hn, (compact_smul _ hu).add (compact_smul _ hn),
    hV, fun i => (hY i).add (compact_smul _ (hV i))⟩

private theorem compactAux_smul {a : TestAux} (ha : compactAux a) (t : ℝ) :
    compactAux (t • a) := by
  obtain ⟨hu, hn, hY, hV⟩ := (compactAux_iff a).mp ha
  exact (compactAux_iff _).mpr ⟨compact_smul t hu, compact_smul t hn,
    fun i => compact_smul t (hY i), fun i => compact_smul t (hV i)⟩

private theorem hilbertForm_smul_right (c : Constants) (a b : TestAux) (t : ℝ) :
    hilbertForm c a (t • b) = t * hilbertForm c a b := by
  simp only [hilbertForm, Prod.smul_fst, Prod.smul_snd, map_smul, real_inner_smul_right]
  ring

private theorem dir_smul (a : TestAux) (t : ℝ) :
    dirichlet (testAux (t • a)) = |t| * dirichlet (testAux a) := by
  have h := dir_sq (t • a)
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, norm_smul, Real.norm_eq_abs] at h
  have hs : dirichlet (testAux (t • a)) ^ 2 = (|t| * dirichlet (testAux a)) ^ 2 := by
    rw [h]
    simp only [mul_pow]
    rw [dir_sq a]
    ring
  exact le_antisymm
    (le_of_sq_le_sq hs.le (mul_nonneg (abs_nonneg t) (dirichlet_nonneg _)))
    (le_of_sq_le_sq hs.ge (dirichlet_nonneg _))

private theorem rotation_value (c : Constants) (a : TestAux) :
    hilbertForm c a (inverseRotation c a) =
      ‖scalarGradient a.1.1‖ ^ 2 + ‖scalarGradient a.2.1‖ ^ 2 +
        ‖longGradient a.1.2‖ ^ 2 + ‖longGradient a.2.2‖ ^ 2 := by
  simp only [hilbertForm, inverseRotation, map_add, map_smul, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [(gamma_pos c).ne']
  ring

private theorem rotation_lower (c : Constants) (a : TestAux) :
    dirichlet (testAux a) ^ 2 ≤ hilbertForm c a (inverseRotation c a) := by
  rw [dir_sq, rotation_value]
  have hg (Y : Axis → Test) : ‖vectorGradient Y‖ ^ 2 ≤ ‖longGradient Y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (long_bound Y) 2
  linarith only [hg a.1.2, hg a.2.2]

private def rotationBound (c : Constants) : ℝ := 2 * (1 + 3 * c.gamma)

private theorem rotationBound_pos (c : Constants) : 0 < rotationBound c := by
  have := gamma_pos c
  unfold rotationBound
  positivity

private theorem rotation_upper (c : Constants) (a : TestAux) :
    dirichlet (testAux (inverseRotation c a)) ≤ rotationBound c * dirichlet (testAux a) := by
  let d := dirichlet (testAux a)
  let R := 1 + 3*c.gamma
  have hd : 0 ≤ d := dirichlet_nonneg _
  have hγ := gamma_pos c
  have hγd := mul_nonneg hγ.le hd
  obtain ⟨h₁,h₂,h₃,h₄⟩ := norm_slots a
  have hhalf (u : TensorL2) (hu : ‖u‖ ≤ d) : ‖(-c.gamma/2) • u‖ ≤ c.gamma/2*d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : -c.gamma/2 ≤ 0)]
    convert mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ c.gamma/2) using 1
    ring
  have hquarter (u : TensorL2) (hu : ‖u‖ ≤ d) : ‖(c.gamma/4) • u‖ ≤ c.gamma/4*d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ c.gamma/4)]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have htwice (u : TensorL2) (hu : ‖u‖ ≤ d) : ‖(-2*c.gamma) • u‖ ≤ 2*c.gamma*d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : -2*c.gamma ≤ 0)]
    convert mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*c.gamma) using 1
    ring
  have hu : ‖scalarGradient (inverseRotation c a).1.1‖ ≤ R*d := by
    simp only [inverseRotation, map_smul]
    refine (hhalf _ h₂).trans ?_
    dsimp only [R]
    nlinarith only [hd, hγd]
  have hn : ‖scalarGradient (inverseRotation c a).2.1‖ ≤ R*d := by
    simp only [inverseRotation, map_add, map_smul]
    refine (norm_add_le _ _).trans ((add_le_add (hhalf _ h₁) (hquarter _ h₂)).trans ?_)
    dsimp only [R]
    nlinarith only [hd, hγd]
  have hY : ‖vectorGradient (inverseRotation c a).1.2‖ ≤ R*d := by
    refine h₄.trans ?_
    change d ≤ R*d
    dsimp only [R]
    nlinarith only [hγd]
  have hV : ‖vectorGradient (inverseRotation c a).2.2‖ ≤ R*d := by
    simp only [inverseRotation, map_add, map_smul]
    refine (norm_add_le _ _).trans ((add_le_add h₃ (htwice _ h₄)).trans ?_)
    change d + 2*c.gamma*d ≤ R*d
    dsimp only [R]
    nlinarith only [hγd]
  apply le_of_sq_le_sq _ (mul_nonneg (rotationBound_pos c).le hd)
  rw [dir_sq]
  have H {z : ℝ} (hz : 0 ≤ z) (h : z ≤ R*d) := pow_le_pow_left₀ hz h 2
  have h := add_le_add (add_le_add (add_le_add (H (norm_nonneg _) hu) (H (norm_nonneg _) hn))
    (H (norm_nonneg _) hY)) (H (norm_nonneg _) hV)
  refine h.trans_eq ?_
  change _ = (2*R*d)^2
  ring

private theorem hessian_lower (c : Constants) (a : TestAux) (ha : compactAux a) :
    ∃ b : TestAux, compactAux b ∧ dirichlet (testAux b) ≤ 1 ∧
      dirichlet (testAux a) ≤ rotationBound c * |hilbertForm c a b| := by
  let d := dirichlet (testAux a)
  let R := rotationBound c
  let u := inverseRotation c a
  have hu : compactAux u := inverseRotation_compact c ha
  have hd : 0 ≤ d := dirichlet_nonneg _
  have hR : 0 < R := rotationBound_pos c
  let t := (R*d)⁻¹
  refine ⟨t • u, compactAux_smul hu _, ?_, ?_⟩
  · rw [dir_smul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hR.le hd))]
    have hbound := rotation_upper c a
    have hscaled := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (mul_nonneg hR.le hd))
    change _ ≤ (1 : ℝ)
    refine hscaled.trans ?_
    change (R*d)⁻¹ * (R*d) ≤ (1 : ℝ)
    by_cases hz : R*d = 0
    · simp [hz]
    · rw [inv_mul_cancel₀ hz]
  · rw [hilbertForm_smul_right]
    rcases hd.eq_or_lt with hzero | hpos
    · change d ≤ _
      rw [← hzero]
      exact mul_nonneg hR.le (abs_nonneg _)
    · have hD : 0 < R*d := mul_pos hR hpos
      have h := rotation_lower c a
      have hscale := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
      have he : d⁻¹ * d^2 = d := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      rw [he] at hscale
      refine hscale.trans ?_
      have hident : R * t = d⁻¹ := by
        dsimp only [t]
        rw [mul_inv_rev, ← mul_assoc]
        rw [mul_comm R d⁻¹, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]
      calc
        _ = R * (t * hilbertForm c a u) := by
          change d⁻¹ * hilbertForm c a u = _
          rw [← hident, mul_assoc]
        _ ≤ R * |t * hilbertForm c a u| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hR.le

end Dirichlet

open Dirichlet

/-- The canonical vacuum auxiliary Hessian has a bounded inverse in the Dirichlet test
formulation. -/
theorem vacuum_inverseBound (c : Constants) :
    ∃ C, InverseBound (Energy.action c 0 0) 0 C := by
  let U := (2*c.gamma + 2) * ‖longitudinalL2‖ ^ 2 + 5 / c.gamma
  let R := rotationBound c
  let C := max U R
  have hC : 0 < C := (rotationBound_pos c).trans_le (le_max_right _ _)
  refine ⟨C, hC, fun v hv => ?_⟩
  obtain ⟨a, rfl⟩ := exists_testAux hv
  obtain ⟨b, hb, hb₁, hb₂⟩ := hessian_lower c a hv
  refine ⟨fun w hw => ?_, testAux b, hb, hb₁, ?_⟩
  · obtain ⟨w, rfl⟩ := exists_testAux hw
    change |auxiliaryHessian (Energy.action c 0 0) 0 (testAux a) (testAux w)| ≤ _
    rw [hessian_eq c hv hw]
    exact (hessian_upper c a w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (dirichlet_nonneg _)) (dirichlet_nonneg _))
  · change dirichlet (testAux a) ≤ C * |auxiliaryHessian (Energy.action c 0 0) 0 (testAux a) (testAux b)|
    rw [hessian_eq c hv hb]
    exact hb₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- A mixed Dirichlet perturbation below the vacuum inverse margin preserves
the canonical inverse estimate. -/
theorem vacuum_inverseBound_stable (c : Constants) :
    ∃ C > 0, InverseBound (Energy.action c 0 0) 0 C ∧
      ∀ (F : Aux → ℝ) (a : Aux) (δ : ℝ), 0 ≤ δ → C*δ < 1 →
        DirichletFormClose F (Energy.action c 0 0) a 0 δ →
        InverseBound F a (max (C + δ) (C / (1 - C*δ))) := by
  obtain ⟨C, hC⟩ := vacuum_inverseBound c
  exact ⟨C, hC.1, hC, fun _ _ _ hδ hm h => inverseBound_stable hC hδ hm h⟩

end QG.Scalar.Geometry
