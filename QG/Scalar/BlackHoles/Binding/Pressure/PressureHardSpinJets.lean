import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Spin derivatives with a polynomial cost in the degree of the tensor power. -/

noncomputable section

open QG.Canonical.ReserveFibre
open WithLp Filter Set
open scoped Classical ContDiff Kronecker Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Binding.PressureHardSpinJets

open MovingSpin MovingSpinCover MovingSpinOrthogonality

private theorem reindex_opNorm_le {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    (e : ι ≃ α) (f : κ ≃ β) (A : Matrix ι κ ℂ) :
    ‖Matrix.reindex e f A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (Matrix.reindex e f A)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let u : EuclideanSpace ℂ κ := toLp 2 (fun j => x (f j))
  have hu : ‖u‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp f (fun j => ‖x j‖ ^ 2)
  let B := Matrix.reindex e f A
  change ‖toLp 2 (B *ᵥ ofLp x)‖ ≤ _
  have he (i : ι) : (B *ᵥ ofLp x) (e i) = (A *ᵥ ofLp u) i := by
    unfold Matrix.mulVec dotProduct
    rw [← Equiv.sum_comp f]
    simp [B, u, Matrix.reindex_apply]
  have hOut : ‖toLp 2 (B *ᵥ ofLp x)‖ = ‖toLp 2 (A *ᵥ ofLp u)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Equiv.sum_comp e]
    simp only [he]
  rw [hOut, ← hu]
  exact A.l2_opNorm_mulVec u

private theorem kronOne_norm_le {α β Λ : Type*} [Fintype α] [Fintype β] [Fintype Λ]
    [DecidableEq Λ] (A : Matrix α β ℂ) :
    ‖A ⊗ₖ (1 : Matrix Λ Λ ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (A ⊗ₖ (1 : Matrix Λ Λ ℂ))]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let slice (a : Λ) (j : β) : ℂ := x (j, a)
  let B : Matrix (α × Λ) (β × Λ) ℂ := A ⊗ₖ (1 : Matrix Λ Λ ℂ)
  have he (i : α) (a : Λ) : (B *ᵥ ofLp x) (i, a) = (A *ᵥ slice a) i := by
    simp [B, slice, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  change ‖toLp 2 (B *ᵥ ofLp x)‖ ≤ ‖A‖ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    _ = ∑ a, ‖toLp 2 (A *ᵥ slice a)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, he]
      exact Finset.sum_comm
    _ ≤ ∑ a, (‖A‖ * ‖toLp 2 (slice a)‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro a _
      exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (toLp 2 (slice a))) _
    _ = (‖A‖ * ‖x‖) ^ 2 := by
      simp only [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, slice]
      rw [Finset.sum_comm]

set_option maxHeartbeats 1200000 in
/-- A Euclidean operator-norm bound for the two matrix factors in the
physical tensor word space. -/
theorem kronecker_norm_le {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hB : ‖(1 : Matrix α α ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
    rw [Matrix.one_kronecker, ← Matrix.kronecker_one]
    exact (reindex_opNorm_le (Equiv.prodComm β α) (Equiv.prodComm β α)
      (B ⊗ₖ (1 : Matrix α α ℂ))).trans (kronOne_norm_le B)
  have he : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
  rw [he]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (kronOne_norm_le A) hB (norm_nonneg _) (norm_nonneg _))

private def wordStep (d : ℕ) (A : SpinMatrix) (B : Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ) :
    Matrix (MovingSpin.Word (d+1)) (MovingSpin.Word (d+1)) ℂ :=
  Matrix.reindex (Fin.consEquiv (fun _ : Fin (d+1) => Fin 2))
    (Fin.consEquiv (fun _ : Fin (d+1) => Fin 2)) (A ⊗ₖ B)

private theorem wordStep_apply (d : ℕ) (A : SpinMatrix) (B : Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ)
    (u v : MovingSpin.Word (d+1)) :
    wordStep d A B u v = A (u 0) (v 0) * B (u ∘ Fin.succ) (v ∘ Fin.succ) := rfl

set_option maxHeartbeats 900000 in
private theorem wordStep_norm (d : ℕ) (A : SpinMatrix) (B : Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ) :
    ‖wordStep d A B‖ ≤ ‖A‖ * ‖B‖ :=
  (reindex_opNorm_le (Fin.consEquiv (fun _ : Fin (d+1) => Fin 2))
    (Fin.consEquiv (fun _ : Fin (d+1) => Fin 2)) (A ⊗ₖ B)).trans (kronecker_norm_le A B)

private def wordStepLinear (d : ℕ) :
    SpinMatrix →ₗ[ℝ] Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ →ₗ[ℝ] Matrix (MovingSpin.Word (d+1)) (MovingSpin.Word (d+1)) ℂ :=
  { toFun := fun A => {
      toFun := wordStep d A
      map_add' := fun B C => by ext u v; simp only [wordStep_apply, Matrix.add_apply, mul_add]
      map_smul' := fun r B => by
        ext u v
        simp only [wordStep_apply, Matrix.smul_apply, Algebra.mul_smul_comm, RingHom.id_apply] }
    map_add' := fun A B => by ext C u v; simp [wordStep_apply, add_mul]
    map_smul' := fun r A => by ext B u v; simp [wordStep_apply, mul_assoc] }

private def wordStepCLM (d : ℕ) :
    SpinMatrix →L[ℝ] Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ →L[ℝ] Matrix (MovingSpin.Word (d+1)) (MovingSpin.Word (d+1)) ℂ :=
  LinearMap.mkContinuous₂ (wordStepLinear d) 1 (fun A B => by
    rw [one_mul]
    exact wordStep_norm d A B)

private theorem wordStepCLM_apply (d : ℕ) (A : SpinMatrix) (B : Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ) :
    wordStepCLM d A B = wordStep d A B := rfl

private theorem wordMatrix_succ (d : ℕ) (A : SpinMatrix) :
    wordMatrix (d+1) A = wordStepCLM d A (wordMatrix d A) := by
  ext u v
  simp only [wordStepCLM_apply, wordStep_apply, wordMatrix, Fin.prod_univ_succ, Function.comp_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem wordMatrix_contDiffOn (f : E → SpinMatrix) {s : Set E}
    (h : ContDiffOn ℝ ∞ f s) (d : ℕ) :
    ContDiffOn ℝ ∞ (fun y => wordMatrix d (f y)) s := by
  induction d with
  | zero =>
      have he (A : SpinMatrix) : wordMatrix 0 A = (1 : Matrix (MovingSpin.Word 0) (MovingSpin.Word 0) ℂ) := by
        ext i j; simp [wordMatrix, Matrix.one_apply, Subsingleton.elim i j]
      simp_rw [he]
      exact contDiffOn_const
  | succ d ih =>
      simp_rw [wordMatrix_succ]
      exact (wordStepCLM d).isBoundedBilinearMap.contDiff.comp_contDiffOn (h.prodMk ih)

/-- If the native two-by-two operator jets are bounded by `B^n`
and the value has norm at most one, the normalized Euclidean tensor
word jets cost at most `(d * B)^n`. No dimension of the word space
appears in this bound. -/
theorem wordMatrix_derivative_bound (f : E → SpinMatrix) {s : Set E} (hs : IsOpen s)
    (h : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s)
    {B : ℝ} (hB : 0 ≤ B) (d n : ℕ) (hJets : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ B ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => wordMatrix d (f y)) x‖ ≤ ((d : ℝ) * B) ^ n := by
  induction d generalizing n with
  | zero =>
      have he (A : SpinMatrix) : wordMatrix 0 A = (1 : Matrix (MovingSpin.Word 0) (MovingSpin.Word 0) ℂ) := by
        ext i j; simp [wordMatrix, Matrix.one_apply, Subsingleton.elim i j]
      simp_rw [he, Nat.cast_zero, zero_mul]
      rcases n with _ | n
      · simp
      · simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
  | succ d ih =>
      simp_rw [wordMatrix_succ]
      have hN : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
      have hOp : ‖wordStepCLM d‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro A
        rw [one_mul]
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        intro C
        exact wordStep_norm d A C
      have hLeibniz := (wordStepCLM d).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one h
        (wordMatrix_contDiffOn f h d) hs.uniqueDiffOn hx hN hOp
      simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at hLeibniz
      refine hLeibniz.trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B ^ i * ((d : ℝ)*B) ^ (n-i) := by
          gcongr with i hi
          · exact hJets i (by simpa using hi)
          · exact ih (n-i) (fun j hj => hJets j (hj.trans (Nat.sub_le _ _)))
        _ = _ := by
          rw [show (↑(d+1) : ℝ) * B = B + (d : ℝ)*B by push_cast; ring, add_pow]
          apply Finset.sum_congr rfl
          intro i hi
          ring


open private magneticBasis_gram from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpin

private theorem magneticBasis_norm (d : ℕ) : ‖magneticBasis d‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (magneticBasis d)
  rw [magneticBasis_gram, norm_one] at h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [pow_two, ← h, one_pow])

private def compressLinear (d : ℕ) : Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ →ₗ[ℝ] Matrix (Weight d) (Weight d) ℂ where
  toFun A := (magneticBasis d).conjTranspose * (A * magneticBasis d)
  map_add' A B := by rw [Matrix.add_mul, Matrix.mul_add]
  map_smul' r A := by rw [Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]

private def compressCLM (d : ℕ) : Matrix (MovingSpin.Word d) (MovingSpin.Word d) ℂ →L[ℝ] Matrix (Weight d) (Weight d) ℂ :=
  (compressLinear d).mkContinuous 1 fun A => by
    rw [one_mul]
    change ‖(magneticBasis d).conjTranspose * (A * magneticBasis d)‖ ≤ ‖A‖
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    refine (mul_le_of_le_one_left (norm_nonneg _) (magneticBasis_norm d)).trans ?_
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (magneticBasis_norm d))

/-- The same fixed-order estimate holds in the actual normalized magnetic
basis. For the physical spin-`J` matrix take `d = 2J`. -/
theorem symmetricPower_derivative_bound (f : E → SpinMatrix) {s : Set E} (hs : IsOpen s)
    (h : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s)
    {B : ℝ} (hB : 0 ≤ B) (d n : ℕ) (hJets : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ B ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => symmetricPower d (f y)) x‖ ≤ ((d : ℝ) * B) ^ n := by
  change ‖iteratedFDeriv ℝ n ((compressCLM d) ∘ fun y => wordMatrix d (f y)) x‖ ≤ _
  have hN : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hOp : ‖compressCLM d‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((compressCLM d).norm_iteratedFDeriv_comp_left
    ((wordMatrix_contDiffOn f h d).contDiffAt (hs.mem_nhds hx)) hN).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hOp).trans (wordMatrix_derivative_bound f hs h hx hB d n hJets))

open private quaternionMatrix rotationMatrix spinForm spinLength lengthSq from
  QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover

/-- The squared real coordinate of a quaternion lift, in the trace chart. -/
def traceCoordinate (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 + R 0 0 + R 1 1 + R 2 2) / 4

/-- The ambient spin lift on the positive trace chart around the identity. -/
def traceLift (R : Matrix (Fin 3) (Fin 3) ℝ) : SpinMatrix :=
  let a := Real.sqrt (traceCoordinate R)
  quaternionMatrix a ((R 0 1 - R 1 0) / (4 * a))
    ((R 2 0 - R 0 2) / (4 * a)) ((R 1 2 - R 2 1) / (4 * a))

private theorem traceCoordinate_cover (g : SU2) :
    traceCoordinate (cover g).val = (g.val 0 0).re ^ 2 := by
  have h := spinLength g
  dsimp only [lengthSq] at h
  change traceCoordinate (rotationMatrix _ _ _ _) = _
  simp [traceCoordinate, rotationMatrix]
  linarith

private theorem traceLift_cover_sign (g : SU2) (h : 0 < traceCoordinate (cover g).val) :
    traceLift (cover g).val = g.val ∨ traceLift (cover g).val = -g.val := by
  rw [traceCoordinate_cover] at h
  let a := (g.val 0 0).re
  let b := (g.val 0 0).im
  let c := (g.val 0 1).re
  let d := (g.val 0 1).im
  have ha : a ≠ 0 := by
    intro hz
    simp [show (g.val 0 0).re = 0 from hz] at h
  have hs : Real.sqrt (traceCoordinate (cover g).val) = |a| := by
    rw [traceCoordinate_cover, Real.sqrt_sq_eq_abs]
  have hb : (rotationMatrix a b c d) 0 1 - (rotationMatrix a b c d) 1 0 = 4 * a * b := by
    simp [rotationMatrix]
    ring
  have hc : (rotationMatrix a b c d) 2 0 - (rotationMatrix a b c d) 0 2 = 4 * a * c := by
    simp [rotationMatrix]
    ring
  have hd : (rotationMatrix a b c d) 1 2 - (rotationMatrix a b c d) 2 1 = 4 * a * d := by
    simp [rotationMatrix]
    ring
  have hLift : traceLift (cover g).val = quaternionMatrix |a|
      (4 * a * b / (4 * |a|)) (4 * a * c / (4 * |a|)) (4 * a * d / (4 * |a|)) := by
    unfold traceLift
    dsimp only
    rw [hs]
    change quaternionMatrix |a| (((rotationMatrix a b c d) 0 1 -
      (rotationMatrix a b c d) 1 0) / (4 * |a|))
      (((rotationMatrix a b c d) 2 0 - (rotationMatrix a b c d) 0 2) / (4 * |a|))
      (((rotationMatrix a b c d) 1 2 - (rotationMatrix a b c d) 2 1) / (4 * |a|)) = _
    rw [hb, hc, hd]
  rw [hLift]
  rcases ha.lt_or_gt with han | hap
  · right
    rw [abs_of_neg han]
    have he (u : ℝ) : 4 * a * u / (4 * -a) = -u := by
      apply (div_eq_iff (mul_ne_zero (by norm_num) (neg_ne_zero.mpr ha))).mpr
      ring
    rw [he, he, he]
    calc
      _ = -quaternionMatrix a b c d := by
        ext i j
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionMatrix]
      _ = -g.val := congrArg Neg.neg (spinForm g).symm
  · left
    rw [abs_of_pos hap]
    have he (u : ℝ) : 4 * a * u / (4 * a) = u := by
      apply (div_eq_iff (by positivity)).mpr
      ring
    rw [he, he, he]
    exact (spinForm g).symm

/-- The trace-chart lift gives exactly the descended integer-spin matrix. -/
theorem descended_traceLift (R : VacancySO3) (h : 0 < traceCoordinate R.val) (J : ℕ) :
    descended J R = symmetricPower (2 * J) (traceLift R.val) := by
  obtain ⟨g, rfl⟩ := cover_surjective R
  rw [descended_cover]
  change symmetricPower (2 * J) g.val = _
  rcases traceLift_cover_sign g h with he | he
  · rw [he]
  · rw [he, symmetricPower_even_neg]

/-- The native trace-chart lift has unit operator norm on the proper rotation group. -/
theorem traceLift_norm_le (R : VacancySO3) (h : 0 < traceCoordinate R.val) :
    ‖traceLift R.val‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := cover_surjective R
  have hNorm : ‖g.val‖ ≤ 1 := by
    have hSq := Matrix.l2_opNorm_conjTranspose_mul_self g.val
    have hg : g.val.conjTranspose * g.val = 1 := Matrix.mem_unitaryGroup_iff'.mp g.property.1
    rw [hg, norm_one] at hSq
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [pow_two, ← hSq, one_pow])
  rcases traceLift_cover_sign g h with he | he
  · simpa [he] using hNorm
  · simpa [he] using hNorm

private theorem spinMatrix_contDiffOn {s : Set E} {A : E → SpinMatrix}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s) : ContDiffOn ℝ ∞ A s := by
  have hsum : A = fun x => ∑ i : Fin 2, ∑ j : Fin 2, A x i j • Matrix.single i j (1 : ℂ) := by
    funext x
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsum]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (h i j).smul contDiffOn_const

theorem traceLift_contDiffOn {s : Set E} {R : E → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => R x i j) s)
    (ht : ∀ x ∈ s, 0 < traceCoordinate (R x)) :
    ContDiffOn ℝ ∞ (fun x => traceLift (R x)) s := by
  have ht' : ContDiffOn ℝ ∞ (fun x => traceCoordinate (R x)) s := by
    unfold traceCoordinate
    exact (((contDiffOn_const.add (h 0 0)).add (h 1 1)).add (h 2 2)).div_const 4
  have ha := ht'.sqrt (fun x hx => (ht x hx).ne')
  have hden : ContDiffOn ℝ ∞ (fun x => 4 * Real.sqrt (traceCoordinate (R x))) s :=
    contDiffOn_const.mul ha
  have hn (x : E) (hx : x ∈ s) : 4 * Real.sqrt (traceCoordinate (R x)) ≠ 0 :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (ht x hx))).ne'
  have hb := ((h 0 1).sub (h 1 0)).div hden hn
  have hc := ((h 2 0).sub (h 0 2)).div hden hn
  have hd := ((h 1 2).sub (h 2 1)).div hden hn
  have hComplex {u v : E → ℝ} (hu : ContDiffOn ℝ ∞ u s) (hv : ContDiffOn ℝ ∞ v s) :
      ContDiffOn ℝ ∞ (fun x => (⟨u x, v x⟩ : ℂ)) s := by
    have he : (fun x => (⟨u x, v x⟩ : ℂ)) =
        (fun x => (u x : ℂ) + (v x : ℂ) * Complex.I) := by
      funext x
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [he]
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hu).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn hv).mul contDiffOn_const)
  apply spinMatrix_contDiffOn
  intro i j
  fin_cases i <;> fin_cases j
  · exact hComplex ha hb
  · exact hComplex hc hd
  · exact hComplex hc.neg hd
  · exact hComplex ha hb.neg

/-- On an open positive-trace chart the physical spin jets have polynomial
cost in the carried spin in the Euclidean operator norm. -/
theorem descended_derivative_bound {s : Set E} (hs : IsOpen s) (R : E → VacancySO3)
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => (R x).val i j) s)
    (ht : ∀ x ∈ s, 0 < traceCoordinate (R x).val) {x : E} (hx : x ∈ s)
    {B : ℝ} (hB : 0 ≤ B) (J n : ℕ)
    (hJets : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => traceLift (R y).val) x‖ ≤ B ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => descended J (R y)) x‖ ≤ ((2 * J : ℕ) * B) ^ n := by
  have he : EqOn (fun y => descended J (R y))
      (fun y => symmetricPower (2 * J) (traceLift (R y).val)) s :=
    fun y hy => descended_traceLift (R y) (ht y hy) J
  rw [← iteratedFDerivWithin_of_isOpen n hs hx, iteratedFDerivWithin_congr he hx n,
    iteratedFDerivWithin_of_isOpen n hs hx]
  exact symmetricPower_derivative_bound _ hs (traceLift_contDiffOn h ht) hx hB (2 * J) n hJets

end QG.Scalar.Binding.PressureHardSpinJets
