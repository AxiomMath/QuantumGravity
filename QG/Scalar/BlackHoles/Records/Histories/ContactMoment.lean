import Mathlib.Analysis.Matrix.PosDef
import QG.Scalar.BlackHoles.Records.Histories.PlateMoment
import QG.Scalar.BlackHoles.Records.Histories.StepMoment

/-! Hilbert–Schmidt variance for a single canonical vacuum-input contact. -/

noncomputable section
open scoped Classical ComplexConjugate Matrix Kronecker Matrix.Norms.Frobenius

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

/-- Rectangular vacuum-input contact, including the canonical emitted phase. -/
def vacuumContactMatrix (t : Schedule F d R s₀) (u : t.Port) (z : Draw t) (s k : ℕ) :
    Matrix (Fin (D d R (s - k * t.freq u))) (Fin (D d R s)) ℂ :=
  Matrix.of fun b r => if b.val = r.val then Driven.phase t u z k * contact t u s r.val 0 k else 0

/-- The vacuum-contact Gram weights in the ordered incoming level basis. -/
def vacuumContactWeight (t : Schedule F d R s₀) (u : t.Port) (s k : ℕ)
    (r : Fin (D d R s)) : ℝ :=
  ‖contact t u s r.val 0 k‖ ^ 2

private theorem contactPhase_mul_conj (t : Schedule F d R s₀) (u : t.Port)
    (z : Draw t) (k : ℕ) : Driven.phase t u z k * conj (Driven.phase t u z k) = 1 := by
  unfold Driven.phase cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]

/-- Every incoming label has the stated Gram weight, including labels that have
zero amplitude because they lie outside the output level. -/
theorem vacuumContactMatrix_gram (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    {s : ℕ} (hs : s ≤ s₀) (k : ℕ) :
    (vacuumContactMatrix t u z s k)ᴴ * vacuumContactMatrix t u z s k =
      Matrix.diagonal (fun r => (vacuumContactWeight t u s k r : ℂ)) := by
  ext r q
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases h : r = q
  · subst q
    rw [ite_eq_left rfl]
    by_cases hr : r.val < D d R (s - k * t.freq u)
    · let b : Fin (D d R (s - k * t.freq u)) := ⟨r.val, hr⟩
      rw [Finset.sum_eq_single b]
      · simp only [Matrix.conjTranspose_apply, vacuumContactMatrix, Matrix.of_apply, b, eq_self,
          ite_true]
        let P := Driven.phase t u z k
        let c := contact t u s r.val 0 k
        change conj (P * c) * (P * c) = (‖c‖ ^ 2 : ℝ)
        rw [map_mul]
        calc
          _ = (P * conj P) * (c * conj c) := by ring
          _ = _ := by
            rw [contactPhase_mul_conj t u z k, one_mul, Complex.mul_conj', Complex.ofReal_pow]
      · intro y _ hy
        have hne : y.val ≠ r.val := fun he => hy (Fin.ext he)
        simp [vacuumContactMatrix, hne]
      · simp
    · have hc : contact t u s r.val 0 k = 0 := by
        by_contra hne
        exact hr (vacuumColumn_support t u hs r.isLt hne).2
      simp [vacuumContactMatrix, vacuumContactWeight, hc]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.val = r.val
    · have hc : b.val ≠ q.val := fun he => h (Fin.ext (hb.symm.trans he))
      simp [vacuumContactMatrix, hc]
    · simp [vacuumContactMatrix, hb]

/-- The vacuum-contact Gram diagonal is a positive contraction. -/
theorem vacuumContactWeight_mem_Icc (t : Schedule F d R s₀) (u : t.Port) (hR : 0 < R)
    {s : ℕ} (hs : s ≤ s₀) (k : ℕ) (r : Fin (D d R s)) :
    vacuumContactWeight t u s k r ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : 0 ≤ vacuumContactWeight t u s k r := sq_nonneg _
  refine ⟨hnonneg, ?_⟩
  by_cases hk : k < s₀ + 1
  · rw [← vacuumColumn_sum t u hR hs r.val]
    exact Finset.single_le_sum (fun b _ => sq_nonneg ‖contact t u s r.val 0 b.val‖)
      (Finset.mem_univ (⟨k, hk⟩ : Fin (s₀ + 1)))
  · have hj : 1 ≤ t.freq u := (t.whole.1 (Set.mem_univ (t.index u))).2.1
    have hc : contact t u s r.val 0 k = 0 := by
      by_contra hne
      have hks := (Nat.le_mul_of_pos_right k hj).trans (vacuumColumn_support t u hs r.isLt hne).1
      omega
    simp [vacuumContactWeight, hc]

theorem vacuumContactWeight_mean (t : Schedule F d R s₀) (u : t.Port) (hR : 0 < R)
    {s : ℕ} (hs : s ≤ s₀) (k : ℕ) :
    plateMean (vacuumContactWeight t u s k) = contactLaw t u s k := by
  rw [contactLaw_eq_average t u hR.ne' hs k, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem plateVariance_le_mean_div {n : ℕ} [NeZero n] (g : Fin n → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    plateVariance (plateCentered g) ≤ plateMean g / n := by
  let p := plateMean g
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hp : (∑ i, g i) = (n : ℝ) * p := by
    change (∑ i, g i) = (n : ℝ) * ((∑ i, g i) / n)
    field_simp
  have hcenter : (∑ i, plateCentered g i ^ 2) = ∑ i, (g i ^ 2 - 2 * p * g i + p ^ 2) := by
    exact Finset.sum_congr rfl fun i _ => by change (g i - p) ^ 2 = _; ring
  have hs : (∑ i, g i ^ 2) ≤ ∑ i, g i := by
    exact Finset.sum_le_sum fun i _ => by
      simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left (hg i).2 (hg i).1
  have hsum : (∑ i, plateCentered g i ^ 2) ≤ ∑ i, g i := by
    rw [hcenter, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnonneg : 0 ≤ (n : ℝ) * p ^ 2 := by positivity
    linarith [hs.trans_eq hp]
  unfold plateVariance
  calc
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i, g i := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by rw [hp]; change _ = p / n; field_simp

/-- The variance parameter for the actual contact is at most its law divided by
the incoming dimension. -/
theorem vacuumContactWeight_variance (t : Schedule F d R s₀) (u : t.Port) (hR : 0 < R)
    {s : ℕ} (hs : s ≤ s₀) (k : ℕ) :
    plateVariance (plateCentered (vacuumContactWeight t u s k)) ≤
      contactLaw t u s k / (D d R s : ℝ) := by
  let _ : NeZero (D d R s) := ⟨(dim_pos d R s).ne'⟩
  rw [← vacuumContactWeight_mean t u hR hs k]
  exact plateVariance_le_mean_div _ (vacuumContactWeight_mem_Icc t u hR hs k)

private theorem contactVariance_nonneg {n : ℕ} (g : Fin n → ℝ) : 0 ≤ plateVariance g := by
  unfold plateVariance
  positivity

private theorem contactCorrection_abs_le {n : ℕ} [NeZero n] (g : Fin n → ℝ) (z : ℤ) :
    |plateCovarianceCorrection g z| ≤ plateVariance g := by
  let ν := plateVariance g
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn₁ : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hν : 0 ≤ ν := contactVariance_nonneg g
  have hco : ‖plateFourierCoeff g z‖ ≤ (n : ℝ)⁻¹ * ∑ r, |g r| := by
    let a (r : Fin n) := 2 * Real.pi * ((((r.val : ℤ) + 1) * z : ℤ) : ℝ) / n
    change ‖(n : ℂ)⁻¹ * ∑ r, (g r : ℂ) * cis (a r)‖ ≤ _
    have hr (r : Fin n) : ‖((g r : ℂ) * cis (a r))‖ = |g r| := by
      simp [cis, Complex.norm_exp, Complex.mul_re]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [hr] using norm_sum_le (Finset.univ : Finset (Fin n))
      (fun r => (g r : ℂ) * cis (a r))
  have hsum : (∑ r, |g r|) ^ 2 ≤ (n : ℝ) * ∑ r, g r ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun r => |g r|)
  have hsq : ‖plateFourierCoeff g z‖ ^ 2 ≤ (n : ℝ) * ν := by
    calc
      _ ≤ ((n : ℝ)⁻¹ * ∑ r, |g r|) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hco
      _ ≤ _ := by
        rw [mul_pow]
        change _ ≤ (n : ℝ) * ((n : ℝ)⁻¹ ^ 2 * ∑ r, g r ^ 2)
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  unfold plateCovarianceCorrection
  split_ifs
  · simpa only [abs_zero] using hν
  · rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have hνn := mul_le_mul_of_nonneg_right hn₁ hν
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ‖plateFourierCoeff g z‖],
      by nlinarith⟩

private theorem contactFrobenius_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℂ) :
    ‖X‖ ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

private theorem contactObservable_hermitian {n : ℕ} (g : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    conj (plateObservable g U j i) = plateObservable g U i j := by
  have hg : star (fun r : Fin n => (g r : ℂ)) = fun r => (g r : ℂ) := by
    funext r
    exact Complex.conj_ofReal (g r)
  have h : (plateObservable g U)ᴴ = plateObservable g U := by
    simp only [plateObservable, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc, hg]
  exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) h

private theorem contactSum_traceDiagonal {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, if j = i ∧ k = l then f i j k l else 0) =
      ∑ i, ∑ k, f i i k k := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [eq_self, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · exact fun j _ hj => Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun l _ => ite_eq_right (fun he => hj he.1)
  · simp

private theorem contactSum_traceReversed {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, if j = l ∧ i = k then f i j k l else 0) =
      ∑ i, ∑ j, f i j i j := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [eq_self, and_true, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · exact fun k _ hk => Finset.sum_eq_zero fun l _ => ite_eq_right (fun he => hk he.2.symm)
  · simp

private theorem contactCenteredTrace_average {α : Type*} [Fintype α] {n : ℕ} [NeZero n]
    (U : α → Matrix (Fin n) (Fin n) ℂ) (hU : uniformTwoCopyMoment U = fourierPairKernel n ^ 3)
    (g : Fin n → ℝ) (hg : ∑ r, g r = 0) (X : Matrix (Fin n) (Fin n) ℂ) :
    (uniformAverage (fun a => (‖Matrix.trace (X * plateObservable g (U a))‖ ^ 2 : ℝ))).re ≤
      2 * plateVariance g * ‖X‖ ^ 2 := by
  let K (a : α) := plateObservable g (U a)
  let ν := plateVariance g
  let e (i j : Fin n) := plateCovarianceCorrection g ((i.val : ℤ) - j.val)
  have hexpand (a : α) :
      ((‖Matrix.trace (X * K a)‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, ∑ k, ∑ l, (X i j * conj (X k l)) * (K a j i * K a k l) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    change X i j * K a j i * (conj (X k l) * conj (plateObservable g (U a) l k)) = _
    rw [contactObservable_hermitian]
    ring
  have hcov (i j k l : Fin n) :
      uniformAverage (fun a => K a j i * K a k l) =
        (if j = i ∧ k = l then -(ν : ℂ) / n else 0) +
          (if j = l ∧ i = k then (ν : ℂ) + (e i j : ℂ) else 0) :=
    plateObservable_covariance_of_twoCopyMoment U hU g hg j i k l
  change (uniformAverage (fun a => (‖Matrix.trace (X * K a)‖ ^ 2 : ℝ))).re ≤ _
  simp_rw [hexpand, stepAverage_sum, stepAverage_mul_left, hcov, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib]
  rw [contactSum_traceDiagonal, contactSum_traceReversed]
  have hdiag :
      (∑ i, ∑ k, (X i i * conj (X k k)) * (-(ν : ℂ) / n)) =
        (-(ν : ℂ) / n) * (Matrix.trace X * conj (Matrix.trace X)) := by
    simp only [Matrix.trace, Matrix.diag, map_sum]
    rw [Fintype.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hdiag]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    ← Complex.ofReal_div, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re,
    Complex.re_sum, contactFrobenius_sq X]
  have hdiag_le : (-ν / (n : ℝ)) * ‖Matrix.trace X‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (contactVariance_nonneg g))
      (Nat.cast_nonneg _)) (sq_nonneg _)
  have hsum :
      (∑ i, ∑ j, ‖X i j‖ ^ 2 * (ν + e i j)) ≤ 2 * ν * ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (2 * ν)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith [(le_abs_self (e i j)).trans (contactCorrection_abs_le g _)]
  linarith

private theorem contactObservable_center {n : ℕ} (g : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    plateObservable g U = plateObservable (plateCentered g) U + (plateMean g : ℂ) • 1 := by
  have hunit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hd : Matrix.diagonal (fun r => (g r : ℂ)) =
      Matrix.diagonal (fun r => (plateCentered g r : ℂ)) + (plateMean g : ℂ) • 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [plateCentered, plateMean]
    · simp [h]
  rw [plateObservable, hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, hunit]
  rfl

private theorem contactTrace_center {n : ℕ} {κ : Type*} [Fintype κ]
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (g : Fin n → ℝ) (J : Matrix κ (Fin n) ℂ) (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (J * U * X * (J * U)ᴴ) - (plateMean g : ℂ) * Matrix.trace X =
      Matrix.trace (X * plateObservable (plateCentered g) U) := by
  have hgram : (J * U)ᴴ * (J * U) = plateObservable g U := by
    simp only [plateObservable, Matrix.conjTranspose_mul, ← hJ, Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle (J * U), Matrix.trace_mul_comm ((J * U)ᴴ * (J * U)),
    hgram, contactObservable_center g U hU, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, add_sub_cancel_right]

private theorem contactAvg_real_mono {α : Type*} [Fintype α] {f h : α → ℝ} (hle : ∀ a, f a ≤ h a) :
    (uniformAverage (fun a => (f a : ℂ))).re ≤ (uniformAverage (fun a => (h a : ℂ))).re := by
  simp only [uniformAverage, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hle a) (by positivity)

private theorem mixer_centered_trace_bound {κ : Type*} [Fintype κ]
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t) {s : ℕ} (hs₀ : s ≤ s₀)
    (g : Fin (D d R s) → ℝ) (J : Matrix κ (Fin (D d R s)) ℂ)
    (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) :
    let U (a : Fin 3 → Fin 4 → Fin t.modulus) := mixer t u (Function.update z u (a, (z u).2)) s
    (uniformAverage (fun a =>
      (‖Matrix.trace (J * U a * X * (J * U a)ᴴ) - (plateMean g : ℂ) * Matrix.trace X‖ ^ 2 : ℝ))).re ≤
      2 * plateVariance (plateCentered g) * ‖X‖ ^ 2 := by
  dsimp only
  simp_rw [contactTrace_center _ (mixer_unitary t u _ s) g J hJ X]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : Subsingleton (Fin (D d R 0)) := by rw [zeroLevel]; infer_instance
    have hg : plateCentered g = 0 := by
      funext i
      have hsum : (∑ r, g r) = g i := by
        rw [Finset.sum_eq_single i]
        · exact fun b _ hb => (hb (Subsingleton.elim b i)).elim
        · simp
      simp [plateCentered, hsum, zeroLevel]
    simp [hg, plateObservable, uniformAverage, plateVariance]
  · let _ : NeZero (D d R s) := ⟨(dim_pos d R s).ne'⟩
    exact contactCenteredTrace_average _ (mixer_twoCopyMoment_at_port t hR u z hs hs₀)
      _ (sum_plateCentered g) X

/-- The rectangular contact followed on its input side by the mixer gives the
canonical step on every output label. -/
theorem vacuumContactMatrix_step (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port)
    (z : Draw t) (s k : ℕ) (v : ℕ → ℂ) (b : Fin (D d R (s - k * t.freq u))) :
    ((vacuumContactMatrix t u z s k * mixer t u z s) *ᵥ
      (fun r : Fin (D d R s) => v r.val)) b = stepVector t u z s k v b.val := by
  let r : Fin (D d R s) :=
    ⟨b.val, b.isLt.trans_le (dimension_mono d hR (Nat.sub_le s (k * t.freq u)))⟩
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_eq_single r]
  · change _ = stepVector t u z s k v r.val
    rw [stepVector_fin t u z s k v r]
    simp only [vacuumContactMatrix, Matrix.of_apply, r, eq_self, ite_true]
    rfl
  · intro q _ hq
    have hne : b.val ≠ q.val := fun he => hq (Fin.ext he.symm)
    simp [vacuumContactMatrix, hne]
  · simp

theorem vacuumContactMatrix_update (t : Schedule F d R s₀) (u : t.Port) (z : Draw t)
    (a : Fin 3 → Fin 4 → Fin t.modulus) (s k : ℕ) :
    vacuumContactMatrix t u (Function.update z u (a, (z u).2)) s k =
      vacuumContactMatrix t u z s k := by
  simp only [vacuumContactMatrix, Driven.phase, Function.update_self]

private theorem contactRankOne_trace {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    Matrix.trace (Matrix.vecMulVec v (fun i => conj (v i))) =
      ∑ i, (‖v i‖ ^ 2 : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Complex.mul_conj',
    Complex.ofReal_sum, Complex.ofReal_pow]

private theorem contactRankOne_frobenius {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖Matrix.vecMulVec v (fun i => conj (v i))‖ ^ 2 =
      (Matrix.trace (Matrix.vecMulVec v (fun i => conj (v i)))).re ^ 2 := by
  rw [contactFrobenius_sq, contactRankOne_trace]
  simp only [Matrix.vecMulVec_apply, norm_mul, Complex.norm_conj, Complex.ofReal_re]
  rw [pow_two (∑ i, ‖v i‖ ^ 2), Fintype.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matrix_rankOne_conjugation {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℂ) (v : ι → ℂ) :
    A * Matrix.vecMulVec v (fun i => conj (v i)) * Aᴴ =
      Matrix.vecMulVec (A *ᵥ v) (fun i => conj ((A *ᵥ v) i)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext i
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem stepVector_trace_child (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port)
    (z : Draw t) (s k : ℕ) (v : ℕ → ℂ) :
    let A : Matrix (Fin (D d R (s - k * t.freq u))) (Fin (D d R s)) ℂ :=
      vacuumContactMatrix t u z s k * mixer t u z s
    let X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ :=
      Matrix.vecMulVec (fun r => v r.val) (fun r => conj (v r.val))
    Matrix.trace (A * X * Aᴴ) =
      levelPair d R (s - k * t.freq u) (stepVector t u z s k v) (stepVector t u z s k v) := by
  dsimp only
  rw [matrix_rankOne_conjugation, levelPair, ← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, vacuumContactMatrix_step t hR]

/-- The variance of the squared norm of the actual step for an arbitrary
incoming vector. The uniform average replaces only the chirps at this port. -/
theorem stepVector_probability_variance_unnormalized (t : Schedule F d R s₀) (hR : 0 < R)
    (u : t.Port) (z : Draw t) {s : ℕ} (hs₀ : s ≤ s₀) (k : ℕ) (v : ℕ → ℂ) :
    (uniformAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      let y := stepVector t u (Function.update z u (a, (z u).2)) s k v
      (((levelPair d R (s - k * t.freq u) y y).re -
        contactLaw t u s k * (levelPair d R s v v).re) ^ 2 : ℝ))).re ≤
      (levelPair d R s v v).re ^ 2 * (2 * contactLaw t u s k / (D d R s : ℝ)) := by
  let X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ :=
    Matrix.vecMulVec (fun r => v r.val) (fun r => conj (v r.val))
  let m := (levelPair d R s v v).re
  have ht : Matrix.trace X = levelPair d R s v v := by
    rw [levelPair, ← Fin.sum_univ_eq_sum_range]
    rfl
  have hm : Matrix.trace X = (m : ℂ) := by
    change Matrix.trace X = ((levelPair d R s v v).re : ℂ)
    rw [← ht, contactRankOne_trace, Complex.ofReal_re]
  have hnorm : ‖X‖ ^ 2 = m ^ 2 := by
    rw [contactRankOne_frobenius, ht]
  let g := vacuumContactWeight t u s k
  let J := vacuumContactMatrix t u z s k
  let p := contactLaw t u s k
  let U (a : Fin 3 → Fin 4 → Fin t.modulus) := mixer t u (Function.update z u (a, (z u).2)) s
  have h := mixer_centered_trace_bound t hR u z hs₀ g J (vacuumContactMatrix_gram t u z hs₀ k) X
  change (uniformAverage (fun a =>
      (‖Matrix.trace (J * U a * X * (J * U a)ᴴ) - (plateMean g : ℂ) * Matrix.trace X‖ ^ 2 : ℝ))).re ≤
      2 * plateVariance (plateCentered g) * ‖X‖ ^ 2 at h
  rw [hm, ← Complex.ofReal_mul, vacuumContactWeight_mean t u hR hs₀ k, hnorm] at h
  refine (contactAvg_real_mono (h := fun a =>
    ‖Matrix.trace (J * U a * X * (J * U a)ᴴ) - (p * m : ℝ)‖ ^ 2) ?_).trans (h.trans ?_)
  · intro a
    let za := Function.update z u (a, (z u).2)
    have htr := stepVector_trace_child t hR u za s k v
    dsimp only at htr
    rw [vacuumContactMatrix_update] at htr
    change _ ≤ ‖Matrix.trace
      ((vacuumContactMatrix t u z s k * mixer t u za s) * X *
        (vacuumContactMatrix t u z s k * mixer t u za s)ᴴ) - (p * m : ℝ)‖ ^ 2
    rw [htr]
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (levelPair d R (s - k * t.freq u) (stepVector t u za s k v) (stepVector t u za s k v) -
          (p * m : ℝ)))
  · rw [mul_comm (m ^ 2), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vacuumContactWeight_variance t u hR hs₀ k) (by norm_num))
      (sq_nonneg _)

/-- The probability variance bound for a unit incoming vector. -/
theorem stepVector_probability_variance (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port)
    (z : Draw t) {s : ℕ} (hs₀ : s ≤ s₀) (k : ℕ) (v : ℕ → ℂ)
    (hv : levelPair d R s v v = 1) :
    (uniformAverage (fun a : Fin 3 → Fin 4 → Fin t.modulus =>
      let y := stepVector t u (Function.update z u (a, (z u).2)) s k v
      (((levelPair d R (s - k * t.freq u) y y).re - contactLaw t u s k) ^ 2 : ℝ))).re ≤
      2 * contactLaw t u s k / (D d R s : ℝ) := by
  simpa only [hv, Complex.one_re, mul_one, one_pow, one_mul] using
    stepVector_probability_variance_unnormalized t hR u z hs₀ k v

private def contactIdleBlock {ι κ β : Type*}
    (X : Matrix (ι × β) (κ × β) ℂ) (r s : β) : Matrix ι κ ℂ :=
  Matrix.of fun i j => X (i, r) (j, s)

private theorem contactIdleBlock_child {ι κ β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (A : Matrix κ ι ℂ) (X : Matrix (ι × β) (ι × β) ℂ) (r s : β) :
    contactIdleBlock ((A ⊗ₖ (1 : Matrix β β ℂ)) * X * (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) r s =
      A * contactIdleBlock X r s * Aᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.mul_assoc]
  ext i j
  simp only [contactIdleBlock, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, zero_mul, mul_zero,
    mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem contactFrobenius_blocks {ι κ β : Type*} [Fintype ι] [Fintype κ] [Fintype β]
    (X : Matrix (ι × β) (κ × β) ℂ) :
    ‖X‖ ^ 2 = ∑ r, ∑ s, ‖contactIdleBlock X r s‖ ^ 2 := by
  rw [contactFrobenius_sq, Fintype.sum_prod_type_right]
  simp_rw [Fintype.sum_prod_type_right, contactFrobenius_sq, contactIdleBlock, Matrix.of_apply]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

private theorem contactPartialTrace_child_entry {ι κ β : Type*}
    [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
    (A : Matrix κ ι ℂ) (X : Matrix (ι × β) (ι × β) ℂ) (p : ℂ) (r s : β) :
    (platePartialTrace ((A ⊗ₖ (1 : Matrix β β ℂ)) * X * (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) -
      p • platePartialTrace X) r s =
      Matrix.trace (A * contactIdleBlock X r s * Aᴴ) - p * Matrix.trace (contactIdleBlock X r s) := by
  change Matrix.trace
    (contactIdleBlock ((A ⊗ₖ (1 : Matrix β β ℂ)) * X * (A ⊗ₖ (1 : Matrix β β ℂ))ᴴ) r s) -
      p * Matrix.trace (contactIdleBlock X r s) = _
  rw [contactIdleBlock_child]

/-- The second Hilbert–Schmidt inequality of `sp:V:plates` for the canonical mixer with an
arbitrary finite idle system. -/
theorem mixer_plate_partialTrace_variance_at_port {κ β : Type*}
    [Fintype κ] [Fintype β] [DecidableEq β]
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    {s : ℕ} (hs₀ : s ≤ s₀) (g : Fin (D d R s) → ℝ) (J : Matrix κ (Fin (D d R s)) ℂ)
    (hJ : Jᴴ * J = Matrix.diagonal (fun r => (g r : ℂ)))
    (X : Matrix (Fin (D d R s) × β) (Fin (D d R s) × β) ℂ) :
    let A (a : Fin 3 → Fin 4 → Fin t.modulus) := J * mixer t u (Function.update z u (a, (z u).2)) s
    let B (a : Fin 3 → Fin 4 → Fin t.modulus) := A a ⊗ₖ (1 : Matrix β β ℂ)
    (uniformAverage (fun a =>
      (‖platePartialTrace (B a * X * (B a)ᴴ) - (plateMean g : ℂ) • platePartialTrace X‖ ^ 2 : ℝ))).re ≤
      2 * plateVariance (plateCentered g) * ‖X‖ ^ 2 := by
  let A (a : Fin 3 → Fin 4 → Fin t.modulus) := J * mixer t u (Function.update z u (a, (z u).2)) s
  change (uniformAverage (fun a =>
    (‖platePartialTrace ((A a ⊗ₖ (1 : Matrix β β ℂ)) * X * (A a ⊗ₖ (1 : Matrix β β ℂ))ᴴ) -
      (plateMean g : ℂ) • platePartialTrace X‖ ^ 2 : ℝ))).re ≤ _
  conv_lhs =>
    enter [1, 1, a]
    rw [contactFrobenius_sq]
  simp_rw [contactPartialTrace_child_entry, Complex.ofReal_sum, stepAverage_sum, Complex.re_sum]
  rw [contactFrobenius_blocks X]
  calc
    _ ≤ ∑ r, ∑ b, (2 * plateVariance (plateCentered g) * ‖contactIdleBlock X r b‖ ^ 2) :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun b _ =>
        mixer_centered_trace_bound t hR u z hs₀ g J hJ (contactIdleBlock X r b)
    _ = _ := by simp only [Finset.mul_sum]

/-- The second plate inequality for the actual vacuum contact and all reachable
levels. Its coefficient is bounded using the scalar contact law. -/
theorem vacuumContact_partialTrace_variance_at_port {β : Type*} [Fintype β] [DecidableEq β]
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    {s : ℕ} (hs₀ : s ≤ s₀) (k : ℕ)
    (X : Matrix (Fin (D d R s) × β) (Fin (D d R s) × β) ℂ) :
    let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactMatrix t u z s k * mixer t u (Function.update z u (a, (z u).2)) s
    let B (a : Fin 3 → Fin 4 → Fin t.modulus) := A a ⊗ₖ (1 : Matrix β β ℂ)
    (uniformAverage (fun a =>
      (‖platePartialTrace (B a * X * (B a)ᴴ) -
        (contactLaw t u s k : ℂ) • platePartialTrace X‖ ^ 2 : ℝ))).re ≤
      2 * contactLaw t u s k / (D d R s : ℝ) * ‖X‖ ^ 2 := by
  have h := mixer_plate_partialTrace_variance_at_port t hR u z hs₀ (vacuumContactWeight t u s k)
    (vacuumContactMatrix t u z s k) (vacuumContactMatrix_gram t u z hs₀ k) X
  dsimp only at h ⊢
  rw [vacuumContactWeight_mean t u hR hs₀ k] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vacuumContactWeight_variance t u hR hs₀ k) (by norm_num))
    (sq_nonneg _)

private theorem vacuumContact_amplitude_at_zero (t : Schedule F d R s₀) (u : t.Port)
    (r k : ℕ) : contact t u 0 r 0 k = if k = 0 then 1 else 0 := by
  have hstored : stored d R 0 (t.freq u) r = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using stored_le d R 0 (t.freq u) r)
  by_cases hk : k = 0 <;> simp [contact, exception, hstored, hk]

private theorem contactFrobenius_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℂ) : Matrix.trace (X * Xᴴ) = (‖X‖ ^ 2 : ℝ) := by
  rw [contactFrobenius_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.mul_conj' (X i j)

private theorem contactFrobenius_scalar_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℂ) (X : Matrix ι ι ℂ) (p : ℝ) (hA : Aᴴ * A = (p : ℂ) • 1) :
    ‖A * X * Aᴴ‖ ^ 2 = p ^ 2 * ‖X‖ ^ 2 := by
  have htr : Matrix.trace ((A * X * Aᴴ) * (A * X * Aᴴ)ᴴ) =
      (p : ℂ) ^ 2 * Matrix.trace (X * Xᴴ) := by
    calc
      _ = Matrix.trace (X * (Aᴴ * A) * Xᴴ * (Aᴴ * A)) := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [Matrix.trace_mul_comm A]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hA]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
        ring
  simpa only [contactFrobenius_trace, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    using congrArg Complex.re htr

private theorem vacuumContact_gram_zero (t : Schedule F d R s₀) (u : t.Port)
    (z : Draw t) (k : ℕ) :
    (vacuumContactMatrix t u z 0 k)ᴴ * vacuumContactMatrix t u z 0 k =
      (contactLaw t u 0 k : ℂ) • 1 := by
  rw [vacuumContactMatrix_gram t u z (Nat.zero_le s₀) k]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hk : k = 0 <;> simp [vacuumContactWeight, vacuumContact_amplitude_at_zero, contactLaw, hk]
  · simp [h]

/-- The actual contact estimate for body matrices without an idle register. -/
theorem vacuumContact_frobenius_body_bound_at_port
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    {s : ℕ} (hs₀ : s ≤ s₀) (k : ℕ) (X : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) :
    let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactMatrix t u z s k * mixer t u (Function.update z u (a, (z u).2)) s
    let p := contactLaw t u s k
    (uniformAverage (fun a => (‖A a * X * (A a)ᴴ‖ ^ 2 : ℝ))).re ≤
      (p ^ 2 + 2 * (p / (D d R s : ℝ))) * ‖X‖ ^ 2 +
        (p / (D d R s : ℝ)) * ‖Matrix.trace X‖ ^ 2 := by
  dsimp only
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · let p := contactLaw t u 0 k
    let J := vacuumContactMatrix t u z 0 k
    have hm : 0 < t.modulus := Nat.zero_lt_of_lt t.layers.choose_spec.2.1
    let _ : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
    simp only [mixer, eq_self, ite_true, Matrix.mul_one]
    change (uniformAverage (fun _ : Fin 3 → Fin 4 → Fin t.modulus => (‖J * X * Jᴴ‖ ^ 2 : ℝ))).re ≤ _
    rw [contactFrobenius_scalar_gram J X p (vacuumContact_gram_zero t u z k),
      stepAverage_const, Complex.ofReal_re]
    have hp : 0 ≤ p / (D d R 0 : ℝ) := div_nonneg (contactLaw_nonneg t hR u 0 k) (by positivity)
    nlinarith [mul_nonneg hp (sq_nonneg ‖X‖), mul_nonneg hp (sq_nonneg ‖Matrix.trace X‖)]
  · have h := mixer_plate_frobenius_body_bound_at_port t hR u z hs hs₀ (vacuumContactWeight t u s k)
      (vacuumContactMatrix t u z s k) (vacuumContactMatrix_gram t u z hs₀ k) X
    dsimp only at h
    rw [vacuumContactWeight_mean t u hR hs₀ k] at h
    have hv := vacuumContactWeight_variance t u hR hs₀ k
    refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hv (sq_nonneg ‖Matrix.trace X‖)))
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hv (show 0 ≤ (2 : ℝ) by norm_num)) _)
      (sq_nonneg ‖X‖)

/-- The first plate inequality for the canonical vacuum contact, with the
contact law and incoming dimension in the scalar coefficients. -/
theorem vacuumContact_frobenius_bound_at_port {β : Type*} [Fintype β] [DecidableEq β]
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    {s : ℕ} (hs₀ : s ≤ s₀) (k : ℕ)
    (X : Matrix (Fin (D d R s) × β) (Fin (D d R s) × β) ℂ) :
    let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactMatrix t u z s k * mixer t u (Function.update z u (a, (z u).2)) s
    let B (a : Fin 3 → Fin 4 → Fin t.modulus) := A a ⊗ₖ (1 : Matrix β β ℂ)
    let p := contactLaw t u s k
    (uniformAverage (fun a => (‖B a * X * (B a)ᴴ‖ ^ 2 : ℝ))).re ≤
      (p ^ 2 + 2 * (p / (D d R s : ℝ))) * ‖X‖ ^ 2 +
        (p / (D d R s : ℝ)) * ‖platePartialTrace X‖ ^ 2 := by
  dsimp only
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · let p := contactLaw t u 0 k
    let J := vacuumContactMatrix t u z 0 k
    have hgram := vacuumContact_gram_zero t u z k
    have hlift : (J ⊗ₖ (1 : Matrix β β ℂ))ᴴ * (J ⊗ₖ (1 : Matrix β β ℂ)) = (p : ℂ) • 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hgram, Matrix.smul_kronecker, Matrix.one_kronecker_one]
    have hm : 0 < t.modulus := Nat.zero_lt_of_lt t.layers.choose_spec.2.1
    let _ : Nonempty (Fin 3 → Fin 4 → Fin t.modulus) := ⟨fun _ _ => ⟨0, hm⟩⟩
    simp only [mixer, eq_self, ite_true, Matrix.mul_one]
    change (uniformAverage (fun _ : Fin 3 → Fin 4 → Fin t.modulus =>
      (‖(J ⊗ₖ (1 : Matrix β β ℂ)) * X * (J ⊗ₖ (1 : Matrix β β ℂ))ᴴ‖ ^ 2 : ℝ))).re ≤ _
    have hD : (D d R 0 : ℝ) = 1 := by exact_mod_cast zeroLevel d R
    rw [contactFrobenius_scalar_gram _ X p hlift, stepAverage_const, Complex.ofReal_re, hD, div_one]
    have hp : 0 ≤ p := contactLaw_nonneg t hR u 0 k
    change p ^ 2 * ‖X‖ ^ 2 ≤ (p ^ 2 + 2 * p) * ‖X‖ ^ 2 + p * ‖platePartialTrace X‖ ^ 2
    nlinarith [mul_nonneg hp (sq_nonneg ‖X‖), mul_nonneg hp (sq_nonneg ‖platePartialTrace X‖)]
  · have h := mixer_plate_frobenius_bound_at_port t hR u z hs hs₀ (vacuumContactWeight t u s k)
      (vacuumContactMatrix t u z s k) (vacuumContactMatrix_gram t u z hs₀ k) X
    dsimp only at h
    rw [vacuumContactWeight_mean t u hR hs₀ k] at h
    have hv := vacuumContactWeight_variance t u hR hs₀ k
    refine h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hv (sq_nonneg ‖platePartialTrace X‖)))
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hv (show 0 ≤ (2 : ℝ) by norm_num)) _)
      (sq_nonneg ‖X‖)

open scoped ComplexOrder

private theorem contactDensity_frobenius_sq_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) : ‖ρ‖ ^ 2 ≤ 1 := by
  let e := hρ.isHermitian.eigenvalues
  let V : Matrix ι ι ℂ := hρ.isHermitian.eigenvectorUnitary
  let Λ := Matrix.diagonal (fun i => (e i : ℂ))
  have he (i : ι) : 0 ≤ e i := hρ.eigenvalues_nonneg i
  have hV : Vᴴ * V = (1 : ℂ) • 1 := by
    rw [one_smul]
    exact Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hdiag : ρ = V * Λ * Vᴴ := by
    rw [hρ.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hnorm : ‖Λ‖ ^ 2 = ∑ i, e i ^ 2 := by
    rw [contactFrobenius_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Λ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro j _ hj
      simp [Λ, Ne.symm hj]
    · simp
  have hsum : (∑ i, e i) = 1 := by
    have h : ρ.trace = ∑ i, (e i : ℂ) := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [ht, ← Complex.ofReal_sum, ← Complex.ofReal_one] at h
    exact (Complex.ofReal_injective h).symm
  have hle := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (fun i _ => he i)
  rw [hsum, one_pow] at hle
  rw [hdiag, contactFrobenius_scalar_gram V Λ 1 hV, one_pow, one_mul, hnorm]
  exact hle

/-- The actual contact probability variance for an incoming positive trace-one
density, with the chirps sampled uniformly at the specified port. -/
theorem vacuumContact_density_probability_variance
    (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) (z : Draw t)
    {s : ℕ} (hs₀ : s ≤ s₀) (k : ℕ)
    (ρ : Matrix (Fin (D d R s)) (Fin (D d R s)) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
      vacuumContactMatrix t u z s k * mixer t u (Function.update z u (a, (z u).2)) s
    (uniformAverage (fun a =>
      (((Matrix.trace (A a * ρ * (A a)ᴴ)).re - contactLaw t u s k) ^ 2 : ℝ))).re ≤
      2 * contactLaw t u s k / (D d R s : ℝ) := by
  let A (a : Fin 3 → Fin 4 → Fin t.modulus) :=
    vacuumContactMatrix t u z s k * mixer t u (Function.update z u (a, (z u).2)) s
  let p := contactLaw t u s k
  let ν := plateVariance (plateCentered (vacuumContactWeight t u s k))
  have h := mixer_centered_trace_bound t hR u z hs₀ (vacuumContactWeight t u s k)
    (vacuumContactMatrix t u z s k) (vacuumContactMatrix_gram t u z hs₀ k) ρ
  dsimp only at h ⊢
  rw [ht, mul_one, vacuumContactWeight_mean t u hR hs₀ k] at h
  refine (contactAvg_real_mono (h := fun a =>
    ‖Matrix.trace (A a * ρ * (A a)ᴴ) - (p : ℂ)‖ ^ 2) ?_).trans (h.trans ?_)
  · intro a
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (Matrix.trace (A a * ρ * (A a)ᴴ) - (p : ℂ)))
  · calc
      _ ≤ 2 * ν * 1 := mul_le_mul_of_nonneg_left (contactDensity_frobenius_sq_le_one ρ hρ ht)
        (mul_nonneg (by norm_num) (contactVariance_nonneg _))
      _ ≤ _ := by
        rw [mul_one, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (vacuumContactWeight_variance t u hR hs₀ k) (by norm_num)

end QG.Scalar.Records
