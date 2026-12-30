import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalWalk
import QG.Spectral.Continuous
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-! The fractional circle rotation and coherent last-slot coordinates of the physical walk. -/

noncomputable section

open Filter MeasureTheory Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical BigOperators Topology ComplexConjugate InnerProductSpace ContDiff

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 900000

open private cis_two_pi_int from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private unitary_smul from QG.Scalar.BlackHoles.Microscopic.Partners.VisitMixerDensity
open private unitaryOp_pow_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private boundedAdd boundedSmul from QG.Spectral.Continuous

private theorem cis_phase_norm (a : ℝ) : ‖cis a‖ = 1 := QG.Scalar.Barriers.norm_cis a

private theorem cis_phase_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp [cis, Complex.exp_add, mul_add]

private theorem cis_phase_conj (a : ℝ) : conj (cis a) = cis (-a) := by
  simp [cis, ← Complex.exp_conj]

private theorem column_phase (a : ℝ) : conj (cis a) * cis a = 1 := by
  rw [cis_phase_conj, ← cis_phase_add, neg_add_cancel]
  simp [cis]

private theorem matrix_turn_transpose (a : ℝ) : (turn a)ᴴ = (turn a)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, Matrix.conjTranspose_apply, Matrix.transpose_apply, -Complex.ofReal_sin, -Complex.ofReal_cos]

private theorem matrix_turn_unitary (a : ℝ) : turn a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose, matrix_turn_transpose]
  have h : (Real.cos a : ℂ) ^ 2 + (Real.sin a : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq a
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, pow_two] at h ⊢ <;>
    first | assumption | linear_combination h | ring

private theorem phase_diagonal_unitary (a b : ℝ) :
    Matrix.diagonal ![cis a,cis b] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · exact column_phase a
  · exact column_phase b

/-- The actual fractional spectral matrix is pointwise unitary for
all real times and angles, with no smoothness premise. -/
theorem visitFractional_unitary (χ : ℝ → ℝ) (l u : ℝ) :
    IdleLaw.fractional χ l u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold IdleLaw.fractional
  split
  · exact unitary_smul (one_mem _) (cis_phase_norm _)
  split
  · exact unitary_smul (one_mem _) (cis_phase_norm _)
  dsimp only
  rw [← matrix_turn_transpose]
  exact mul_mem (mul_mem (matrix_turn_unitary _) (phase_diagonal_unitary _ _))
    (by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem (matrix_turn_unitary _))

/-- At any integer turn the literal matrix returns to the same
multiplicity and the unwrapped step phase. -/
theorem visitFractional_int (χ : ℝ → ℝ) (n : ℤ) (u : ℝ) :
    IdleLaw.fractional χ n u = cis ((n : ℝ)*u) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hp : cis ((n : ℝ)*(u-2*Real.pi)) = cis ((n : ℝ)*u) := by
    rw [show (n : ℝ)*(u-2*Real.pi) = (n : ℝ)*u + 2*Real.pi*((-n : ℤ) : ℝ) by push_cast; ring,
      cis_phase_add, cis_two_pi_int, mul_one]
  unfold IdleLaw.fractional
  split
  · rfl
  split
  · rw [hp]
  dsimp only
  let z := cis ((n : ℝ)*u)
  have hdiag : Matrix.diagonal (![z,z] : Fin 2 → ℂ) = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hp, hdiag, Matrix.mul_smul, Matrix.smul_mul, mul_one, ← matrix_turn_transpose]
  have h : (turn (Real.pi*χ u/2))ᴴ * turn (Real.pi*χ u/2) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (matrix_turn_unitary _)
  rw [mul_eq_one_symm h]

private abbrev fractionalCompletion (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![v 0,-conj (v 1); v 1,conj (v 0)]

private abbrev lastInclusion (v : Fin 2 → ℂ) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![1,0; 0,conj (v 0); 0,conj (v 1)]

private theorem column_zero_gram (χ : ℝ → ℝ) (l u : ℝ) :
    conj (IdleLaw.fractional χ l u 0 0) * IdleLaw.fractional χ l u 0 0 +
      conj (IdleLaw.fractional χ l u 1 0) * IdleLaw.fractional χ l u 1 0 = 1 := by
  let A := IdleLaw.fractional χ l u
  have hA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp (visitFractional_unitary χ l u)
  have h := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 0 0) hA
  simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.conjTranspose_apply, Complex.star_def] using h

private theorem completion_gram (v : Fin 2 → ℂ)
    (h : conj (v 0) * v 0 + conj (v 1) * v 1 = 1) :
    (fractionalCompletion v)ᴴ * fractionalCompletion v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    first | exact h | linear_combination h | ring

private theorem inclusion_gram (v : Fin 2 → ℂ)
    (h : conj (v 0) * v 0 + conj (v 1) * v 1 = 1) :
    (lastInclusion v)ᴴ * lastInclusion v = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  linear_combination h

/-- The exact three-by-two last-slot matrix is an isometry. -/
theorem visitLastTurn_isometry (χ : ℝ → ℝ) (l u : ℝ) :
    (lastTurn χ l u)ᴴ * lastTurn χ l u = 1 := by
  let A := fractionalCompletion (fun i => IdleLaw.fractional χ l u i 0)
  let B := lastInclusion (fun i => IdleLaw.fractional χ (2*l) u i 0)
  change (B*Aᴴ)ᴴ * (B*Aᴴ) = 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = A * (Bᴴ * B) * Aᴴ := by
      rw [← Matrix.mul_assoc (A * Bᴴ), Matrix.mul_assoc A Bᴴ]
    _ = 1 := by
      rw [inclusion_gram _ (column_zero_gram χ (2*l) u), mul_one]
      exact mul_eq_one_symm (completion_gram _ (column_zero_gram χ l u))

private theorem gram_entry_norm_le {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {A : Matrix ι κ ℂ} (h : Aᴴ * A = 1) (i : ι) (j : κ) : ‖A i j‖ ≤ 1 := by
  have hsum : ∑ k, ‖A k j‖ ^ 2 = 1 := by
    have h' := congrArg (fun B : Matrix κ κ ℂ => (B j j).re) h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Matrix.one_apply_eq, Complex.one_re] at h'
    exact h'
  have hsq : ‖A i j‖ ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun k => ‖A k j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hsum
  nlinarith only [hsq, norm_nonneg (A i j)]

/-- All entries of the literal fractional matrix have modulus at most one. -/
theorem visitFractional_entry_norm_le (χ : ℝ → ℝ) (l u : ℝ) (i j : Fin 2) :
    ‖IdleLaw.fractional χ l u i j‖ ≤ 1 :=
  gram_entry_norm_le (Matrix.mem_unitaryGroup_iff'.mp (visitFractional_unitary χ l u)) i j

/-- All entries of the literal last-slot matrix have modulus at most one. -/
theorem visitLastTurn_entry_norm_le (χ : ℝ → ℝ) (l u : ℝ) (i : Fin 3) (j : Fin 2) :
    ‖lastTurn χ l u i j‖ ≤ 1 := gram_entry_norm_le (visitLastTurn_isometry χ l u) i j

private theorem measurable_cis_phase : Measurable cis := by
  unfold cis
  fun_prop

private theorem measurable_turn_entry {a : ℝ → ℝ} (ha : Measurable a) (i j : Fin 2) :
    Measurable fun u => turn (a u) i j := by
  fin_cases i <;> fin_cases j <;> simp [turn] <;> fun_prop

private theorem measurable_matrix_mul {ι κ μ : Type*} [Fintype κ]
    {A : ℝ → Matrix ι κ ℂ} {B : ℝ → Matrix κ μ ℂ}
    (hA : ∀ i j, Measurable (fun u => A u i j)) (hB : ∀ i j, Measurable (fun u => B u i j))
    (i : ι) (j : μ) : Measurable fun u => (A u * B u) i j := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ (fun k _ => (hA i k).mul (hB k j))

/-- The fractional entries are bounded Borel symbols for the exact
angular functional calculus. -/
theorem visitFractional_boundedBorel {χ : ℝ → ℝ} (hχ : Measurable χ)
    (l : ℝ) (i j : Fin 2) : IsBoundedBorel (fun u => IdleLaw.fractional χ l u i j) := by
  refine ⟨?_, 1, fun u => visitFractional_entry_norm_le χ l u i j⟩
  let a (u : ℝ) := Real.pi * χ u / 2
  have ha : Measurable a := by unfold a; fun_prop
  have h₁ : Measurable fun u : ℝ => cis (l*u) := measurable_cis_phase.comp (by fun_prop)
  have h₂ : Measurable fun u : ℝ => cis (l*(u-2*Real.pi)) := measurable_cis_phase.comp (by fun_prop)
  have he (u : ℝ) : IdleLaw.fractional χ l u i j =
      if u ≤ Real.pi/2 then cis (l*u) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      else if 3*Real.pi/2 ≤ u then cis (l*(u-2*Real.pi)) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      else (turn (a u) * Matrix.diagonal ![cis (l*u),cis (l*(u-2*Real.pi))] * (turn (a u))ᵀ) i j := by
    unfold IdleLaw.fractional
    split
    · rfl
    split <;> rfl
  simp only [he]
  refine Measurable.ite measurableSet_Iic (h₁.mul measurable_const) ?_
  refine Measurable.ite measurableSet_Ici (h₂.mul measurable_const) ?_
  apply measurable_matrix_mul
  · apply measurable_matrix_mul (measurable_turn_entry ha)
    intro k p
    by_cases he : k = p
    · subst p
      simp only [Matrix.diagonal_apply_eq]
      fin_cases k
      · exact h₁
      · exact h₂
    · simp [Matrix.diagonal_apply_ne _ he]
  · exact fun k p => measurable_turn_entry ha p k

/-- The last-slot coefficients are bounded Borel, including both
branches and their doubled fractional time. -/
theorem visitLastTurn_boundedBorel {χ : ℝ → ℝ} (hχ : Measurable χ)
    (l : ℝ) (i : Fin 3) (j : Fin 2) : IsBoundedBorel (fun u => lastTurn χ l u i j) := by
  refine ⟨?_, 1, fun u => visitLastTurn_entry_norm_le χ l u i j⟩
  let A (u : ℝ) := fractionalCompletion (fun i => IdleLaw.fractional χ l u i 0)
  let B (u : ℝ) := lastInclusion (fun i => IdleLaw.fractional χ (2*l) u i 0)
  change Measurable (fun u => (B u * (A u)ᴴ) i j)
  have h (k : Fin 2) (r : ℝ) := (visitFractional_boundedBorel hχ r k 0).1
  apply measurable_matrix_mul
  · intro k p
    fin_cases k <;> fin_cases p <;>
      first | exact measurable_const | exact Complex.continuous_conj.measurable.comp (h _ _)
  · intro k p
    fin_cases k <;> fin_cases p
    · exact Complex.continuous_conj.measurable.comp (h _ _)
    · exact Complex.continuous_conj.measurable.comp (h _ _)
    · change Measurable fun u => star (-star (IdleLaw.fractional χ l u 1 0))
      simp only [star_neg, star_star]
      exact (h 1 l).neg
    · change Measurable fun u => star (star (IdleLaw.fractional χ l u 0 0))
      simp only [star_star]
      exact h 0 l

private theorem cis_scaled_borel (a : ℝ) : IsBoundedBorel (fun u => cis (a*u)) :=
  ⟨measurable_cis_phase.comp (by fun_prop), 1, fun _ => (cis_phase_norm _).le⟩

private theorem spectral_cis_mul_nat_apply {K : Hilbert} (R : Spectrum K) (U : Unitary K K)
    (a : ℝ) (hR : R.bounded (fun u => cis (a*u)) = unitaryOp U) (n : ℕ) (v : K.E) :
    R.bounded (fun u => cis ((n : ℝ)*(a*u))) v = U^[n] v := by
  induction n with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, show cis 0 = 1 by simp [cis], Function.iterate_zero_apply]
      exact boundedOne R v
  | succ n ih =>
      rw [show (fun u => cis ((n.succ : ℝ)*(a*u))) =
        (fun u => cis (a*u)) * (fun u => cis (((n : ℝ)*a)*u)) by
          funext u; rw [Pi.mul_apply, ← cis_phase_add, Nat.cast_succ]; congr 1; ring]
      rw [← boundedMul R (cis_scaled_borel a) (cis_scaled_borel _)]
      simp only [mul_assoc]
      rw [ih, hR, Function.iterate_succ_apply']
      rfl

private theorem spectral_cis_nat_apply {K : Hilbert} (R : Spectrum K) (U : Unitary K K)
    (hR : R.bounded cis = unitaryOp U) (n : ℕ) (v : K.E) :
    R.bounded (fun u => cis ((n : ℝ)*u)) v = U^[n] v := by
  simpa only [one_mul] using spectral_cis_mul_nat_apply R U 1 (by simpa only [one_mul] using hR) n v

private theorem spectral_conj_cis_nat_apply {K : Hilbert} (R : Spectrum K) (U : Unitary K K)
    (hR : R.bounded cis = unitaryOp U) (n : ℕ) (v : K.E) :
    R.bounded (fun u => conj (cis ((n : ℝ)*u))) v = U.symm^[n] v := by
  have hb : IsBoundedBorel cis := ⟨measurable_cis_phase, 1, fun _ => (cis_phase_norm _).le⟩
  have h : R.bounded (fun u => cis (-1*u)) = unitaryOp U.symm := by
    have he : (fun u => cis (-1*u)) = star cis := by
      funext u
      simp [cis_phase_conj]
    rw [he, ← boundedAdj R hb, hR]
    exact U.adjoint_eq_symm
  simpa only [neg_one_mul, mul_neg, cis_phase_conj] using spectral_cis_mul_nat_apply R U.symm (-1) h n v

/-- The first column of the last-slot matrix at an integer count is
exactly inverse free phase in sector zero. -/
theorem visitLastTurn_int_column (χ : ℝ → ℝ) (n : ℤ) (u : ℝ) (i : Fin 3) :
    lastTurn χ n u i 0 = if i = 0 then conj (cis ((n : ℝ)*u)) else 0 := by
  have h₂ : IdleLaw.fractional χ (2*(n : ℝ)) u =
      cis (2*(n : ℝ)*u) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using visitFractional_int χ (2*n) u
  unfold lastTurn
  rw [visitFractional_int χ n u, h₂]
  fin_cases i <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]

section Walk

variable {c : Constants} {x : Realized c} {H : Harmonics} {s : IdleLaw.Setting} {d : Mesh s}
    {F : Barrier} {g : Gates F d} (Y : Walk x H g)

/-- At a completed period the zeroth component is the exact walk
iterate and every other multiplicity component is zero. -/
theorem visitTurnComponent_nat (χ : ℝ → ℝ) (hT : period d ≠ 0) (n : ℕ) (i : Fin 2) (v : Y.K.E) :
    turnComponent Y χ ((n : ℝ)*period d) i v = if i = 0 then Y.U^[n] v else 0 := by
  unfold turnComponent
  rw [mul_div_cancel_right₀ _ hT]
  have hf (u : ℝ) : IdleLaw.fractional χ n u = cis ((n : ℝ)*u) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    exact_mod_cast visitFractional_int χ (n : ℤ) u
  by_cases hi : i = 0
  · subst i
    simp only [hf, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ite_true]
    exact spectral_cis_nat_apply Y.circle Y.U Y.spectral.2 n v
  · simp_rw [hf, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero, ite_eq_right hi]
    have hz : Y.circle.bounded (fun _ => 0) = 0 := norm_le_zero_iff.mp
      (boundedNorm Y.circle (bbConst 0) le_rfl (fun _ => norm_zero.le))
    rw [hz, _root_.zero_apply]

/-- The coherent last-slot prescription at completed periods is exactly
`visitExitAt` on sector zero and vanishes on the other two sectors. -/
theorem visitLastSector_nat (χ : ℝ → ℝ) (hT : period d ≠ 0) (n : ℕ) (i : Fin 3) (v : Y.K.E) :
    lastSector Y χ ((n : ℝ)*period d) i v =
      if i = 0 then visitExitAt Y.U Y.S Y.empty n v else 0 := by
  unfold lastSector
  rw [Fin.sum_univ_two, mul_div_cancel_right₀ _ hT, visitTurnComponent_nat Y χ hT,
    visitTurnComponent_nat Y χ hT]
  simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    ite_false, map_zero, add_zero]
  have hf (u : ℝ) : lastTurn χ n u i 0 = if i = 0 then conj (cis ((n : ℝ)*u)) else 0 := by
    exact_mod_cast visitLastTurn_int_column χ (n : ℤ) u i
  by_cases hi : i = 0
  · subst i
    simp only [hf, visitExitAt_apply]
    exact spectral_conj_cis_nat_apply Y.emitted Y.S Y.dispersed.2 n _
  · simp only [hf, ite_eq_right hi]
    have hz : Y.emitted.bounded (fun _ => 0) = 0 := norm_le_zero_iff.mp
      (boundedNorm Y.emitted (bbConst 0) le_rfl (fun _ => norm_zero.le))
    rw [hz, _root_.zero_apply]

end Walk

private def smoothFirstColumn (χ : ℝ → ℝ) (i : Fin 2) (z : ℝ × ℝ) : ℂ :=
  let a := Real.pi * χ z.2 / 2
  let p := cis (z.1*z.2)
  let q := cis (z.1*(z.2-2*Real.pi))
  if i = 0 then (Real.cos a : ℂ)^2 * p + (Real.sin a : ℂ)^2 * q
  else (Real.sin a : ℂ) * (Real.cos a : ℂ) * (p-q)

private theorem firstColumn_eq_smooth {χ : ℝ → ℝ}
    (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2)) (l u : ℝ) (i : Fin 2) :
    IdleLaw.fractional χ l u i 0 = smoothFirstColumn χ i (l,u) := by
  unfold IdleLaw.fractional smoothFirstColumn
  dsimp only
  split
  next hu =>
    rw [hχ.2.2.2.1 u hu]
    fin_cases i <;> simp
  split
  next hu =>
    rw [hχ.2.2.2.2 u hu]
    fin_cases i <;> simp [-Complex.ofReal_sin, -Complex.ofReal_cos]
  fin_cases i <;> simp [turn, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

private theorem contDiff_cis_phase : ContDiff ℝ ∞ cis := by
  have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  exact (hexp.restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The launched column, with the prescribed step profile, is jointly
smooth in the fractional count and the original angle. -/
theorem visitFirstColumn_contDiff {χ : ℝ → ℝ}
    (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2)) (i : Fin 2) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => IdleLaw.fractional χ z.1 z.2 i 0) := by
  simp only [firstColumn_eq_smooth hχ]
  have hχsmooth : ContDiff ℝ ∞ χ := contDiff_infty.mpr hχ.2.1
  have h₁ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => cis (z.1*z.2)) := contDiff_cis_phase.comp (by fun_prop)
  have h₂ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => cis (z.1*(z.2-2*Real.pi))) :=
    contDiff_cis_phase.comp (by fun_prop)
  have ha : ContDiff ℝ ∞ (fun z : ℝ × ℝ => Real.pi * χ z.2 / 2) := by fun_prop
  have hc : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (Real.cos (Real.pi * χ z.2 / 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp ha)
  have hs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (Real.sin (Real.pi * χ z.2 / 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp ha)
  unfold smoothFirstColumn
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact ((hc.pow 2).mul h₁).add ((hs.pow 2).mul h₂)
  · simp only [ite_eq_right hi]
    exact (hs.mul hc).mul (h₁.sub h₂)

private theorem contDiff_matrix_mul {Z ι κ μ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype κ] {A : Z → Matrix ι κ ℂ} {B : Z → Matrix κ μ ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun z => A z i j)) (hB : ∀ i j, ContDiff ℝ ∞ (fun z => B z i j))
    (i : ι) (j : μ) : ContDiff ℝ ∞ fun z => (A z * B z) i j := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun k _ => (hA i k).mul (hB k j))

/-- Every coefficient used for the coherent last-slot read is jointly
smooth, including its dependence on the doubled time in the second block. -/
theorem visitLastTurn_contDiff {χ : ℝ → ℝ}
    (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2)) (i : Fin 3) (j : Fin 2) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => lastTurn χ z.1 z.2 i j) := by
  let A (z : ℝ × ℝ) := fractionalCompletion (fun i => IdleLaw.fractional χ z.1 z.2 i 0)
  let B (z : ℝ × ℝ) := lastInclusion (fun i => IdleLaw.fractional χ (2*z.1) z.2 i 0)
  change ContDiff ℝ ∞ (fun z => (B z * (A z)ᴴ) i j)
  have h₁ (k : Fin 2) := visitFirstColumn_contDiff hχ k
  have h₂ (k : Fin 2) : ContDiff ℝ ∞ (fun z : ℝ × ℝ => IdleLaw.fractional χ (2*z.1) z.2 k 0) :=
    (h₁ k).comp (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (2*z.1,z.2)))
  have hconj : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.toContinuousLinearMap.contDiff
  apply contDiff_matrix_mul
  · intro k p
    fin_cases k <;> fin_cases p <;> first | exact contDiff_const | exact hconj.comp (h₂ _)
  · intro k p
    fin_cases k <;> fin_cases p
    · exact hconj.comp (h₁ _)
    · exact hconj.comp (h₁ _)
    · change ContDiff ℝ ∞ fun z : ℝ × ℝ => star (-star (IdleLaw.fractional χ z.1 z.2 1 0))
      simp only [star_neg, star_star]
      exact (h₁ 1).neg
    · change ContDiff ℝ ∞ fun z : ℝ × ℝ => star (star (IdleLaw.fractional χ z.1 z.2 0 0))
      simp only [star_star]
      exact h₁ 0

private theorem fractional_eq_translate_near_zero (χ : ℝ → ℝ) (l : ℝ) :
    (fun u => IdleLaw.fractional χ l (u+2*Real.pi)) =ᶠ[𝓝 0] (fun u => IdleLaw.fractional χ l u) := by
  have hπ := Real.pi_pos
  filter_upwards [Ioo_mem_nhds (show -Real.pi/2 < 0 by linarith)
    (show (0 : ℝ) < Real.pi/2 by linarith)] with u hu
  have hleft : u ≤ Real.pi/2 := hu.2.le
  have hright : 3*Real.pi/2 ≤ u+2*Real.pi := by linarith [hu.1]
  have hnleft : ¬u+2*Real.pi ≤ Real.pi/2 := by linarith [hu.1]
  simp [IdleLaw.fractional, hleft, hright, hnleft]

/-- Angular derivatives agree at the ends of the original branch for
all entries, regardless of the interior ramp. -/
theorem visitFirstColumn_endpoint (χ : ℝ → ℝ) (l : ℝ) (i : Fin 2) (k : ℕ) :
    iteratedDeriv k (fun u => IdleLaw.fractional χ l u i 0) (2*Real.pi) =
      iteratedDeriv k (fun u => IdleLaw.fractional χ l u i 0) 0 := by
  have he : (fun u => IdleLaw.fractional χ l (u+2*Real.pi) i 0) =ᶠ[𝓝 0]
      (fun u => IdleLaw.fractional χ l u i 0) :=
    (fractional_eq_translate_near_zero χ l).mono (fun u h => congrArg (fun A => A i 0) h)
  have hk := he.iteratedDeriv_eq k
  rw [iteratedDeriv_comp_add_const k (fun u => IdleLaw.fractional χ l u i 0)] at hk
  simpa only [zero_add] using hk

/-- The last-slot multiplier has matching angular jets at the endpoints. -/
theorem visitLastTurn_endpoint (χ : ℝ → ℝ) (l : ℝ) (i : Fin 3) (j : Fin 2) (k : ℕ) :
    iteratedDeriv k (fun u => lastTurn χ l u i j) (2*Real.pi) =
      iteratedDeriv k (fun u => lastTurn χ l u i j) 0 := by
  have he : (fun u => lastTurn χ l (u+2*Real.pi) i j) =ᶠ[𝓝 0] (fun u => lastTurn χ l u i j) := by
    filter_upwards [fractional_eq_translate_near_zero χ l, fractional_eq_translate_near_zero χ (2*l)]
      with u hu₁ hu₂
    unfold lastTurn
    rw [hu₁, hu₂]
  have hk := he.iteratedDeriv_eq k
  rw [iteratedDeriv_comp_add_const k (fun u => lastTurn χ l u i j)] at hk
  simpa only [zero_add] using hk

private theorem visit_angle_pos : (0 : ℝ) < 2*Real.pi := by positivity

/-- Fourier coefficient in the normalized Haar convention on the
original circle branch `[0, 2π)`. -/
def visitFourierCoeff (f : ℝ → ℂ) (q : ℤ) : ℂ := fourierCoeffOn visit_angle_pos f q

private theorem visitFourierCoeff_norm_le {f : ℝ → ℂ} {C : ℝ}
    (hC : ∀ u ∈ Icc 0 (2*Real.pi), ‖f u‖ ≤ C) (q : ℤ) : ‖visitFourierCoeff f q‖ ≤ C := by
  let T := 2*Real.pi
  have h : ∀ u ∈ uIoc 0 T, ‖fourier (-q) (u : AddCircle T) • f u‖ ≤ C := by
    intro u hu
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    rw [uIoc_of_le visit_angle_pos.le] at hu
    exact hC u ⟨hu.1.le, hu.2⟩
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const h
  unfold visitFourierCoeff
  rw [fourierCoeffOn_eq_integral, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  change (1/T) * _ ≤ _
  rw [show |T - 0| = T by simp [abs_of_pos visit_angle_pos, T]] at hint
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by
    have hT : T ≠ 0 := visit_angle_pos.ne'; field_simp)

private theorem visitFourierCoeff_deriv {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hd : Continuous (deriv f))
    (hperiod : f (2*Real.pi) = f 0) {q : ℤ} (hq : q ≠ 0) :
    visitFourierCoeff (deriv f) q = (Complex.I * (q : ℂ)) * visitFourierCoeff f q := by
  have h := fourierCoeffOn_of_hasDerivAt visit_angle_pos hq
    (fun x _ => (hf x).hasDerivAt)
    (hd.intervalIntegrable _ _)
  rw [hperiod, sub_self, mul_zero, zero_sub] at h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  unfold visitFourierCoeff
  rw [h]
  push_cast
  field_simp [hp, Complex.I_ne_zero, hq']; ring

private theorem visitFourierCoeff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hperiod : ∀ k, iteratedDeriv k f (2*Real.pi) = iteratedDeriv k f 0) {q : ℤ} (hq : q ≠ 0)
    (k : ℕ) : ‖visitFourierCoeff (iteratedDeriv k f) q‖ =
      (q.natAbs : ℝ)^k * ‖visitFourierCoeff f q‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hf' : ContDiff ℝ (↑(k+1) : ℕ∞ω) f := hf.of_le (by simp)
      have hk := hf'.differentiable_iteratedDeriv' k
      have hcont := (hf'.continuous_iteratedDeriv' (k+1))
      rw [iteratedDeriv_succ] at hcont
      rw [iteratedDeriv_succ, visitFourierCoeff_deriv hk hcont (hperiod k) hq, norm_mul, ih,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      rw [← Int.cast_abs, ← Nat.cast_natAbs, pow_succ']
      ring

private theorem visit_partialDerivative_bound {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) : ∃ C ≥ 0, ∀ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc 0 (2*Real.pi),
      ‖iteratedDeriv k (fun w => f (l,w)) u‖ ≤ C := by
  let J : ℝ →L[ℝ] ℝ × ℝ := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  let D := iteratedFDeriv ℝ k f
  have hc : Continuous (fun z => ‖D z‖) := (hf.continuous_iteratedFDeriv (by simp)).norm
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc 0 (2*Real.pi)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun l hl u hu => ?_⟩
  have hb : ‖D (l,u)‖ ≤ max 0 C := (hC ⟨(l,u), ⟨hl,hu⟩, rfl⟩).trans (le_max_right _ _)
  let F := fun z : ℝ × ℝ => f ((l,0)+z)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
  have hFJ : (fun w => f (l,w)) = F ∘ J := by
    funext w
    simp [F, J]
  rw [hFJ, iteratedDeriv_eq_iteratedFDeriv, J.iteratedFDeriv_comp_right hF u (by simp)]
  have hterm := (D (l,u)).le_opNorm (fun _ => ((0,1) : ℝ × ℝ))
  have he : ‖((0,1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  simp only [he, Finset.prod_const_one, mul_one] at hterm
  change ‖(iteratedFDeriv ℝ k F (J u)) (fun _ => J 1)‖ ≤ _
  rw [show iteratedFDeriv ℝ k F (J u) = D (l,u) by
    dsimp only [F, D]; rw [iteratedFDeriv_comp_add_left]; simp [J]]
  exact hterm.trans hb

private theorem visitFourier_uniform_point {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hperiod : ∀ l k, iteratedDeriv k (fun u => f (l,u)) (2*Real.pi) =
      iteratedDeriv k (fun u => f (l,u)) 0) (k : ℕ) :
    ∃ C ≥ 0, ∀ l ∈ Icc (0 : ℝ) 1, ∀ q : ℤ,
      (1 + (q.natAbs : ℝ))^k * ‖visitFourierCoeff (fun u => f (l,u)) q‖ ≤ C := by
  obtain ⟨C₀, hC₀, hb₀⟩ := visit_partialDerivative_bound hf 0
  obtain ⟨Cₖ, hCₖ, hbₖ⟩ := visit_partialDerivative_bound hf k
  refine ⟨max C₀ (2^k * Cₖ), hC₀.trans (le_max_left _ _), fun l hl q => ?_⟩
  by_cases hq : q = 0
  · subst q
    simp only [Int.natAbs_zero, Nat.cast_zero, add_zero, one_pow, one_mul]
    exact (visitFourierCoeff_norm_le (fun u hu => by simpa using hb₀ l hl u hu) 0).trans
      (le_max_left _ _)
  · have hs : ContDiff ℝ ∞ (fun u => f (l,u)) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hN : (1 : ℝ) ≤ q.natAbs := by
      exact_mod_cast (Nat.one_le_of_lt (Int.natAbs_pos.mpr hq))
    calc
      _ ≤ (2*(q.natAbs : ℝ))^k * ‖visitFourierCoeff (fun u => f (l,u)) q‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith only [hN]) _)
          (norm_nonneg _)
      _ = 2^k * ‖visitFourierCoeff (iteratedDeriv k (fun u => f (l,u))) q‖ := by
        rw [visitFourierCoeff_iteratedDeriv hs (hperiod l) hq, mul_pow, mul_assoc]
      _ ≤ 2^k * Cₖ := mul_le_mul_of_nonneg_left (visitFourierCoeff_norm_le (hbₖ l hl) q)
        (by positivity)
      _ ≤ _ := le_max_right _ _

private def visitFourierMajorant (q : ℤ) : ℝ := if q = 0 then 1 else 1 / (q : ℝ)^2

private theorem visitFourierMajorant_nonneg (q : ℤ) : 0 ≤ visitFourierMajorant q := by
  unfold visitFourierMajorant
  split <;> positivity

private theorem visitFourierMajorant_summable : Summable visitFourierMajorant := by
  have h := (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).add
    (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  apply h.congr
  intro n
  by_cases hn : n = 0 <;> simp [visitFourierMajorant, hn]

private theorem visitFourierMajorant_le (q : ℤ) :
    1 / (1 + (q.natAbs : ℝ))^2 ≤ visitFourierMajorant q := by
  by_cases hq : q = 0
  · simp [hq, visitFourierMajorant]
  · rw [visitFourierMajorant, ite_eq_right hq]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    have he : |(q : ℝ)| = (q.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    apply one_div_le_one_div_of_le (sq_pos_of_ne_zero hq')
    rw [← sq_abs (q : ℝ), he]
    gcongr
    linarith

private theorem visitAngular_fourier_moment {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hperiod : ∀ l k, iteratedDeriv k (fun u => f (l,u)) (2*Real.pi) =
      iteratedDeriv k (fun u => f (l,u)) 0) (k : ℕ) :
    ∃ C ≥ 0, ∀ l ∈ Icc (0 : ℝ) 1,
      Summable (fun q : ℤ => (1 + (q.natAbs : ℝ))^k * ‖visitFourierCoeff (fun u => f (l,u)) q‖) ∧
      (∑' q : ℤ, (1 + (q.natAbs : ℝ))^k * ‖visitFourierCoeff (fun u => f (l,u)) q‖) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := visitFourier_uniform_point hf hperiod (k+2)
  refine ⟨C * ∑' q, visitFourierMajorant q, mul_nonneg hC (tsum_nonneg visitFourierMajorant_nonneg),
    fun l hl => ?_⟩
  let A q := (1 + (q.natAbs : ℝ))^k * ‖visitFourierCoeff (fun u => f (l,u)) q‖
  have hA (q : ℤ) : A q ≤ C * visitFourierMajorant q := calc
    _ ≤ C / (1 + (q.natAbs : ℝ))^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold A
      rw [mul_right_comm, ← pow_add]
      exact hbound l hl q
    _ = C * (1 / (1 + (q.natAbs : ℝ))^2) := by rw [mul_one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (visitFourierMajorant_le q) hC
  have hS := visitFourierMajorant_summable.mul_left C
  have hS' : Summable A := hS.of_nonneg_of_le (fun _ => by unfold A; positivity) hA
  exact ⟨hS', (hS'.tsum_le_tsum hA hS).trans_eq (tsum_mul_left)⟩

private theorem visitAngular_fourier_tail {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hperiod : ∀ l k, iteratedDeriv k (fun u => f (l,u)) (2*Real.pi) =
      iteratedDeriv k (fun u => f (l,u)) 0) (k : ℕ) :
    ∃ C ≥ 0, ∀ l ∈ Icc (0 : ℝ) 1,
      Summable (fun q : ℤ => ‖visitFourierCoeff (fun u => f (l,u)) q‖) ∧
      ∀ (window : Finset ℤ) {r : ℝ}, 0 < r →
        (∀ q ∉ window, r ≤ 1 + (q.natAbs : ℝ)) →
        (∑' q : {q : ℤ // q ∉ window}, ‖visitFourierCoeff (fun u => f (l,u)) q.val‖) ≤ C/r^k := by
  obtain ⟨C, hC, hω⟩ := visitAngular_fourier_moment hf hperiod k
  obtain ⟨_, _, hbase⟩ := visitAngular_fourier_moment hf hperiod 0
  refine ⟨C, hC, fun l hl => ?_⟩
  have hsum : Summable (fun q : ℤ => ‖visitFourierCoeff (fun u => f (l,u)) q‖) := by
    simpa only [pow_zero, one_mul] using (hbase l hl).1
  exact ⟨hsum, fun window r hr hwindow =>
    (mixerInterpolation_tail_le window _ hsum (fun _ => norm_nonneg _) hr k hwindow (hω l hl).1).trans
      (div_le_div_of_nonneg_right (hω l hl).2 (by positivity))⟩

/-- Uniform decay of every order for the omitted Fourier coefficients
of the actual launched column at fractional count `l ∈ [0,1]`. -/
theorem visitFirstColumn_fourier_tail {χ : ℝ → ℝ}
    (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2)) (i : Fin 2) (k : ℕ) :
    ∃ C ≥ 0, ∀ l ∈ Icc (0 : ℝ) 1,
      Summable (fun q : ℤ => ‖visitFourierCoeff (fun u => IdleLaw.fractional χ l u i 0) q‖) ∧
      ∀ (window : Finset ℤ) {r : ℝ}, 0 < r →
        (∀ q ∉ window, r ≤ 1 + (q.natAbs : ℝ)) →
        (∑' q : {q : ℤ // q ∉ window},
          ‖visitFourierCoeff (fun u => IdleLaw.fractional χ l u i 0) q.val‖) ≤ C/r^k :=
  visitAngular_fourier_tail (visitFirstColumn_contDiff hχ i) (fun l k => visitFirstColumn_endpoint χ l i k) k

/-- The doubled-time last-turn symbol has uniform Fourier tails of
every order on fractional counts `l ∈ [0,1]`. -/
theorem visitLastTurn_fourier_tail {χ : ℝ → ℝ}
    (hχ : BH.step χ (Real.pi/2) (3*Real.pi/2)) (i : Fin 3) (j : Fin 2) (k : ℕ) :
    ∃ C ≥ 0, ∀ l ∈ Icc (0 : ℝ) 1,
      Summable (fun q : ℤ => ‖visitFourierCoeff (fun u => lastTurn χ l u i j) q‖) ∧
      ∀ (window : Finset ℤ) {r : ℝ}, 0 < r →
        (∀ q ∉ window, r ≤ 1 + (q.natAbs : ℝ)) →
        (∑' q : {q : ℤ // q ∉ window},
          ‖visitFourierCoeff (fun u => lastTurn χ l u i j) q.val‖) ≤ C/r^k :=
  visitAngular_fourier_tail (visitLastTurn_contDiff hχ i j) (fun l k => visitLastTurn_endpoint χ l i j k) k

/-- An absolutely summable angular series reconstructs the symbol
pointwise on the branch used by the physical circle resolution. -/
theorem visitFourier_hasSum {f : ℝ → ℂ} (hf : Continuous f) (hend : f (2*Real.pi) = f 0)
    (hs : Summable (fun q => ‖visitFourierCoeff f q‖)) {u : ℝ} (hu : u ∈ Ico 0 (2*Real.pi)) :
    HasSum (fun q : ℤ => visitFourierCoeff f q * cis ((q : ℝ)*u)) (f u) := by
  let T := 2*Real.pi
  have : Fact (0 < T) := ⟨visit_angle_pos⟩
  let F : C(AddCircle T, ℂ) := ⟨AddCircle.liftIco T 0 f,
    AddCircle.liftIco_zero_continuous hend.symm hf.continuousOn⟩
  have hcoeff (q : ℤ) : fourierCoeff F q = visitFourierCoeff f q := by
    change fourierCoeff (AddCircle.liftIco T 0 f) q = _
    rw [fourierCoeff_liftIco_eq]
    unfold visitFourierCoeff
    congr 1
    exact zero_add T
  have hsumF : Summable (fourierCoeff F) := hs.of_norm.congr (fun q => (hcoeff q).symm)
  have hseries := has_pointwise_sum_fourier_series_of_summable hsumF (u : AddCircle T)
  have hphase (q : ℤ) : fourier q (u : AddCircle T) = cis ((q : ℝ)*u) := by
    rw [fourier_coe_apply, cis]
    congr 1
    unfold T
    push_cast
    field_simp [show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
  have hval : F (u : AddCircle T) = f u := by
    change AddCircle.liftIco T 0 f (u : AddCircle T) = f u
    exact AddCircle.liftIco_coe_apply (by simpa only [zero_add] using hu)
  simpa only [hcoeff, hphase, hval, smul_eq_mul] using hseries

end QG.Scalar.Microscopic
