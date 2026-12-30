import QG.Scalar.BlackHoles.Records.Memory.EntropyPurity
import QG.Scalar.BlackHoles.Records.Memory.EntropyIso
import QG.Scalar.BlackHoles.Records.Histories.Mixer

/-! Pinching by a partition of a finite orthonormal basis costs at most the logarithm of the number of labels. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records

open QG.ScalarModel QG.Recognition QG.Witness InnerProductSpace

private def pinchingAngle {m : ℕ} (i k : Fin m) : ℝ :=
  2 * Real.pi * i.val * ((k.val : ℝ) + 1) / m

private def pinchingPhase {m : ℕ} (i k : Fin m) : ℂ := cis (pinchingAngle i k)

private theorem norm_pinchingPhase {m : ℕ} (i k : Fin m) : ‖pinchingPhase i k‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem sum_pinchingPhase {m : ℕ} (hm : 0 < m) (i j : Fin m) :
    (∑ k : Fin m, pinchingPhase i k * conj (pinchingPhase j k)) =
      if i = j then (m : ℂ) else 0 := by
  let e : ℤ := (i.val : ℤ) - (j.val : ℤ)
  have he (k : Fin m) : pinchingPhase i k * conj (pinchingPhase j k) =
      cis (2 * Real.pi * (e : ℝ) * ((k.val : ℝ) + 1) / m) := by
    simp only [pinchingPhase, cis, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add, pinchingAngle, e]
    congr 1
    push_cast
    ring
  have hd : (m : ℤ) ∣ e ↔ i = j := by
    constructor
    · intro h
      have hi : (i.val : ℤ) < (m : ℤ) := by exact_mod_cast i.isLt
      have hj : (j.val : ℤ) < (m : ℤ) := by exact_mod_cast j.isLt
      have habs : |e| < (m : ℤ) := by dsimp [e]; exact abs_lt.mpr ⟨by omega, by omega⟩
      have hz := Int.eq_zero_of_abs_lt_dvd h habs
      apply Fin.ext
      dsimp [e] at hz
      omega
    · rintro rfl
      simp [e]
  simp_rw [he]
  simp only [sum_fourier_character hm e, hd]

section Basis

variable {H : Hilbert} {ι : Type*} [Fintype ι]
variable (b : OrthonormalBasis ι ℂ H.E)

private def diagonalPhaseLinear (u : ι → ℂ) : H.E →ₗ[ℂ] H.E :=
  b.toBasis.constr ℂ fun i => u i • b i

private theorem diagonalPhaseLinear_apply (u : ι → ℂ) (i : ι) :
    diagonalPhaseLinear b u (b i) = u i • b i := b.toBasis.constr_basis ℂ _ i

private def diagonalPhaseIso (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) : Iso H H := by
  have h : Orthonormal ℂ (fun i => diagonalPhaseLinear b u (b i)) := by
    constructor
    · intro i
      change ‖diagonalPhaseLinear b u (b i)‖ = 1
      rw [diagonalPhaseLinear_apply, norm_smul, hu, b.norm_eq_one, mul_one]
    · intro i j hij
      change ⟪diagonalPhaseLinear b u (b i), diagonalPhaseLinear b u (b j)⟫_ℂ = 0
      rw [diagonalPhaseLinear_apply, diagonalPhaseLinear_apply, inner_smul_left, inner_smul_right,
        b.inner_eq_zero hij, mul_zero, mul_zero]
  exact (diagonalPhaseLinear b u).isometryOfOrthonormal (v := b.toBasis) b.orthonormal h

private theorem diagonalPhaseIso_coord (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (i : ι) (x : H.E) :
    ⟪b i, diagonalPhaseIso b u hu x⟫_ℂ = u i * ⟪b i, x⟫_ℂ := by
  change ⟪b i, diagonalPhaseLinear b u x⟫_ℂ = _
  conv_lhs => rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, diagonalPhaseLinear_apply, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single i]
  · rw [b.inner_eq_one, mul_one, mul_comm]
  · intro j _ hji
    rw [b.inner_eq_zero (Ne.symm hji), mul_zero, mul_zero]
  · simp

private def isoPushedState (V : Iso H H) (ρ : State H) : State H :=
  ⟨fun n => V (ρ.vec n), by simpa only [V.norm_map] using ρ.trace_one⟩

private theorem isoPushedState_reduced (V : Iso H H) (ρ : State H) :
    Reduced (isometry V) ρ (isoPushedState V ρ) :=
  fun T => (sandwichSum ρ V.toContinuousLinearMap T).tsum_eq

private theorem diagonalPhase_density_entry (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1)
    (ρ : State H) (i j : ι) :
    ⟪b i, densityOperator (isoPushedState (diagonalPhaseIso b u hu) ρ) (b j)⟫_ℂ =
      (u i * conj (u j)) * ⟪b i, densityOperator ρ (b j)⟫_ℂ := by
  rw [densityOperator_entry, densityOperator_entry]
  simp only [Density.read, isoPushedState, outer, inner_right_rankOne_apply, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← inner_conj_symm (diagonalPhaseIso b u hu (ρ.vec n)) (b j),
    diagonalPhaseIso_coord, diagonalPhaseIso_coord, map_mul, inner_conj_symm]
  ring

private theorem read_eq_of_density_entries (ρ σ : State H)
    (he : ∀ i j, ⟪b i, densityOperator ρ (b j)⟫_ℂ = ⟪b i, densityOperator σ (b j)⟫_ℂ)
    (T : Op H) : ρ.read T = σ.read T := by
  have hD : (densityOperator ρ).toLinearMap = (densityOperator σ).toLinearMap := by
    apply b.toBasis.ext
    intro j
    apply b.repr.injective
    ext i
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact he i j
  have hr (x y : H.E) : ρ.read (outer x y) = σ.read (outer x y) := by
    rw [← densityOperator_entry, ← densityOperator_entry]
    exact congrArg (fun D : H.E →ₗ[ℂ] H.E => ⟪y, D x⟫_ℂ) hD
  refine (testSquares σ.trace_one.summable ρ.trace_one.summable (fun x y => ?_) T).tsum_eq
  have h := readSum ρ (outer x y)
  rwa [hr x y] at h

/-- A partition of an orthonormal basis into `m` labels induces a state whose
density matrix retains exactly the same-label entries. Its entropy increases
by at most `log m`. Empty labels are allowed. -/
theorem entropy_pinching_exists {m : ℕ} (hm : 0 < m) (label : ι → Fin m) (ρ : State H) :
    ∃ τ : State H,
      (∀ i j, ⟪b i, densityOperator τ (b j)⟫_ℂ =
        if label i = label j then ⟪b i, densityOperator ρ (b j)⟫_ℂ else 0) ∧
      entropy ρ ≤ entropy τ ∧ entropy τ ≤ entropy ρ + Real.log m := by
  let : FiniteDimensional ℂ H.E := b.toBasis.finiteDimensional_of_finite
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let u (k : Fin m) (i : ι) := pinchingPhase (label i) k
  let U (k : Fin m) := diagonalPhaseIso b (u k) fun i => norm_pinchingPhase (label i) k
  let σ (k : Fin m) := isoPushedState (U k) ρ
  let p (_ : Fin m) : ℝ := (m : ℝ)⁻¹
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp (k : Fin m) : 0 ≤ p k := inv_nonneg.mpr hmR.le
  have hp₁ : ∑ k, p k = 1 := by simp [p, Fintype.card_fin, hmR.ne']
  obtain ⟨τ, hτ, hlo, hhi⟩ := finite_mixture Finset.univ σ p (fun k _ => hp k) hp₁
  have hσ (k : Fin m) : entropy (σ k) = entropy ρ := by
    exact congrArg ENNReal.toReal (vonNeumann_isometry (U k) (isoPushedState_reduced (U k) ρ))
  have hmean : ∑ k, p k * entropy (σ k) = entropy ρ := by
    simp only [hσ, ← Finset.sum_mul, hp₁, one_mul]
  have hlabel : ∑ k, entropyWeight (p k) ≤ Real.log m := by
    simpa only [Fintype.card_fin] using entropy_le_log_card p hp hp₁
  refine ⟨τ, fun i j => ?_, hmean ▸ hlo, hhi.trans ?_⟩
  · rw [densityOperator_entry, hτ]
    calc
      _ = (m : ℂ)⁻¹ * (∑ k, pinchingPhase (label i) k * conj (pinchingPhase (label j) k)) *
          ⟪b i, densityOperator ρ (b j)⟫_ℂ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := diagonalPhase_density_entry b (u k) (fun l => norm_pinchingPhase (label l) k) ρ i j
        change (p k : ℂ) * (σ k).read (outer (b j) (b i)) = _
        rw [← densityOperator_entry, show ⟪b i, densityOperator (σ k) (b j)⟫_ℂ = _ from hk]
        simp only [p, Complex.ofReal_inv, Complex.ofReal_natCast, u]
        ring
      _ = _ := by
        rw [sum_pinchingPhase hm]
        by_cases h : label i = label j
        · simp [h, Nat.cast_ne_zero.mpr hm.ne']
        · simp [h]
  · exact hmean ▸ add_le_add_right hlabel (entropy ρ)

/-- Any state with the pinched entries obeys the same entropy bound. -/
theorem entropy_pinching {m : ℕ} (hm : 0 < m) (label : ι → Fin m) (ρ τ : State H)
    (hτ : ∀ i j, ⟪b i, densityOperator τ (b j)⟫_ℂ =
      if label i = label j then ⟪b i, densityOperator ρ (b j)⟫_ℂ else 0) :
    0 ≤ entropy τ - entropy ρ ∧ entropy τ - entropy ρ ≤ Real.log m := by
  let : FiniteDimensional ℂ H.E := b.toBasis.finiteDimensional_of_finite
  obtain ⟨σ, hσ, hlo, hhi⟩ := entropy_pinching_exists b hm label ρ
  have hr := read_eq_of_density_entries b τ σ fun i j => (hτ i j).trans (hσ i j).symm
  obtain ⟨c, q, hq, hq₁, hs⟩ := finiteSpectral σ
  have h := entropyRead_unique (finiteEntropy τ)
    (entropy_spectral τ c q hq hq₁ fun T => (hr T).trans (hs T))
  have he := h.trans (entropyRead_unique (finiteEntropy σ) (entropy_spectral σ c q hq hq₁ hs)).symm
  rw [he]
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add'.mpr hhi⟩

end Basis

section MatrixPinching

variable {ι : Type} [Fintype ι] {m : ℕ}

/-- Retain the matrix entries within each label of the partition. -/
def pinchMatrix (label : ι → Fin m) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if label i = label j then A i j else 0

theorem pinchMatrix_trace (label : ι → Fin m) (A : Matrix ι ι ℂ) :
    (pinchMatrix label A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, pinchMatrix, Matrix.of_apply, ite_true]

/-- A partition preserves positive semidefiniteness by summing the compressions
to its coordinate blocks. -/
theorem pinchMatrix_posSemidef (label : ι → Fin m) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (pinchMatrix label A).PosSemidef := by
  let P (k : Fin m) : Matrix ι ι ℂ := Matrix.diagonal fun i => if label i = k then 1 else 0
  have hP (k : Fin m) : (P k)ᴴ = P k := by
    dsimp only [P]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : label i = k <;> simp [hi]
  have he (k : Fin m) (i j : ι) : (P k * A * (P k)ᴴ) i j =
      if label i = k ∧ label j = k then A i j else 0 := by
    rw [hP]
    dsimp only [P]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : label i = k <;> by_cases hj : label j = k <;> simp [hi, hj]
  have hs : (∑ k, P k * A * (P k)ᴴ) = pinchMatrix label A := by
    ext i j
    simp only [Matrix.sum_apply, he, pinchMatrix, Matrix.of_apply]
    by_cases h : label i = label j
    · simp [← h]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun k _ => ?_
      exact ite_eq_right fun hk => h (hk.1.trans hk.2.symm)
  rw [← hs]
  exact Matrix.posSemidef_sum Finset.univ (fun k _ => hA.mul_mul_conjTranspose_same (P k))

variable [DecidableEq ι]

private theorem euclidean_matrix_entry (A : Matrix ι ι ℂ) (i j : ι) :
    ⟪ket i, Matrix.toEuclideanLin A (ket j)⟫_ℂ = A i j := by
  let b := EuclideanSpace.basisFun ι ℂ
  change ⟪b i, Matrix.toLin b.toBasis b.toBasis A (b j)⟫_ℂ = _
  rw [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]
  change b.toBasis.repr (Matrix.toLin b.toBasis b.toBasis A (b.toBasis j)) i = A i j
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]

private theorem normalizedPSDState_entry (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hw : 0 < A.trace.re) (i j : ι) :
    ⟪ket i, densityOperator (normalizedPSDState A hA hw) (ket j)⟫_ℂ =
      (A.trace.re : ℂ)⁻¹ * A i j := by
  change ⟪ket i, (densityOperator (normalizedPSDState A hA hw)).toLinearMap (ket j)⟫_ℂ = _
  rw [normalizedPSDState_densityOperator, euclidean_matrix_entry]
  rfl

/-- Positive semidefinite matrices, including retained Grams, obey the entropy
bound after normalization by their common positive trace. -/
theorem entropy_normalizedPSD_pinching (hm : 0 < m) (label : ι → Fin m)
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hw : 0 < A.trace.re) :
    let ρ := normalizedPSDState A hA hw
    let τ := normalizedPSDState (pinchMatrix label A) (pinchMatrix_posSemidef label hA)
      (by rwa [pinchMatrix_trace])
    0 ≤ entropy τ - entropy ρ ∧ entropy τ - entropy ρ ≤ Real.log m := by
  intro ρ τ
  apply entropy_pinching (H := Register ι) (EuclideanSpace.basisFun ι ℂ) hm label ρ τ
  intro i j
  change ⟪ket i, densityOperator τ (ket j)⟫_ℂ =
    if label i = label j then ⟪ket i, densityOperator ρ (ket j)⟫_ℂ else 0
  dsimp only [ρ, τ]
  rw [normalizedPSDState_entry, normalizedPSDState_entry, pinchMatrix_trace]
  by_cases h : label i = label j <;> simp [pinchMatrix, h]

/-- A retained column with positive weight may be grouped by any partition of
its column indices, at an entropy cost of at most `log m`. -/
theorem entropy_normalizedGram_pinching {κ : Type*} [Fintype κ]
    (hm : 0 < m) (label : ι → Fin m) (C : Matrix κ ι ℂ) (hw : 0 < (Cᴴ * C).trace.re) :
    let G := Cᴴ * C
    let ρ := normalizedPSDState G (Matrix.posSemidef_conjTranspose_mul_self C) hw
    let τ := normalizedPSDState (pinchMatrix label G)
      (pinchMatrix_posSemidef label (Matrix.posSemidef_conjTranspose_mul_self C))
      (by rwa [pinchMatrix_trace])
    0 ≤ entropy τ - entropy ρ ∧ entropy τ - entropy ρ ≤ Real.log m :=
  entropy_normalizedPSD_pinching hm label _ _ hw

end MatrixPinching


end QG.Scalar.Records
