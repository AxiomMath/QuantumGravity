import QG.Scalar.BlackHoles.Records.Memory.CentralSpectrumRotation
import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralLoadSpectrum

/-! The weight bound of the physical load controls the full body density
and hence every eigenvalue of the input column Gram. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {s : ℕ}

private theorem loadCoeff_zero_schmidt (L : Load A i h d s ε δ)
    (v : Letters.E) (l : Fin L.old) (r : Fin (D d R s)) :
    L.coeff v l r 0 = ⟪ket r, L.W (schmidtSlice L.split (L.ψ v) (ket l))⟫_ℂ := by
  have hzero (j : Fin L.rem) : L.phaseAt 0 (ket j) = ket j := by
    have hdiag (m : Fin L.rem) : (diag m) (ket j) = if m = j then ket m else 0 := by
      rw [diag, mu_ket]
      split <;> simp_all
    simp only [Canonical.BH.Driven.Load.phaseAt, sum_apply, hdiag, zero_mul, cis,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcoord (j : Fin L.rem) :
      ⟪ket j, schmidtSlice L.split (L.ψ v) (ket l)⟫_ℂ =
        ⟪L.split.pair (ket l) (ket j), L.ψ v⟫_ℂ := by
    unfold schmidtSlice
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hsum : ∑ j : Fin L.rem, ⟪ket j, schmidtSlice L.split (L.ψ v) (ket l)⟫_ℂ • ket j =
      schmidtSlice L.split (L.ψ v) (ket l) :=
    (EuclideanSpace.basisFun (Fin L.rem) ℂ).sum_repr' _
  conv_rhs => rw [← hsum]
  simp only [Canonical.BH.Driven.Load.coeff, hzero, map_sum, map_smul, inner_sum, inner_smul_right, hcoord, mul_comm]

private theorem load_schmidt_test (L : Load A i h d s ε δ) (v : Letters.E) (y : (Dits L.rem).E) :
    (∑ l : Fin L.old, ‖⟪y, schmidtSlice L.split (L.ψ v) (ket l)⟫_ℂ‖ ^ 2) ≤
      ‖y‖ ^ 2 * (‖v‖ ^ 2 * Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2)) := by
  by_cases hv : v = 0
  · simp [hv, schmidtSlice]
  by_cases hy : y = 0
  · simp [hy]
  let u := NormedSpace.normalize v
  let z := NormedSpace.normalize y
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hv
  have hz : ‖z‖ = 1 := NormedSpace.norm_normalize hy
  have hunit := L.weight u z hu hz
  rw [schmidtSlice_read L.split (EuclideanSpace.basisFun (Fin L.old) ℂ), Complex.re_sum] at hunit
  have hev (a : (Dits L.rem).E) :
      (ev a (outer z z)).re = ‖⟪z, a⟫_ℂ‖ ^ 2 := by
    simp only [ev, ScalarModel.outer, InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm a z, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [hev] at hunit
  have hscale (l : Fin L.old) :
      ‖⟪y, schmidtSlice L.split (L.ψ v) (ket l)⟫_ℂ‖ ^ 2 =
        (‖y‖ ^ 2 * ‖v‖ ^ 2) * ‖⟪z, schmidtSlice L.split (L.ψ u) (ket l)⟫_ℂ‖ ^ 2 := by
    have hyz : (‖y‖ : ℂ) • z = y := by
      rw [Complex.coe_smul]
      exact NormedSpace.norm_smul_normalize _
    have hvu : (‖v‖ : ℂ) • u = v := by
      rw [Complex.coe_smul]
      exact NormedSpace.norm_smul_normalize _
    conv_lhs => rw [← hyz, ← hvu]
    simp only [schmidtSlice, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      mul_pow]
    ring
  simp_rw [hscale, ← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hunit (mul_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem load_schmidt_body_test (L : Load A i h d s ε δ)
    (v : Letters.E) (y : (Level d R s).E) :
    (∑ l : Fin L.old, ‖⟪y, L.W (schmidtSlice L.split (L.ψ v) (ket l))⟫_ℂ‖ ^ 2) ≤
      ‖y‖ ^ 2 * (‖v‖ ^ 2 * Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2)) := by
  let z := L.W.toContinuousLinearMap.adjoint y
  have hz : ‖z‖ ≤ ‖y‖ := calc
    _ ≤ ‖L.W.toContinuousLinearMap.adjoint‖ * ‖y‖ := L.W.toContinuousLinearMap.adjoint.le_opNorm y
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right
      (by simpa only [ContinuousLinearMap.adjoint.norm_map] using L.W.norm_toContinuousLinearMap_le)
      (norm_nonneg _)
    _ = _ := one_mul _
  simp_rw [show ∀ u : (Dits L.rem).E, ⟪y, L.W u⟫_ℂ = ⟪z, u⟫_ℂ from
    fun u => (ContinuousLinearMap.adjoint_inner_left L.W.toContinuousLinearMap u y).symm]
  exact (load_schmidt_test L v z).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))

private theorem centralLoad_mulVec_test (Q : Plan M A i h d ε C δ) {ι : Type} [Fintype ι]
    (v : ι → Letters.E) (hv : ‖centralIdleVector v‖ = 1) (y : (Level d R Q.start).E) :
    (∑ j, ‖((centralInputMatrix Q v)ᴴ *ᵥ (fun r => y r)) j‖ ^ 2) ≤
      ‖y‖ ^ 2 * Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2) := by
  have hentry (j : Fin Q.load.old × ι) :
      ((centralInputMatrix Q v)ᴴ *ᵥ (fun r => y r)) j =
        ⟪Q.load.W (schmidtSlice Q.load.split (Q.load.ψ (v j.2)) (ket j.1)), y⟫_ℂ := by
    let a := Q.load.W (schmidtSlice Q.load.split (Q.load.ψ (v j.2)) (ket j.1))
    change (∑ r : Fin (D d R Q.start), conj (Q.load.coeff (v j.2) j.1 r 0) * y r) = ⟪a, y⟫_ℂ
    rw [← (EuclideanSpace.basisFun (Fin (D d R Q.start)) ℂ).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    change conj (Q.load.coeff (v j.2) j.1 r 0) * y r = ⟪a, ket r⟫_ℂ * ⟪ket r, y⟫_ℂ
    rw [loadCoeff_zero_schmidt, ← inner_conj_symm a (ket r)]
    simp only [a, ket, EuclideanSpace.basisFun_inner]
  have hnorm : ∑ j, ‖v j‖ ^ 2 = 1 := by
    have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (centralIdleVector v)
    simpa [hv, centralIdleVector_apply, tsum_fintype, Real.rpow_natCast] using he.symm
  simp only [hentry, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, ‖y‖ ^ 2 * (‖v j‖ ^ 2 *
        Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [← inner_conj_symm y, RCLike.norm_conj] using load_schmidt_body_test Q.load (v j) y
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul, hnorm, one_mul]


private theorem column_mulVec_norm_sq {κ ι : Type} [Fintype κ] [Fintype ι]
    (X : Matrix κ ι ℂ) (y : κ → ℂ) :
    (∑ j, ‖(Xᴴ *ᵥ y) j‖ ^ 2) = (star y ⬝ᵥ ((X * Xᴴ) *ᵥ y)).re := by
  have hs := Matrix.star_mulVec Xᴴ y
  rw [Matrix.conjTranspose_conjTranspose] at hs
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hs]
  unfold dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (conj ((Xᴴ *ᵥ y) j) * (Xᴴ *ᵥ y) j).re
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Each eigenvalue of the actual input Gram satisfies the installed load's
weight bound, including coherent combinations of the old and idle axes. -/
theorem centralLoad_eigenvalues_weight (Q : Plan M A i h d ε C δ) {ι : Type} [Fintype ι]
    (v : ι → Letters.E) (hv : ‖centralIdleVector v‖ = 1) (j : Fin Q.load.old × ι) :
    let X := centralInputMatrix Q v
    let hX := Matrix.posSemidef_conjTranspose_mul_self X
    hX.isHermitian.eigenvalues j ≤
      Real.exp ((ε - Canonical.BH.oldEntropy B.pair F i 120) * R ^ 2) := by
  intro X hX
  let eigen := hX.isHermitian.eigenvalues
  change eigen j ≤ _
  have hj₀ : 0 ≤ eigen j := hX.eigenvalues_nonneg j
  by_cases hj : eigen j = 0
  · rw [hj]
    positivity
  have hjpos : 0 < eigen j := lt_of_le_of_ne hj₀ (Ne.symm hj)
  obtain ⟨Y, hY, hG⟩ := loadedColumn_diagonalGram X
  change Yᴴ * Y = @Matrix.diagonal _ _ (Classical.decEq _) _ (fun k => (eigen k : ℂ)) at hG
  let y : (Level d R Q.start).E := WithLp.toLp 2 (fun r => Y r j)
  have hmul (k : Fin Q.load.old × ι) :
      (Yᴴ *ᵥ (fun r => y r)) k = if k = j then (eigen k : ℂ) else 0 := by
    change (Yᴴ * Y) k j = _
    rw [hG]
    simp only [Matrix.diagonal, Matrix.of_apply]
  have hnorm : ‖y‖ ^ 2 = eigen j := by
    have he := congrArg Complex.re (congrFun (congrFun hG j) j)
    rw [@Matrix.diagonal_apply_eq _ _ (Classical.decEq _) _, Complex.ofReal_re,
      Matrix.mul_apply, Complex.re_sum] at he
    rw [PiLp.norm_sq_eq_of_L2]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans he
    change ‖Y r j‖ ^ 2 = (conj (Y r j) * Y r j).re
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have htest := centralLoad_mulVec_test Q v hv y
  change (∑ j, ‖(Xᴴ *ᵥ (fun r => y r)) j‖ ^ 2) ≤ _ at htest
  rw [column_mulVec_norm_sq X, ← hY, ← column_mulVec_norm_sq Y, hnorm] at htest
  simp only [hmul, apply_ite norm, norm_zero, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.norm_real,
    Real.norm_of_nonneg hj₀] at htest
  exact (le_of_mul_le_mul_left (show eigen j * eigen j ≤ eigen j * _ by simpa only [pow_two] using htest) hjpos)


/-- The actual admitted spectrum obeys the incoming rank and eigenvalue
prices. No choice of old or idle coordinates is required. -/
theorem centralLoad_eigenSpectrumBounds (Q : Plan M A i h d ε C δ)
    (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1) :
    let X := centralInputMatrix Q v
    let hX := Matrix.posSemidef_conjTranspose_mul_self X
    let p := hX.isHermitian.eigenvalues
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      OldColumnSpectrumBounds p (R ^ 2 * Canonical.BH.oldEntropy B.pair F i 120)
        (ε * R ^ 2 + Real.log 3) (ε * R ^ 2) := by
  intro X hX p
  have htrace := congrArg Complex.re hX.isHermitian.trace_eq_sum_eigenvalues
  change (Xᴴ * X).trace.re = (∑ j, (p j : ℂ)).re at htrace
  rw [centralInputMatrix_trace Q v hv, Complex.one_re, Complex.re_sum] at htrace
  simp only [Complex.ofReal_re] at htrace
  let S := Finset.univ.filter fun j => p j ≠ 0
  have hS : 0 < S.card := Finset.card_pos.mpr (by
    by_contra hn
    have hzero (j : Fin Q.load.old × Fin 3) : p j = 0 := by
      by_contra hne
      exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    simp only [hzero, Finset.sum_const_zero] at htrace
    exact one_ne_zero htrace)
  have hcard : S.card ≤ Q.load.old * 3 := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ S
  have hold : 0 < Q.load.old := by
    by_contra! hh
    simp only [Nat.eq_zero_of_le_zero hh, zero_mul] at hcard
    exact (not_le_of_gt hS) hcard
  refine ⟨hX.eigenvalues_nonneg, htrace.symm, ?_, fun j => ?_⟩
  · calc
      _ ≤ Real.log ((Q.load.old : ℝ) * 3) :=
        Real.log_le_log (Nat.cast_pos.mpr hS) (by exact_mod_cast hcard)
      _ = Real.log Q.load.old + Real.log 3 :=
        Real.log_mul (Nat.cast_ne_zero.mpr hold.ne') (by norm_num)
      _ ≤ _ := by
        have hcost := (le_max_left (Real.log Q.load.old) (Real.log Q.load.rem)).trans Q.load.cost
        linarith only [hcost]
  · refine (centralLoad_eigenvalues_weight Q v hv j).trans_eq ?_
    congr 1
    ring

end QG.Scalar.Records
