import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRareWitness
import QG.Witness.Ports
import QG.Witness.Split

/-! The normal channel associated with the original accessible measurement. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Recognition

variable {H E : Hilbert} {M : Algebra H} {n : ℕ}

private def measurementBranch (D : Measurement H M n) (J : Split H (Dits n) E)
    (i : Fin n) : Between H E :=
  (pairWith J (ket i)).comp (CFC.sqrt (D.effect i))

private theorem measurementSqrt_inner (D : Measurement H M n) (i : Fin n) (v : H.E) :
    ⟪CFC.sqrt (D.effect i) v, CFC.sqrt (D.effect i) v⟫_ℂ = ⟪v, D.effect i v⟫_ℂ := by
  have hs : (CFC.sqrt (D.effect i)).adjoint = CFC.sqrt (D.effect i) :=
    (CFC.sqrt_nonneg (D.effect i)).isSelfAdjoint.adjoint_eq
  rw [← ContinuousLinearMap.adjoint_inner_right, hs, ← mul_apply_eq_comp,
    CFC.sqrt_mul_sqrt_self _ (D.positive i)]

private theorem measurementBranch_mass (D : Measurement H M n) (J : Split H (Dits n) E)
    (v : H.E) : (∑ i, ‖measurementBranch D J i v‖ ^ 2) = ‖v‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have hInner {K : Hilbert} (x : K.E) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x,x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  simp_rw [hInner]
  change (∑ i, ⟪J.pair (CFC.sqrt (D.effect i) v) (ket i),
    J.pair (CFC.sqrt (D.effect i) v) (ket i)⟫_ℂ) = ⟪v,v⟫_ℂ
  have hket (i : Fin n) : ⟪(ket i : (Dits n).E),ket i⟫_ℂ = 1 :=
    (EuclideanSpace.basisFun (Fin n) ℂ).inner_eq_one i
  simp_rw [J.inner, hket, mul_one, measurementSqrt_inner]
  rw [← inner_sum, ← sum_apply, D.complete, one_apply_eq_self]

private def measurementStack (D : Measurement H M n) (J : Split H (Dits n) E) :
    H.E →L[ℂ] Idle E (Fin n) :=
  stack (measurementBranch D J) (fun _ => Summable.of_finite)
    (fun v => by rw [tsum_fintype, measurementBranch_mass])

private def measurementJoint (D : Measurement H M n) (J : Split H (Dits n) E) :
    Channel H E where
  toOperation := dilation (measurementStack D J) (stackBound _ _ _)
  total := by
    apply operatorDiag
    intro v
    change ⟪v, dilatedPull (measurementStack D J) 1 v⟫_ℂ = ⟪v, (1 : Op H) v⟫_ℂ
    have h := (dilatedPair (measurementStack D J) 1 v v).tsum_eq
    change (∑' i, ⟪measurementBranch D J i v, (1 : Op E) (measurementBranch D J i v)⟫_ℂ) =
      ⟪v, dilatedPull (measurementStack D J) 1 v⟫_ℂ at h
    rw [← h, tsum_fintype]
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast measurementBranch_mass D J v

/-- The finite normal measurement channel keeps the original accessible
effects and writes their classical outcomes into the canonical register. -/
def measurementChannel (D : Measurement H M n) (J : Split H (Dits n) E) :
    Channel H (Dits n) where
  toOperation := feed (measurementJoint D J) J.right.toOperation
  total := by
    change (measurementJoint D J).pull (J.right.pull 1) = 1
    rw [J.right.total, (measurementJoint D J).total]

theorem measurementChannel_pull (D : Measurement H M n) (J : Split H (Dits n) E)
    (T : Op (Dits n)) :
    (measurementChannel D J).pull T = ∑ i, ⟪ket i, T (ket i)⟫_ℂ • D.effect i := by
  apply operatorDiag
  intro v
  change ⟪v, dilatedPull (measurementStack D J) (J.right.pull T) v⟫_ℂ =
    ⟪v, (∑ i, ⟪ket i, T (ket i)⟫_ℂ • D.effect i) v⟫_ℂ
  rw [← (dilatedPair (measurementStack D J) (J.right.pull T) v v).tsum_eq, tsum_fintype,
    sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪J.pair (CFC.sqrt (D.effect i) v) (ket i),
    J.right.pull T (J.pair (CFC.sqrt (D.effect i) v) (ket i))⟫_ℂ =
    ⟪v, (⟪ket i, T (ket i)⟫_ℂ • D.effect i) v⟫_ℂ
  rw [J.second, J.inner, measurementSqrt_inner, smul_apply, inner_smul_right, mul_comm]

theorem measurementChannel_access (D : Measurement H M n) (J : Split H (Dits n) E)
    (N : Algebra H) (hM : M = commutant N) :
    Accessible M (measurementChannel D J).pull := by
  intro T
  subst M
  rw [measurementChannel_pull]
  intro A hA
  apply Commute.sum_left
  intro i _
  have hi : D.effect i ∈ commutant N := D.access i
  exact (hi A hA).smul_left _

end QG.Scalar.Laboratory
