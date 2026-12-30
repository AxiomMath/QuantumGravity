import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMeasurementChannel
import QG.Scalar.Measurements.NullFaces.Operators.FaceCompression
import QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter
import QG.Witness.Reached

/-! The finite-rank converse for the original reliable decoder. -/

noncomputable section

open scoped Classical ComplexOrder InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm QG.Witness QG.Recognition QG.Scalar.Integration QG.Scalar.Records
open private measurementSqrt_inner from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMeasurementChannel
open private faceWriter_norm_sq faceWriter_amplified_mass from QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter

variable {H : Hilbert} {M : Algebra H} {n d : ℕ}

private theorem effect_le_one (D : Measurement H M n) (i : Fin n) : D.effect i ≤ 1 := by
  rw [← D.complete, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => D.positive j)

private theorem norm_measurementSqrt_le (D : Measurement H M n) (i : Fin n) (v : H.E) :
    ‖CFC.sqrt (D.effect i) v‖ ≤ ‖v‖ := by
  have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (sub_nonneg.mpr (effect_le_one D i))).re_inner_nonneg_right v
  simp only [sub_apply, one_apply_eq_self, inner_sub_right] at h
  rw [← measurementSqrt_inner D i v, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  change 0 ≤ (((‖v‖ : ℂ) ^ 2) - ((‖CFC.sqrt (D.effect i) v‖ : ℂ) ^ 2)).re at h
  have h' : 0 ≤ ‖v‖ ^ 2 - ‖CFC.sqrt (D.effect i) v‖ ^ 2 := by
    simpa only [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] using h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp h')

private theorem stock_norm_one (ρ : State H) : ‖faceDensityVector ρ‖ = 1 := by
  have h : ‖faceDensityVector ρ‖ ^ 2 = 1 :=
    (idleSquare (faceDensityVector ρ)).tsum_eq.symm.trans ρ.trace_one.tsum_eq
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [one_pow] using h

private theorem acceptedStock_norm_sq (D : Measurement H M n) (ρ : State H) (i : Fin n) :
    ‖amplify ℕ (CFC.sqrt (D.effect i)) (faceDensityVector ρ)‖ ^ 2 =
      probability ρ (D.effect i) := by
  rw [faceWriter_norm_sq, (CFC.sqrt_nonneg (D.effect i)).isSelfAdjoint.adjoint_eq]
  change (ρ.read (CFC.sqrt (D.effect i) * CFC.sqrt (D.effect i))).re = _
  rw [CFC.sqrt_mul_sqrt_self _ (D.positive i)]
  rfl

private theorem retainedStock_norm_sq (D : Measurement H M n) (V : Iso (Dits d) H)
    (ρ : State H) (i : Fin n) :
    ‖amplify ℕ (CFC.sqrt (D.effect i) * projector V) (faceDensityVector ρ)‖ ^ 2 ≤
      ∑ j : Fin d, ‖CFC.sqrt (D.effect i) (V (ket j))‖ ^ 2 := by
  let T : Between (Dits d) H := (CFC.sqrt (D.effect i)).comp V.toContinuousLinearMap
  let A : Between H (Dits d) := V.toContinuousLinearMap.adjoint
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  have hTA : T.comp A = CFC.sqrt (D.effect i) * projector V := by
    ext v
    rfl
  have hA : ‖A‖ ≤ 1 := by
    have h := ContinuousLinearMap.adjoint.norm_map V.toContinuousLinearMap
    exact h.le.trans V.norm_toContinuousLinearMap_le
  have hNorm : ‖amplify ℕ (T.comp A) (faceDensityVector ρ)‖ ≤ columnNorm b T := by
    calc
      _ ≤ ‖amplify ℕ (T.comp A)‖ * ‖faceDensityVector ρ‖ := (amplify ℕ (T.comp A)).le_opNorm _
      _ ≤ ‖T.comp A‖ := by rw [stock_norm_one, mul_one]; exact amplifyBound ℕ _
      _ ≤ ‖T‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le T A
      _ ≤ ‖T‖ := mul_le_of_le_one_right (norm_nonneg _) hA
      _ ≤ _ := norm_le_columns b T
  rw [← hTA]
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem sum_measurement_norm_sq (D : Measurement H M n) (V : Iso (Dits d) H) :
    (∑ i : Fin n, ∑ j : Fin d, ‖CFC.sqrt (D.effect i) (V (ket j))‖ ^ 2) = d := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j : Fin d, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      let v := V (ket j)
      have hv : ‖v‖ = 1 := (V.norm_map _).trans ((EuclideanSpace.basisFun (Fin d) ℂ).norm_eq_one j)
      have h (i : Fin n) : ‖CFC.sqrt (D.effect i) v‖ ^ 2 = (⟪v, D.effect i v⟫_ℂ).re := by
        rw [← measurementSqrt_inner D i v, inner_self_eq_norm_sq_to_K]
        change _ = ((‖CFC.sqrt (D.effect i) v‖ : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      change ∑ i, ‖CFC.sqrt (D.effect i) v‖ ^ 2 = 1
      simp_rw [h]
      rw [← Complex.re_sum, ← inner_sum, ← sum_apply, D.complete,
        one_apply_eq_self, inner_self_eq_norm_sq_to_K]
      change ((‖v‖ : ℂ) ^ 2).re = 1
      rw [← Complex.ofReal_pow, Complex.ofReal_re, hv, one_pow]
    _ = d := by simp

private theorem sum_norm_minkowski {E : Type*} [SeminormedAddCommGroup E]
    (u v : Fin n → E) :
    Real.sqrt (∑ i, ‖u i + v i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖u i‖ ^ 2) + Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)).trans ?_
  apply (Real.sqrt_le_left (by positivity)).mpr
  simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  nlinarith [Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖u i‖)),
    Real.sq_sqrt (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖v i‖))]

/-- Split each original normal letter across the same finite-rank
projection. The unconditioned success amplitude pays the square root
of the original mean discarded probability and the rank-to-size ratio. -/
theorem oneDateReliable_success_rank (D : Measurement H M n) (V : Iso (Dits d) H)
    (ρ : Fin n → State H) :
    Real.sqrt ((∑ i, probability (ρ i) (D.effect i)) / n) ≤
      Real.sqrt ((∑ i, probability (ρ i) (1 - projector V)) / n) + Real.sqrt ((d : ℝ) / n) := by
  let P := projector V
  let A (i : Fin n) := CFC.sqrt (D.effect i)
  let u (i : Fin n) := amplify ℕ (A i * P) (faceDensityVector (ρ i))
  let v (i : Fin n) := amplify ℕ (A i * (1-P)) (faceDensityVector (ρ i))
  have hSum (i : Fin n) : u i + v i = amplify ℕ (A i) (faceDensityVector (ρ i)) := by
    apply lp.ext
    funext j
    change A i (P ((ρ i).vec j)) + A i (((ρ i).vec j) - P ((ρ i).vec j)) = _
    rw [← map_add, add_comm, sub_add_cancel]
    rfl
  have hTail (i : Fin n) : ‖v i‖ ^ 2 ≤ probability (ρ i) (1-P) := by
    have hNorm : ‖v i‖ ≤ ‖amplify ℕ (1-P) (faceDensityVector (ρ i))‖ := by
      apply lp.norm_mono (by norm_num)
      exact fun j => norm_measurementSqrt_le D i ((1-P) ((ρ i).vec j))
    change ‖v i‖ ^ 2 ≤ ((ρ i).read (1 - projector V)).re
    rw [← faceInputTail_eq, faceWriter_amplified_mass]
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hBound : Real.sqrt (∑ i, probability (ρ i) (D.effect i)) ≤
      Real.sqrt (∑ i, probability (ρ i) (1-P)) + Real.sqrt d := by
    have hAccept (i : Fin n) : ‖u i + v i‖ ^ 2 = probability (ρ i) (D.effect i) :=
      (congrArg (fun z : Idle H ℕ => ‖z‖ ^ 2) (hSum i)).trans (acceptedStock_norm_sq D (ρ i) i)
    have h := sum_norm_minkowski u v
    simp_rw [hAccept] at h
    refine h.trans ((add_le_add
      (Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => retainedStock_norm_sq D V (ρ i) i).trans_eq
        (sum_measurement_norm_sq D V)))
      (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hTail i))).trans_eq (add_comm ..))
  have hTail₀ : 0 ≤ ∑ i, probability (ρ i) (1 - P) :=
    Finset.sum_nonneg fun i _ => (sq_nonneg _).trans (hTail i)
  have hSuccess₀ : 0 ≤ ∑ i, probability (ρ i) (D.effect i) := Finset.sum_nonneg fun i _ => by
    rw [← acceptedStock_norm_sq D]
    positivity
  rw [Real.sqrt_div hSuccess₀, Real.sqrt_div hTail₀, Real.sqrt_div (Nat.cast_nonneg d), ← add_div]
  exact div_le_div_of_nonneg_right hBound (Real.sqrt_nonneg _)

/-- A fixed gap between the measured success and mean rejected mass
adds only a fixed logarithmic penalty to the retained log rank. -/
theorem oneDateReliable_log_le_of_rank (D : Measurement H M n) (V : Iso (Dits d) H)
    (ρ : Fin n → State H) (hn : 0 < n) {q r : ℝ} (hr : 0 ≤ r) (hgap : r < q)
    (hSucc : q ≤ (∑ i, probability (ρ i) (D.effect i)) / n)
    (hTail : (∑ i, probability (ρ i) (1 - projector V)) / n ≤ r) :
    Real.log n ≤ Real.log d - 2 * Real.log (Real.sqrt q - Real.sqrt r) := by
  have hδ : 0 < Real.sqrt q - Real.sqrt r := sub_pos.mpr ((Real.sqrt_lt_sqrt_iff hr).mpr hgap)
  have h := (Real.sqrt_le_sqrt hSucc).trans ((oneDateReliable_success_rank D V ρ).trans
    (add_le_add_left (Real.sqrt_le_sqrt hTail) _))
  have hPow := pow_le_pow_left₀ hδ.le (sub_le_iff_le_add.mpr (h.trans_eq (add_comm ..))) 2
  rw [Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) / n)] at hPow
  have hRatio := sq_pos_of_pos hδ
  have hRank : 0 < (d : ℝ) := by
    by_contra! h₀
    have hz : (d : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg h₀ (Nat.cast_nonneg n)
    exact (hRatio.trans_le (hPow.trans hz)).false
  have hLog := Real.log_le_log hRatio hPow
  rw [Real.log_pow, Real.log_div hRank.ne' (Nat.cast_pos.mpr hn).ne'] at hLog
  norm_num at hLog
  linarith

end QG.Scalar.Laboratory
