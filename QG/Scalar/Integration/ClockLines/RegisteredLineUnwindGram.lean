import QG.Scalar.Integration.ClockLines.RegisteredLineUnwind

/-! The exact age Gram of the unplaced line read. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Recognition

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem inner_of_norm (R : completedHilbert.E →L[ℂ] E) (P : Op completedHilbert)
    (hR : ∀ w, ‖R w‖ = ‖P w‖) (u v : completedHilbert.E) :
    ⟪R u, R v⟫_ℂ = ⟪P u, P v⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (R u) (R v),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (P u) (P v)]
  simp only [← map_smul, ← map_add, ← map_sub, hR]

private theorem projection_inner (P : Op completedHilbert) (hP : IsStarProjection P)
    (u v : completedHilbert.E) : ⟪P u, P v⟫_ℂ = ⟪u, P v⟫_ℂ := by
  rw [← P.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]
  exact congrArg (fun z => ⟪u, z⟫_ℂ) (DFunLike.congr_fun hP.isIdempotentElem.eq v)

private theorem forward_star_mul (t e : ℝ) :
    star (forward 1 t e) * forward 1 t e = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, forwardNorm]
  norm_num

/-- The original and added reads retain the Gram on the complement of the
negative summand, with the exact speed factor at every age. -/
theorem lineUnwind_gram (s : Schedule) (j : ℕ) (C : Spectrum completedHilbert)
    (P A N : Op completedHilbert) (hP : IsStarProjection P) (hA : IsStarProjection A)
    (hN : IsStarProjection N) (hSum : P + A + N = 1)
    (hComm : ∀ t : ℝ, Commute (C.bounded (forward 1 (-t))) P)
    (R D : completedHilbert.E →L[ℂ] E)
    (hR : ∀ w, ‖R w‖ = ‖P w‖) (hD : ∀ w, ‖D w‖ = ‖A w‖)
    (hRD : ∀ u v, ⟪R u, D v⟫_ℂ = 0) (u v : completedHilbert.E) (t : ℝ) :
    ⟪lineUnwind s j C R D u t, lineUnwind s j C R D v t⟫_ℂ =
      (clockSpeed s j : ℂ) * (⟪u, v⟫_ℂ - ⟪N u, N v⟫_ℂ) := by
  let U := C.bounded (forward 1 (-t))
  let k := forward 1 (-t) (r j)
  have hU (a b : completedHilbert.E) : ⟪U a, U b⟫_ℂ = ⟪a, b⟫_ℂ := by
    have hphase : star (forward 1 (-t)) * forward 1 (-t) = (1 : ℝ → ℂ) :=
      funext (forward_star_mul (-t))
    change ⟪C.bounded (forward 1 (-t)) a, C.bounded (forward 1 (-t)) b⟫_ℂ = _
    rw [boundedPair C (forwardBB 1 (-t)) (forwardBB 1 (-t)), hphase, boundedOne]
  have hComm' (a : completedHilbert.E) : P (U a) = U (P a) :=
    (DFunLike.congr_fun (hComm t).eq a).symm
  have hOriginal : ⟪R (U u), R (U v)⟫_ℂ = ⟪P u, P v⟫_ℂ := by
    rw [inner_of_norm R P hR, hComm', hComm', hU]
  have hAdded : ⟪k • D u, k • D v⟫_ℂ = ⟪A u, A v⟫_ℂ := by
    have hk : (starRingEnd ℂ) k * k = 1 := forward_star_mul (-t) (r j)
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hk, one_mul, inner_of_norm D A hD]
  have hDR (a b : completedHilbert.E) : ⟪D a, R b⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hRD, map_zero]
  have hUnscaled : ⟪R (U u) + k • D u, R (U v) + k • D v⟫_ℂ =
      ⟪P u, P v⟫_ℂ + ⟪A u, A v⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, hOriginal, hAdded]
    simp only [inner_smul_right, inner_smul_left, hRD, hDR, mul_zero, add_zero, zero_add]
  have hParts : ⟪P u, P v⟫_ℂ + ⟪A u, A v⟫_ℂ = ⟪u, v⟫_ℂ - ⟪N u, N v⟫_ℂ := by
    have hSumV : P v + A v + N v = v := DFunLike.congr_fun hSum v
    apply eq_sub_of_add_eq
    rw [projection_inner P hP, projection_inner A hA, projection_inner N hN,
      ← inner_add_right, ← inner_add_right, hSumV]
  have hSpeed : 0 ≤ clockSpeed s j := by
    unfold clockSpeed gain r
    positivity
  change ⟪Real.sqrt (clockSpeed s j) • (R (U u) + k • D u),
    Real.sqrt (clockSpeed s j) • (R (U v) + k • D v)⟫_ℂ = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
    inner_smul_real_left, inner_smul_real_right, smul_smul, ← pow_two, Real.sq_sqrt hSpeed,
    hUnscaled, hParts]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks
