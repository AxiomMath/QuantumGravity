import QG.Scalar.Laboratory.Resets.ResetSchwartzExchange

/-! Finite ladder rows compose on the common Schwartz domain. -/

noncomputable section

open scoped InnerProductSpace SchwartzMap LineDeriv BigOperators

namespace QG.Scalar.Laboratory

open ScalarModel hiding raise
open Oscillator
open private dir Q_apply schwartzLower raise from QG.Scalar.Laboratory.Resets.SchwartzNumberForm

variable {n : ℕ}

abbrev ResetSchwartzOp (n : ℕ) := 𝓢(Coord n, ℂ) →L[ℂ] 𝓢(Coord n, ℂ)

/-- A real-direction derivative, complex-linear in the Schwartz vector. -/
def resetDerivative (v : Coord n) : ResetSchwartzOp n :=
  (SchwartzMap.evalCLM ℂ (Coord n) ℂ v).comp (SchwartzMap.fderivCLM ℂ (Coord n) ℂ)

@[simp] theorem resetDerivative_apply (v : Coord n) (f : 𝓢(Coord n, ℂ)) :
    resetDerivative v f = ∂_{v} f := rfl

/-- The existing variance-one normalized lowering and raising on the common core. -/
def resetSchwartzLadder : Fin n ⊕ Fin n → ResetSchwartzOp n
  | .inl i => (scale 1 : ℂ) • (resetPosition (dir i) + resetDerivative (dir i))
  | .inr i => (scale 1 : ℂ) • (resetPosition (dir i) - resetDerivative (dir i))

private theorem resetPosition_dir (i : Fin n) (f : 𝓢(Coord n, ℂ)) :
    resetPosition (dir i) f = schwartzCanonical 1 (.inl i) f := by
  ext x
  rw [resetPosition_apply, Q_apply]
  change (⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ : ℂ) * f x = (x i : ℂ) * f x
  rw [← EuclideanSpace.basisFun_apply, real_inner_comm, EuclideanSpace.basisFun_inner]

theorem resetSchwartzLadder_lower (i : Fin n) (f : 𝓢(Coord n, ℂ)) :
    resetSchwartzLadder (.inl i) f = coordinateLowerSchwartz i f := by
  simp only [resetSchwartzLadder, smul_apply, add_apply, resetPosition_dir, resetDerivative_apply,
    coordinateLowerSchwartz, schwartzLower]

theorem resetSchwartzLadder_raise (i : Fin n) (f : 𝓢(Coord n, ℂ)) :
    resetSchwartzLadder (.inr i) f = (scale 1 : ℂ) • raise i f := by
  simp only [resetSchwartzLadder, smul_apply, sub_apply, resetPosition_dir, resetDerivative_apply,
    raise]

def resetSchwartzLadderSpan (n : ℕ) : Submodule ℂ (ResetSchwartzOp n) :=
  Submodule.span ℂ (Set.range resetSchwartzLadder)

private theorem ladder_mem (i : Fin n ⊕ Fin n) :
    resetSchwartzLadder i ∈ resetSchwartzLadderSpan n := Submodule.subset_span (Set.mem_range_self i)

private theorem position_dir_mem (i : Fin n) :
    resetPosition (dir i) ∈ resetSchwartzLadderSpan n := by
  have hc : (2 * (scale 1 : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (scale_ne one_pos)
  have he : resetPosition (dir i) = (2 * (scale 1 : ℂ))⁻¹ •
      (resetSchwartzLadder (.inl i) + resetSchwartzLadder (.inr i)) := by
    simp only [resetSchwartzLadder, ← smul_add]
    rw [show (resetPosition (dir i) + resetDerivative (dir i) +
        (resetPosition (dir i) - resetDerivative (dir i))) = 2 • resetPosition (dir i) by abel]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    norm_num only [Nat.cast_ofNat]
    rw [mul_assoc, mul_comm (scale 1 : ℂ) 2, inv_mul_cancel₀ hc, one_smul]
  exact he.symm ▸ (resetSchwartzLadderSpan n).smul_mem _ ((resetSchwartzLadderSpan n).add_mem
    (ladder_mem (.inl i)) (ladder_mem (.inr i)))

private theorem derivative_dir_mem (i : Fin n) :
    resetDerivative (dir i) ∈ resetSchwartzLadderSpan n := by
  have hc : (2 * (scale 1 : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (scale_ne one_pos)
  have he : resetDerivative (dir i) = (2 * (scale 1 : ℂ))⁻¹ •
      (resetSchwartzLadder (.inl i) - resetSchwartzLadder (.inr i)) := by
    simp only [resetSchwartzLadder, ← smul_sub]
    rw [show (resetPosition (dir i) + resetDerivative (dir i) -
        (resetPosition (dir i) - resetDerivative (dir i))) = 2 • resetDerivative (dir i) by abel]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    norm_num only [Nat.cast_ofNat]
    rw [mul_assoc, mul_comm (scale 1 : ℂ) 2, inv_mul_cancel₀ hc, one_smul]
  exact he.symm ▸ (resetSchwartzLadderSpan n).smul_mem _ ((resetSchwartzLadderSpan n).sub_mem
    (ladder_mem (.inl i)) (ladder_mem (.inr i)))

private theorem direction_decompose (v : Coord n) : (∑ i, v i • dir i) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

theorem resetPosition_mem (v : Coord n) : resetPosition v ∈ resetSchwartzLadderSpan n := by
  have he : resetPosition v = ∑ i, (v i : ℂ) • resetPosition (dir i) := by
    ext f x
    simp only [sum_apply, smul_apply, smul_eq_mul,
      resetPosition_apply]
    have hinner : ⟪x, v⟫_ℝ = ∑ i, v i * ⟪x, dir i⟫_ℝ := by
      conv_lhs => rw [← direction_decompose v]
      simp only [inner_sum, real_inner_smul_right]
    simp only [hinner, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
  rw [he]
  exact (resetSchwartzLadderSpan n).sum_mem fun i _ => (resetSchwartzLadderSpan n).smul_mem _
    (position_dir_mem i)

theorem resetDerivative_mem (v : Coord n) : resetDerivative v ∈ resetSchwartzLadderSpan n := by
  have he : resetDerivative v = ∑ i, (v i : ℂ) • resetDerivative (dir i) := by
    ext f x
    simp only [sum_apply, smul_apply, smul_eq_mul,
      resetDerivative_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    conv_lhs => rw [← direction_decompose v]
    simp only [map_sum, map_smul, ← Complex.coe_smul, smul_eq_mul]
  rw [he]
  exact (resetSchwartzLadderSpan n).sum_mem fun i _ => (resetSchwartzLadderSpan n).smul_mem _
    (derivative_dir_mem i)

/-- Moving a ladder through the chart gives a constant linear combination of
the original ladder operators. The condition composes for successive charts. -/
def ResetSchwartzPreservesLadders (U : ResetSchwartzOp n) : Prop :=
  ∀ L ∈ resetSchwartzLadderSpan n,
    ∃ K ∈ resetSchwartzLadderSpan n, ∀ f, L (U f) = U (K f)

theorem ResetSchwartzPreservesLadders.comp {U V : ResetSchwartzOp n}
    (hU : ResetSchwartzPreservesLadders U) (hV : ResetSchwartzPreservesLadders V) :
    ResetSchwartzPreservesLadders (U.comp V) := by
  intro L hL
  obtain ⟨K, hK, hK_eq⟩ := hU L hL
  obtain ⟨T, hT, hT_eq⟩ := hV K hK
  exact ⟨T, hT, fun f => (hK_eq (V f)).trans (congrArg U (hT_eq f))⟩

theorem ResetSchwartzPreservesLadders.rows {U : ResetSchwartzOp n}
    (hU : ResetSchwartzPreservesLadders U) :
    ∃ C : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℂ, ∀ i f,
      resetSchwartzLadder i (U f) = U (∑ j, C i j • resetSchwartzLadder j f) := by
  have hex (i : Fin n ⊕ Fin n) : ∃ C : (Fin n ⊕ Fin n) → ℂ, ∀ f,
      resetSchwartzLadder i (U f) = U (∑ j, C j • resetSchwartzLadder j f) := by
    obtain ⟨K, hK, hKeq⟩ := hU _ (ladder_mem i)
    obtain ⟨C, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hK
    exact ⟨C, fun f => by simpa only [sum_apply, smul_apply] using hKeq f⟩
  choose C hC using hex
  exact ⟨C, hC⟩

private theorem preservesLadders_of_quadratures (U : ResetSchwartzOp n)
    (hQ : ∀ v : Coord n, ∃ K ∈ resetSchwartzLadderSpan n, ∀ f,
      resetPosition v (U f) = U (K f))
    (hD : ∀ v : Coord n, ∃ K ∈ resetSchwartzLadderSpan n, ∀ f,
      resetDerivative v (U f) = U (K f)) :
    ResetSchwartzPreservesLadders U := by
  intro L hL
  refine Submodule.span_induction (p := fun L _ =>
    ∃ K ∈ resetSchwartzLadderSpan n, ∀ f, L (U f) = U (K f)) ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨i, rfl⟩
    cases i with
    | inl i =>
      obtain ⟨Q, hQmem, hQeq⟩ := hQ (dir i)
      obtain ⟨D, hDmem, hDeq⟩ := hD (dir i)
      refine ⟨(scale 1 : ℂ) • (Q + D), (resetSchwartzLadderSpan n).smul_mem _
        ((resetSchwartzLadderSpan n).add_mem hQmem hDmem), fun f => ?_⟩
      simp only [resetSchwartzLadder, smul_apply, add_apply, hQeq, hDeq, map_smul, map_add]
    | inr i =>
      obtain ⟨Q, hQmem, hQeq⟩ := hQ (dir i)
      obtain ⟨D, hDmem, hDeq⟩ := hD (dir i)
      refine ⟨(scale 1 : ℂ) • (Q - D), (resetSchwartzLadderSpan n).smul_mem _
        ((resetSchwartzLadderSpan n).sub_mem hQmem hDmem), fun f => ?_⟩
      simp only [resetSchwartzLadder, smul_apply, sub_apply, hQeq, hDeq, map_smul, map_sub]
  · exact ⟨0, (resetSchwartzLadderSpan n).zero_mem, fun f => by simp⟩
  · rintro L T - - ⟨K, hK, hKeq⟩ ⟨S, hS, hSeq⟩
    exact ⟨K + S, (resetSchwartzLadderSpan n).add_mem hK hS, fun f => by
      simp only [add_apply, hKeq, hSeq, map_add]⟩
  · rintro a L - ⟨K, hK, hKeq⟩
    exact ⟨a • K, (resetSchwartzLadderSpan n).smul_mem a hK, fun f => by
      simp only [smul_apply, hKeq, map_smul]⟩

theorem resetConfiguration_preservesLadders (e : Coord n ≃L[ℝ] Coord n) :
    ResetSchwartzPreservesLadders (resetConfigurationSchwartz e) := by
  refine preservesLadders_of_quadratures _ ?_ ?_
  · intro v
    exact ⟨resetPosition (e.symm.toContinuousLinearMap.adjoint v),
      resetPosition_mem _, resetConfiguration_position e v⟩
  · intro v
    refine ⟨resetDerivative (e v), resetDerivative_mem _, fun f => ?_⟩
    simpa only [resetDerivative_apply] using resetConfiguration_derivative e v f

theorem resetShear_preservesLadders {h : ℝ} (hh : h ≠ 0)
    (M : Coord n →L[ℝ] Coord n) (hM : M.adjoint = M) :
    ResetSchwartzPreservesLadders (resetShearSchwartz h M) := by
  refine preservesLadders_of_quadratures _
    (fun v => ⟨resetPosition v, resetPosition_mem v, resetShear_position h M v⟩) ?_
  intro v
  refine ⟨resetDerivative v + (Complex.I / (h : ℂ)) • resetPosition (M v),
    (resetSchwartzLadderSpan n).add_mem (resetDerivative_mem v)
      ((resetSchwartzLadderSpan n).smul_mem _ (resetPosition_mem (M v))), fun f => ?_⟩
  simpa only [resetDerivative_apply, add_apply, smul_apply] using resetShear_derivative hh M hM v f

theorem resetExchange_preservesLadders {h : ℝ} (hh : h ≠ 0) :
    ResetSchwartzPreservesLadders (resetExchangeSchwartz (n := n) hh) := by
  refine preservesLadders_of_quadratures _ ?_ ?_
  · intro v
    refine ⟨(Complex.I * (h : ℂ)) • resetDerivative v,
      (resetSchwartzLadderSpan n).smul_mem _ (resetDerivative_mem v), fun f => ?_⟩
    simpa only [smul_apply, resetDerivative_apply, map_smul] using resetExchange_position hh v f
  · intro v
    refine ⟨(Complex.I / (h : ℂ)) • resetPosition v,
      (resetSchwartzLadderSpan n).smul_mem _ (resetPosition_mem v), fun f => ?_⟩
    simpa only [smul_apply, resetDerivative_apply, map_smul] using resetExchange_derivative hh v f

theorem resetExchangeInv_preservesLadders {h : ℝ} (hh : h ≠ 0) :
    ResetSchwartzPreservesLadders (resetExchangeInvSchwartz (n := n) hh) := by
  refine preservesLadders_of_quadratures _ ?_ ?_
  · intro v
    refine ⟨-(Complex.I * (h : ℂ)) • resetDerivative v,
      (resetSchwartzLadderSpan n).smul_mem _ (resetDerivative_mem v), fun f => ?_⟩
    simpa only [smul_apply, resetDerivative_apply, map_smul] using resetExchangeInv_position hh v f
  · intro v
    refine ⟨-(Complex.I / (h : ℂ)) • resetPosition v,
      (resetSchwartzLadderSpan n).smul_mem _ (resetPosition_mem v), fun f => ?_⟩
    simpa only [smul_apply, resetDerivative_apply, map_smul] using resetExchangeInv_derivative hh v f

end QG.Scalar.Laboratory
