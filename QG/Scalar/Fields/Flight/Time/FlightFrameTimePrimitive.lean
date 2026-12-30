import QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient

/-! Recovery of a scalar spectrum from the gradient pairings on the sharp band. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

def flightFrameTimePrimitive (a : Axis) (k : Space3) : ℂ :=
  (k a : ℂ) * Complex.I / (‖k‖:ℂ)^2

def flightFrameTimePrimitiveOp (a : Axis) (l : ℝ) : FourierLp →L[ℂ] FourierLp :=
  flightFrameMomentumOp (flightFrameCutMultiplier (flightFrameTimePrimitive a) l)

private theorem flight_frame_time_primitive_symbol (a : Axis) :
    ContDiffOn ℝ ∞ (flightFrameTimePrimitive a) {0}ᶜ ∧
      FlightFrameHomogeneous (-1) (flightFrameTimePrimitive a) := by
  constructor
  · have hNum : ContDiff ℝ ∞ (fun k : Space3 => (k a : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj a).contDiff).mul contDiff_const
    have hNormSq : ContDiff ℝ ∞ (fun k : Space3 => ‖k‖ ^ 2) := contDiff_norm_sq ℝ
    have hCast : ContDiff ℝ ∞ (fun k : Space3 => ((‖k‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hNormSq
    have hDen : ContDiff ℝ ∞ (fun k : Space3 => (‖k‖ : ℂ)^2) := by
      simpa only [Complex.ofReal_pow] using hCast
    have hInv := hDen.contDiffOn.fun_inv (s := ({0}ᶜ : Set Space3)) fun k hk =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk))
    unfold flightFrameTimePrimitive
    simpa only [div_eq_mul_inv] using hNum.contDiffOn.mul hInv
  · intro r hr k hk
    simp only [flightFrameTimePrimitive, Real.rpow_neg_one, PiLp.smul_apply, smul_eq_mul,
      norm_smul, Real.norm_of_nonneg hr.le, Complex.ofReal_mul, Complex.real_smul,
      Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne',
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)]

theorem flight_frame_time_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) (a : Axis) :
    FlightFrameExpansion I (-1) (fun _ => flightFrameTimePrimitiveOp a)
      (flightFrameLeading (fun _ _ => flightFrameTimePrimitive a)) (flightFrameTimePrimitive a) := by
  obtain ⟨hs, hh⟩ := flight_frame_time_primitive_symbol a
  exact flight_frame_cut_expansion hI hs hh (by norm_num)

theorem flight_frame_time_primitive_read {l : ℝ} (hl : 2 ≤ l)
    (u : FourierLp) {d : Space3 → ℂ} {g : Axis → FourierLp}
    (hg : ∀ a, derivWeight a d =ᵐ[volume] ⇑(g a)) :
    let A := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
    (∫ k, A.indicator (fun k => conj (u k) * d k) k) =
      ((l:ℂ)^2)⁻¹ * ∑ a, ⟪flightFrameTimePrimitiveOp a l u,g a⟫_ℂ := by
  intro A
  have hlPos : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  have hlComplex : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlPos.ne'
  have hOp (a : Axis) : ⇑(flightFrameTimePrimitiveOp a l u) =ᵐ[volume]
      fun k => flightFrameCutMultiplier (flightFrameTimePrimitive a) l k * u k := by
    obtain ⟨hs, hh⟩ := flight_frame_time_primitive_symbol a
    obtain ⟨_, _, hCut⟩ := flight_frame_cut_power hs hh (by norm_num)
    exact (flight_frame_momentum_op (hCut l hl).1 (hCut l hl).2.1).2 u
  let P (a : Axis) (k : Space3) : ℂ := ⟪flightFrameTimePrimitiveOp a l u k, g a k⟫_ℂ
  have hP (a : Axis) : Integrable (P a) :=
    L2.integrable_inner (flightFrameTimePrimitiveOp a l u) (g a)
  simp_rw [L2.inner_def]
  change _ = ((l:ℂ)^2)⁻¹ * ∑ a, ∫ k, P a k
  rw [← integral_finsetSum _ (fun a _ => hP a), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hOp, ae_all_iff.mpr hg] with k hOpk hgk
  by_cases hk : k ∈ A
  · have hkNonzero : k ≠ 0 := by
      have hLower : 1 ≤ ‖k‖ := hk.1
      exact norm_ne_zero_iff.mp ((zero_lt_one.trans_le hLower).ne')
    have hkComplex : (‖k‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hkNonzero)
    have hCut (a : Axis) : flightFrameCutMultiplier (flightFrameTimePrimitive a) l k =
        (l:ℂ)^2 * flightFrameTimePrimitive a k := by
      rw [flightFrameCutMultiplier, indicator_of_mem hk,
        (flight_frame_time_primitive_symbol a).2 _ (by positivity) k hkNonzero,
        Real.rpow_neg_one, inv_inv, Complex.real_smul, Complex.ofReal_pow]
    have hPair (a : Axis) :
        P a k = ((l:ℂ)^2 * conj (u k) * d k / (‖k‖:ℂ)^2) * (k a : ℂ)^2 := by
      dsimp only [P]
      rw [RCLike.inner_apply', hOpk a, ← hgk a, hCut a]
      simp only [flightFrameTimePrimitive, derivWeight, map_mul, map_inv₀, map_pow,
        Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv]
      calc
        _ = (l:ℂ)^2 * conj (u k) * d k * ((‖k‖:ℂ)^2)⁻¹ * (k a : ℂ)^2 *
            (-(Complex.I^2)) := by ring
        _ = _ := by rw [Complex.I_sq, neg_neg, mul_one]
    have hNorm : (∑ a : Axis, (k a : ℂ)^2) = (‖k‖:ℂ)^2 := by
      exact_mod_cast (EuclideanSpace.real_norm_sq_eq k).symm
    rw [indicator_of_mem hk]
    simp_rw [hPair]
    rw [← Finset.mul_sum, hNorm, div_mul_cancel₀ _ (pow_ne_zero _ hkComplex)]
    field_simp [hlComplex]
  · have hZero (a : Axis) : P a k = 0 := by
      dsimp only [P]
      rw [hOpk a, flightFrameCutMultiplier, indicator_of_notMem hk, zero_mul, inner_zero_left]
    simp only [indicator_of_notMem hk, hZero, Finset.sum_const_zero, mul_zero]

end QG.Scalar.Fields
