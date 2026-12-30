import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

/-! The commutator of a clipped weight with a symmetric low-energy residual. -/

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral QG.Scalar.Fields
open private bbSub boundedSub from QG.Spectral.Continuous
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private pulseWick_clipped_borel pulseWick_bounded_constant
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickQuadraticComm

set_option autoImplicit false

variable {H : Hilbert}

/-- The part of the clipped weight beyond its constant value has range in
the low-energy projection. Testing against that range controls both orders
of composition by the same low-energy price. -/
theorem idealColourFinite_moving_low_commutator
    (E : Spectrum H) (hE : E.nonnegative) (A : (E.power 253).domain →ₗ[ℂ] H.E)
    (hSym : ∀ u v : (E.power 253).domain, ⟪A u, (v : H.E)⟫_ℂ = ⟪(u : H.E), A v⟫_ℂ)
    (m : ℕ) {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hLow : ∀ v : (E.power 253).domain, E.P (Iic d) v = (v : H.E) → ‖A v‖ ≤ ε * ‖(v : H.E)‖)
    (v : (E.power 253).domain) :
    let W := E.bounded (wickVertexDyadic_homogeneousCut (m : ℝ) (d^m))
    ∃ h : W (v : H.E) ∈ (E.power 253).domain,
      ‖W (A v) - A ⟨W (v : H.E), h⟩‖ ≤ 4 * d^m * ε * ‖(v : H.E)‖ := by
  intro W
  let L : ℝ := d^m
  let g := wickVertexDyadic_homogeneousCut (m : ℝ) L
  let k : ℝ → ℂ := g - (fun _ => (L : ℂ))
  let K := E.bounded k
  let P := E.P (Iic d)
  have hL : 0 ≤ L := pow_nonneg hd _
  have hg : IsBoundedBorel g := pulseWick_clipped_borel m hL
  have hk : IsBoundedBorel k := bbSub hg (bbConst _)
  have hK (u : H.E) : K u = W u - (L : ℂ) • u := by
    rw [show K u = E.bounded k u from rfl, show k = g - (fun _ => (L : ℂ)) from rfl,
      boundedSub E hg (bbConst _), pulseWick_bounded_constant]
  have hkVal (x : ℝ) : k x = ((min (|x|^m) L - L : ℝ) : ℂ) := by
    simp only [k, g, Pi.sub_apply, wickVertexDyadic_homogeneousCut, Real.rpow_natCast, Complex.ofReal_sub]
  have hKSelf : K.adjoint = K := by
    rw [show K.adjoint = (E.bounded k).adjoint from rfl, boundedAdj E hk]
    congr 1
    funext x
    rw [Pi.star_apply, hkVal, Complex.star_def, Complex.conj_ofReal]
  have hKP (u : H.E) : P (K u) = K u := by
    change E.P (Iic d) (E.bounded k u) = E.bounded k u
    rw [← boundedInd E measurableSet_Iic, boundedMul E (indBB measurableSet_Iic) hk]
    congr 2
    funext x
    by_cases hx : x ∈ Iic d
    · simp [ind, hx]
    · have hdx : d ≤ x := le_of_not_ge hx
      have hzero : k x = 0 := by
        rw [hkVal, min_eq_right (by
          rw [abs_of_nonneg (hd.trans hdx)]
          exact pow_le_pow_left₀ hd hdx m), sub_self, Complex.ofReal_zero]
      simp [hzero]
  have hKDom (u : H.E) : K u ∈ (E.power 253).domain :=
    (reached_wait_capped_power E hE hd (by norm_num : (0 : ℝ) ≤ 253) (hKP u)).choose_spec.1.1
  have hKN (u : H.E) : ‖K u‖ ≤ L * ‖u‖ := by
    have hNorm : ‖K‖ ≤ L := by
      apply boundedNorm E hk hL
      intro x
      rw [hkVal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _)), neg_sub]
      exact sub_le_self _ (le_min (pow_nonneg (abs_nonneg _) _) hL)
    exact (K.le_opNorm u).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg u))
  have hAK (u : H.E) : ‖A ⟨K u, hKDom u⟩‖ ≤ ε * L * ‖u‖ :=
    (hLow ⟨K u, hKDom u⟩ (hKP u)).trans
      ((mul_le_mul_of_nonneg_left (hKN u) hε).trans_eq (mul_assoc _ _ _).symm)
  have hKA : ‖K (A v)‖ ≤ ε * L * ‖(v : H.E)‖ := by
    let u := K (A v)
    let w : (E.power 253).domain := ⟨K u, hKDom u⟩
    have hPair : ⟪u, u⟫_ℂ = ⟪A w, (v : H.E)⟫_ℂ := by
      calc
        _ = ⟪K u, A v⟫_ℂ := by
          simpa only [hKSelf] using (ContinuousLinearMap.adjoint_inner_left K (A v) u).symm
        _ = _ := (hSym w v).symm
    have hsq : ‖u‖ * ‖u‖ ≤ (ε * L * ‖(v : H.E)‖) * ‖u‖ := by
      calc
        _ = ‖⟪u, u⟫_ℂ‖ := by rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
        _ ≤ ‖A w‖ * ‖(v : H.E)‖ := by rw [hPair]; exact norm_inner_le_norm _ _
        _ ≤ _ := (mul_le_mul_of_nonneg_right (hAK u) (norm_nonneg (v : H.E))).trans_eq (by ring)
    by_cases hu : ‖u‖ = 0
    · change ‖u‖ ≤ _
      rw [hu]
      positivity
    · exact le_of_mul_le_mul_right hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu))
  let w : (E.power 253).domain := ⟨K (v : H.E), hKDom (v : H.E)⟩ + (L : ℂ) • v
  have hw : (w : H.E) = W (v : H.E) := by
    change K (v : H.E) + (L : ℂ) • (v : H.E) = _
    rw [hK, sub_add_cancel]
  refine ⟨hw ▸ w.property, ?_⟩
  have he : (⟨W (v : H.E), hw ▸ w.property⟩ : (E.power 253).domain) = w := Subtype.ext hw.symm
  rw [he, show A w = A ⟨K (v : H.E), hKDom (v : H.E)⟩ + (L : ℂ) • A v by
    simp only [w, map_add, map_smul]]
  rw [show W (A v) = K (A v) + (L : ℂ) • A v by rw [hK, sub_add_cancel],
    add_sub_add_right_eq_sub]
  calc
    _ ≤ ‖K (A v)‖ + ‖A ⟨K (v : H.E), hKDom (v : H.E)⟩‖ := norm_sub_le _ _
    _ ≤ ε * L * ‖(v : H.E)‖ + ε * L * ‖(v : H.E)‖ := add_le_add hKA (hAK _)
    _ ≤ 4 * d^m * ε * ‖(v : H.E)‖ := by
      change _ ≤ 4 * L * ε * ‖(v : H.E)‖
      nlinarith only [show 0 ≤ ε * L * ‖(v : H.E)‖ by positivity]

end QG.Scalar.Dynamics.Radiation
