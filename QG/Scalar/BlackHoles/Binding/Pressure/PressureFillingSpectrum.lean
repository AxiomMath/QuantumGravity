import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGramTrace
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPositiveSpectrum
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedRange
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylHilbert

/-! The actual compact positive filling Gram and its finite retained subspace. -/

noncomputable section

open TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingSpectrum

open PressureFillingGramTrace (compact_gram_of_hilbertSchmidt gram_traces_basis)
open PressureFillingPositiveSpectrum (threshold_count_of_compact_positive)
open PressureFillingRetainedRange (retained finrank_retained restricted_inverse)
open QG.ScalarModel (Component)
open PressureFillingWeylHilbert (FillingOperators ComponentSpace componentBasis
  spatial_countable_basis_exists fillingTT_component_trace_comparisons)
open PressureFillingWeylTraceRemainder (fillingTT_trace_coefficient)

/-- A trace estimate in one Hilbert basis constructs an actual retained
subspace of the compact Gram, with the same threshold, count and inverse. -/
theorem gram_threshold_retained {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (b : HilbertBasis I ℂ H) (B : H →L[ℂ] H)
    {M θ K V₁ V₂ C₁ C₂ : ℝ} (hθ : 0 < θ) (hθM : θ < M) :
    let A := B.adjoint.comp B
    let t₁ := fun i => (⟪b i, A (b i)⟫_ℂ).re
    let t₂ := fun i => (⟪b i, A (A (b i))⟫_ℂ).re
    ‖A‖ ≤ M → Summable t₁ → Summable t₂ →
    (∑' i, t₁ i) ≤ V₁ * K ^ 3 + C₁ * K ^ 2 →
    V₂ * K ^ 3 - C₂ * K ^ 2 ≤ ∑' i, t₂ i →
    ∃ (J : Type) (_ : Countable J) (e : HilbertBasis J ℂ H) (w : J → ℝ)
      (keep : Finset J),
      (∀ j, 0 ≤ w j) ∧ (∀ j, A (e j) = (w j : ℂ) • e j) ∧
      (∀ j, j ∈ keep ↔ θ ≤ w j) ∧
      ((V₂ - θ * V₁) * K ^ 3 - (C₂ + θ * C₁) * K ^ 2) / (M * (M - θ)) ≤
        (Module.finrank ℂ (retained e keep) : ℝ) ∧
      ∃ E : retained e keep ≃L[ℂ] retained e keep,
        (∀ x, (E x : H) = A x) ∧ ‖E.symm.toContinuousLinearMap‖ ≤ θ⁻¹ := by
  intro A t₁ t₂ hA hs₁ hs₂ h₁ h₂
  have hnorm (v : H) : (⟪v, A v⟫_ℂ).re = ‖B v‖ ^ 2 := by
    change (⟪v, B.adjoint (B v)⟫_ℂ).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hB : Summable fun i => ‖B (b i)‖ ^ 2 :=
    hs₁.congr fun i => hnorm (b i)
  have hCompact : IsCompactOperator A := compact_gram_of_hilbertSchmidt b B hB
  have hPos : A.IsPositive := B.isPositive_adjoint_comp_self
  have hTrace {J : Type} [Countable J] (e : HilbertBasis J ℂ H) :
      Summable (fun i => (⟪e i, A (e i)⟫_ℂ).re) ∧
      (∑' i, (⟪e i, A (e i)⟫_ℂ).re) ≤ V₁ * K ^ 3 + C₁ * K ^ 2 ∧
      V₂ * K ^ 3 - C₂ * K ^ 2 ≤ ∑' i, (⟪e i, A (A (e i))⟫_ℂ).re := by
    obtain ⟨s₁, s₂⟩ := gram_traces_basis b e B hs₁ hs₂
    exact ⟨s₁.summable, s₁.tsum_eq.trans_le h₁, h₂.trans_eq s₂.tsum_eq.symm⟩
  obtain ⟨J, hJ, e, w, keep, hw, he, hKeep, hCount⟩ :=
    threshold_count_of_compact_positive A hCompact hPos hθ hθM hA (@hTrace)
  refine ⟨J, hJ, e, w, keep, hw, he, hKeep, ?_, restricted_inverse e A w keep hθ he hKeep⟩
  rwa [finrank_retained]

set_option maxHeartbeats 1200000 in
/-- The literal scalar-plus-TT filling has the retained phase-count bound
for every fixed threshold and supplied Gram norm bound. The retained
operator is the original Gram and its inverse costs at most the reciprocal
threshold. The trace errors are uniform over all genuine operator reads. -/
theorem fillingTT_threshold_retained {b α β δ ε αGate βGate d : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d)
    (hl : d < α ^ 2 - αGate ^ 2) (hu : d < βGate ^ 2 - β ^ 2) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∀ K ≥ 1, ∀ F : FillingOperators b α β δ ε αGate βGate d K,
      ∀ {θ M : ℝ}, 0 < θ → θ < M →
      let A := F.sandwich.adjoint.comp F.sandwich
      ‖A‖ ≤ M →
      ∃ (J : Type) (_ : Countable J) (e : HilbertBasis J ℂ (ComponentSpace Component))
        (w : J → ℝ) (keep : Finset J),
        (∀ j, 0 ≤ w j) ∧ (∀ j, A (e j) = (w j : ℂ) • e j) ∧
        (∀ j, j ∈ keep ↔ θ ≤ w j) ∧
        ((fillingTT_trace_coefficient b α β δ ε 1 -
          θ * fillingTT_trace_coefficient b α β δ ε 0) * K ^ 3 - (C₂ + θ * C₁) * K ^ 2) /
          (M * (M - θ)) ≤ (Module.finrank ℂ (retained e keep) : ℝ) ∧
        ∃ E : retained e keep ≃L[ℂ] retained e keep,
          (∀ x, (E x : ComponentSpace Component) = A x) ∧
          ‖E.symm.toContinuousLinearMap‖ ≤ θ⁻¹ := by
  obtain ⟨S, hS, ⟨g⟩⟩ := spatial_countable_basis_exists
  let : Countable S := Set.countable_coe_iff.mpr hS
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  let : SeparableSpace (ComponentSpace Component) :=
    (PiLp.homeomorph 2 (fun _ : Component => PressureFillingSemiclassical.Spatial)).symm.isQuotientMap.separableSpace
  obtain ⟨C₁, hC₁, C₂, hC₂, hTrace⟩ := fillingTT_component_trace_comparisons.{0}
    hb hα hβ hε hαGate hβGate hd hl hu
  refine ⟨C₁, hC₁, C₂, hC₂, ?_⟩
  intro K hK F θ M hθ hθM A hA
  obtain ⟨⟨hs₁, h₁⟩, ⟨hs₂, h₂⟩⟩ := hTrace K hK F g
  exact gram_threshold_retained (componentBasis g) F.sandwich hθ hθM hA hs₁ hs₂
    (by linarith only [(abs_le.mp h₁).2]) (by linarith only [(abs_le.mp h₂).1])

end QG.Scalar.Binding.PressureFillingSpectrum
