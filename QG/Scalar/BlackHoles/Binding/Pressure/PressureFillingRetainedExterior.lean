import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateExterior
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedSupport
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylFlight

/-! Whole-subspace spatial tails for the attained scalar-plus-TT modes. -/

noncomputable section

open Filter FourierTransform MeasureTheory QG.ScalarModel
open scoped ComplexConjugate FourierTransform

namespace QG.Scalar.Binding.PressureFillingRetainedExterior

open PressureFillingSemiclassical (Spatial exteriorProjection radialGate positiveSymbol
  positiveSymbol_operator positiveSymbol_exterior scaledAnnularGate scaledAnnularGate_read
  scaledAnnularGate_norm realMultiplier_norm)
open PressureFillingWeylHilbert (ComponentSpace FillingOperators componentOperator
  componentOperator_apply componentOperator_adjoint momentumMultiplier_norm_le
  fillingOperators_uniform_norms)
open PressureFillingWeylSharpNorm (fillingScalar_component_apply fillingTT_component_gate_norm_le)
open PressureFillingWeylTraceRemainder (fillingTT_gate fillingTT_gate_smooth_compact)
open PressureFillingWeylProduct (weylPosition_adjoint_eq)
open PressureFillingWeylFlight (scalarFlight scalarFlight_norm scaledAnnularFlight_separated)
open PressureFillingGateExterior (fillingTT_gate_separated)
open PressureFillingRetainedSupport (fillingTT_gate_adjoint retained_fourier_support)
open private exteriorIndicator_measurable exteriorIndicator_bound
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSemiclassical
open private fillingScalar_entry_eq_diagonal from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylSharpNorm

private theorem split_exterior (Q G P : Spatial →L[ℂ] Spatial) {C : ℝ} (u : Spatial)
    (hQ : ‖Q‖ ≤ 1) (hSep : ‖Q.comp (G.comp (ContinuousLinearMap.id ℂ Spatial - P))‖ ≤ C) :
    ‖Q (G u)‖ ≤ C * ‖u‖ + ‖G‖ * ‖P u‖ := by
  have he : Q (G u) = Q (G ((ContinuousLinearMap.id ℂ Spatial - P) u)) + Q (G (P u)) := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub, sub_add_cancel]
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (?_) (?_))
  · exact (Q.comp (G.comp (ContinuousLinearMap.id ℂ Spatial - P))).le_of_opNorm_le hSep u
  · exact (Q.le_of_opNorm_le hQ _).trans (by simpa only [one_mul] using G.le_opNorm (P u))

private theorem scalar_component_adjoint {b α β δ ε αGate βGate d K : ℝ}
    (W : FillingOperators b α β δ ε αGate βGate d K) {T : Spatial →L[ℂ] Spatial}
    (hT : PressureFillingWeylComposition.HasPositionWeylKernel
      (positiveSymbol b α β δ ε) K T) :
    (componentOperator W.ungated).adjoint = componentOperator W.ungated := by
  have hTa := weylPosition_adjoint_eq (fun q => by simp [positiveSymbol]) K hT
  rw [componentOperator_adjoint]
  congr 1
  funext i j
  rw [fillingScalar_entry_eq_diagonal W hT, fillingScalar_entry_eq_diagonal W hT]
  by_cases h : i = j
  · subst j
    simpa using hTa
  · simp [h, Ne.symm h]

/-- On any subspace with the displayed restriction of the actual Gram
and inverse norm at most two, each orthogonal component has rapid
spatial leakage outside every fixed collar. The constant is independent
of the subspace, its dimension, and the vector. -/
theorem retained_exterior {b α β δ ε αGate βGate d ρ : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hρ : 0 < ρ) (N : ℕ) :
    ∃ C ≥ 0, ∀ K > 0, ∀ W : FillingOperators b α β δ ε αGate βGate d K,
      ∀ (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E),
        (∀ x, (D x : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) x) →
        ‖D.symm.toContinuousLinearMap‖ ≤ 2 →
        ∀ (x : E) (i : Component),
          ‖exteriorProjection (b + ρ) ((x : ComponentSpace Component) i)‖ ≤
            C * (K ^ N)⁻¹ * ‖x‖ := by
  classical
  obtain ⟨A, hA, hOp⟩ := positiveSymbol_operator (α := α) (δ := δ) hb hβ hε
  obtain ⟨B, hB, hOuter⟩ := positiveSymbol_exterior (α := α) (δ := δ) hb hβ hε (half_pos hρ) N
  obtain ⟨L, hL, hSep⟩ := fillingTT_gate_separated (b := b + ρ / 2) hαGate hβGate hd (half_pos hρ) N
  obtain ⟨M, hM, _, _, hMOp⟩ :=
    fillingOperators_uniform_norms (δ := δ) hb hα hβ hε hαGate hβGate hd
  let C := (Fintype.card Component : ℝ) * ((L * A + B) * (M * 2))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro K hK W E D hD hDn x i
  obtain ⟨T, hTn, hT⟩ := hOp K hK
  let G := componentOperator W.gate
  let y := D.symm x
  let w := G (W.sandwich y)
  have hGs : G.adjoint = G := fillingTT_gate_adjoint W
  have hTs := scalar_component_adjoint W hT
  have hx : (x : ComponentSpace Component) = G (componentOperator W.ungated w) := by
    calc
      _ = (D y : ComponentSpace Component) := by rw [ContinuousLinearEquiv.apply_symm_apply]
      _ = (W.sandwich.adjoint.comp W.sandwich) y := hD y
      _ = _ := by
        change (G.comp ((componentOperator W.ungated).comp G)).adjoint (W.sandwich y) = _
        simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hGs, hTs, w]
  have hGnorm : ‖G‖ ≤ 1 := fillingTT_component_gate_norm_le hαGate hβGate hd W.gate_read
  have hw : ‖w‖ ≤ (M * 2) * ‖x‖ := by
    have hy := D.symm.toContinuousLinearMap.le_of_opNorm_le hDn x
    exact (G.le_of_opNorm_le hGnorm (W.sandwich y)).trans (by
      rw [one_mul]
      exact (W.sandwich.le_of_opNorm_le (hMOp K hK W).1 y).trans
        ((mul_le_mul_of_nonneg_left hy hM).trans_eq (by ring)))
  let Q := exteriorProjection (b + ρ)
  let P := exteriorProjection (b + ρ / 2)
  have hQ : ‖Q‖ ≤ 1 := realMultiplier_norm (exteriorIndicator_measurable _) (exteriorIndicator_bound _)
  have hs : ∀ j, ‖Q.comp ((W.gate i j).comp (ContinuousLinearMap.id ℂ Spatial - P))‖ ≤
      L * (K ^ N)⁻¹ := by
    intro j
    simpa only [P, Q, show b + ρ / 2 + ρ / 2 = b + ρ by ring] using hSep K hK W.gate W.gate_read i j
  have hGentry (j : Component) : ‖W.gate i j‖ ≤ 1 := by
    apply (W.gate i j).opNorm_le_bound zero_le_one
    intro u
    have hcomponent := PiLp.norm_apply_le (G (PiLp.single (p := 2) j u)) i
    rw [show G (PiLp.single (p := 2) j u) i = W.gate i j u from
      PressureFillingWeylHilbert.componentOperator_single W.gate u i j] at hcomponent
    exact hcomponent.trans ((G.le_of_opNorm_le hGnorm _).trans_eq (by simp))
  calc
    ‖Q ((x : ComponentSpace Component) i)‖ = ‖∑ j, Q (W.gate i j (T (w j)))‖ := by
      rw [hx]
      rw [show G (componentOperator W.ungated w) i =
        ∑ j, W.gate i j (componentOperator W.ungated w j) from componentOperator_apply ..,
        map_sum]
      simp only [fillingScalar_component_apply W hT]
    _ ≤ ∑ j, ‖Q (W.gate i j (T (w j)))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Component, (L * A + B) * (K ^ N)⁻¹ * ((M * 2) * ‖x‖) := by
      apply Finset.sum_le_sum
      intro j _
      have hj := PiLp.norm_apply_le w j
      have hTj := T.le_of_opNorm_le hTn (w j)
      have hPj := (P.comp T).le_of_opNorm_le (hOuter K hK T hT) (w j)
      calc
        _ ≤ (L * (K ^ N)⁻¹) * ‖T (w j)‖ + ‖W.gate i j‖ * ‖P (T (w j))‖ :=
          split_exterior Q (W.gate i j) P (T (w j)) hQ (hs j)
        _ ≤ (L * (K ^ N)⁻¹) * (A * ‖w j‖) + 1 * (B * (K ^ N)⁻¹ * ‖w j‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hTj (by positivity))
            (mul_le_mul (hGentry j) hPj (norm_nonneg _) zero_le_one)
        _ = (L * A + B) * (K ^ N)⁻¹ * ‖w j‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hj.trans hw) (by positivity)
    _ = C * (K ^ N)⁻¹ * ‖x‖ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]; ring

private theorem flat_gate_exists {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    ∃ a b d : ℝ, 0 < a ∧ 0 ≤ b ∧ 0 < d ∧ ∀ s ∈ Set.Icc α β, radialGate a b d s = 1 := by
  let a := α / 2
  let b := β + 1
  have ha : 0 < α ^ 2 - a ^ 2 := by
    dsimp [a]
    nlinarith [sq_pos_of_pos hα]
  have hb : 0 < b ^ 2 - β ^ 2 := by
    dsimp [b]
    nlinarith
  let d := min (α ^ 2 - a ^ 2) (b ^ 2 - β ^ 2)
  refine ⟨a, b, d, half_pos hα, by dsimp [b]; linarith, lt_min ha hb, ?_⟩
  intro s hs
  have hl : d ≤ s ^ 2 - a ^ 2 := (min_le_left _ _).trans
    (sub_le_sub_right (pow_le_pow_left₀ hα.le hs.1 2) _)
  have hu : d ≤ b ^ 2 - s ^ 2 := (min_le_right _ _).trans
    (sub_le_sub_left (pow_le_pow_left₀ (hα.le.trans hs.1) hs.2 2) _)
  have hd : 0 < d := lt_min ha hb
  have hone (z : ℝ) (hz : d ≤ z) : Real.smoothTransition (z / d) = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by rw [one_mul]; exact hz))
  simp only [radialGate, hone _ hl, hone _ hu, mul_one]

/-- The same component bound holds throughout either direction of the
short free flight. No truncation of an evolved retained vector is
required in the momentum coordinates. -/
theorem retained_flight_exterior {b α β δ ε αGate βGate d ρ : ℝ}
    (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hαGate : 0 < αGate) (hβGate : 0 ≤ βGate) (hd : 0 < d) (hρ : 0 < ρ) (N : ℕ) :
    ∃ C ≥ 0, ∀ K ≥ 2 * Real.pi, ∀ W : FillingOperators b α β δ ε αGate βGate d K,
      ∀ (E : Submodule ℂ (ComponentSpace Component)) (D : E ≃L[ℂ] E),
        (∀ x, (D x : ComponentSpace Component) = (W.sandwich.adjoint.comp W.sandwich) x) →
        ‖D.symm.toContinuousLinearMap‖ ≤ 2 →
        ∀ t, |t| ≤ ρ / 4 → ∀ (x : E) (i : Component),
          ‖exteriorProjection (b + ρ) (scalarFlight t ((x : ComponentSpace Component) i))‖ ≤
            C * (K ^ N)⁻¹ * ‖x‖ := by
  obtain ⟨a, a', d', ha, ha', hd', hFlat⟩ := flat_gate_exists hαGate hβGate
  obtain ⟨C, hC, hExterior⟩ :=
    retained_exterior (δ := δ) hb hα hβ hε hαGate hβGate hd (half_pos hρ) N
  obtain ⟨L, hL, hSep⟩ := scaledAnnularFlight_separated (b := b + ρ / 2)
    ha ha' hd' (half_pos hρ) N
  refine ⟨L + C, by positivity, ?_⟩
  intro K hK W E D hD hDn t ht x i
  have hK₀ : 0 < K := (by positivity : 0 < 2 * Real.pi).trans_le hK
  let u := (x : ComponentSpace Component) i
  let G := scaledAnnularGate a a' d' K
  have hFix : G u = u := by
    apply (Lp.fourierTransformₗᵢ Space3 ℂ).injective
    apply Lp.ext
    filter_upwards [scaledAnnularGate_read a a' d' K u,
      retained_fourier_support hβGate hd W E D hD x] with p hG hS
    change (𝓕 (G u) : Spatial) p = (𝓕 u : Spatial) p
    rw [hG]
    let r := ‖p‖ / (K / (2 * Real.pi))
    have hr : ‖(K / (2 * Real.pi))⁻¹ • p‖ = r := by
      change ‖(K / (2 * Real.pi))⁻¹ • p‖ = ‖p‖ / (K / (2 * Real.pi))
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (div_eq_inv_mul _ _).symm
    change (radialGate a a' d' r : ℂ) * (𝓕 u : Spatial) p = _
    by_cases hp : αGate < r ∧ r < βGate
    · rw [hFlat r ⟨hp.1.le, hp.2.le⟩]
      simp
    · have hz : (𝓕 u : Spatial) p = 0 := by
        change (¬ (αGate < ‖(K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3))‖ ∧
          ‖(K / (2 * Real.pi))⁻¹ • (p + (1 / 2 : ℝ) • (0 : Space3))‖ < βGate) → _) ∧ _ at hS
        rw [smul_zero, add_zero, hr] at hS
        exact congrFun (hS.1 hp) i
      rw [hz, mul_zero]
  let Q := exteriorProjection (b + ρ)
  let P := exteriorProjection (b + ρ / 2)
  let F := (scalarFlight t).comp G
  have hQ : ‖Q‖ ≤ 1 := realMultiplier_norm (exteriorIndicator_measurable _) (exteriorIndicator_bound _)
  have hF : ‖F‖ ≤ 1 := by
    have hG : ‖G‖ ≤ 1 := scaledAnnularGate_norm a a' d' K
    exact ((scalarFlight t).opNorm_comp_le G).trans
      (by simpa only [one_mul] using mul_le_mul (scalarFlight_norm t) hG (norm_nonneg G) zero_le_one)
  have hS : ‖Q.comp (F.comp (ContinuousLinearMap.id ℂ Spatial - P))‖ ≤ L * (K ^ N)⁻¹ := by
    have hTime : |t| ≤ (ρ / 2) / 2 := by linarith
    simpa only [P, Q, F, G, show b + ρ / 2 + ρ / 2 = b + ρ by ring] using hSep K hK t hTime
  change ‖Q (scalarFlight t u)‖ ≤ _
  conv_lhs => rw [← hFix]
  calc
    ‖Q (F u)‖ ≤ L * (K ^ N)⁻¹ * ‖u‖ + ‖F‖ * ‖P u‖ := split_exterior Q F P u hQ hS
    _ ≤ L * (K ^ N)⁻¹ * ‖x‖ + 1 * (C * (K ^ N)⁻¹ * ‖x‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x : ComponentSpace Component) i)
        (by positivity)) (mul_le_mul hF (hExterior K hK₀ W E D hD hDn x i) (norm_nonneg _) zero_le_one)
    _ = _ := by ring

end QG.Scalar.Binding.PressureFillingRetainedExterior
