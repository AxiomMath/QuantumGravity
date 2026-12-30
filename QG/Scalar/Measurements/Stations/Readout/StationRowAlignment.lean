import QG.Scalar.Measurements.Stations.Readout.StationRowIdealPorts
import QG.Scalar.Measurements.Stations.Readout.StationRowRelative

/-! A single relative quadratic for the writer followed by every enabled reader. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

open private pulseSharpMul from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationHilbertSchmidt_nonneg from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal
open private stationRowSolve_hs_add from QG.Scalar.Measurements.Stations.Readout.StationRowSolve

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem stationRowAlignment_cost {α β : Type} [Fintype α] [Fintype β]
    {G : Matrix α β ℝ} {δ : ℝ} (h : ‖G‖ ≤ δ) :
    stationHilbertSchmidt G ≤ Real.sqrt (Fintype.card β:ℝ) * δ := by
  refine (stationMomentRankCost G).trans (mul_le_mul ?_ h (norm_nonneg _) (Real.sqrt_nonneg _))
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Matrix.rank_le_card_width G))

/-- The two chronological products act in the same joint space. The logarithm
is small on the scale of the two full synthesis errors times square roots of
the respective widths. There is no sum of per-row Hilbert–Schmidt costs. -/
theorem stationRowAlignment {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ τ Row Row' : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype τ]
      (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
      (Z' : Matrix (AxisIndex γ) (AxisIndex τ) ℝ)
      (A G : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      (A' G' : Matrix (AxisIndex α) (AxisIndex τ) ℝ),
    symplecticAdjoint X * X = 1 → symplecticAdjoint Z * Z = 1 → symplecticAdjoint Z' * Z' = 1 →
    symplecticAdjoint X * Z = 0 → symplecticAdjoint X * Z' = 0 →
    symplecticAdjoint A * A = 1 → symplecticAdjoint A' * A' = 1 →
    ‖X‖ ≤ M → ‖Z‖ ≤ M → ‖Z'‖ ≤ M → ‖A‖ ≤ M → ‖G‖ ≤ M → ‖A'‖ ≤ M → ‖G'‖ ≤ M →
    ∀ (ports : Row → Finset β) (l : List Row) (ports' : Row' → Finset τ) (l' : List Row')
      (k : ℕ),
    l.Pairwise (fun i j => Disjoint (ports i) (ports j)) → l.length+1 ≤ 2^k →
    l'.Pairwise (fun i j => Disjoint (ports' i) (ports' j)) → l'.length+1 ≤ 2^k →
    (∀ i ∈ l, let H := stationRowRestrict G (fun j : ↥(ports i) => j.val)
      symplecticAdjoint H * H = 1) →
    (∀ i ∈ l', let H := stationRowRestrict G' (fun j : ↥(ports' i) => j.val)
      symplecticAdjoint H * H = 1) →
    ∀ {δ δ' : ℝ}, ‖G-A‖ ≤ δ → ‖G'-A'‖ ≤ δ' →
    δ ≤ 1/2 → δ' ≤ 1/2 → (k:ℝ)*(2*M*δ) ≤ 1/2 → (k:ℝ)*(2*M*δ') ≤ 1/2 →
    let cost := C * (Real.sqrt (Fintype.card (AxisIndex β):ℝ)*δ +
      Real.sqrt (Fintype.card (AxisIndex τ):ℝ)*δ')
    cost ≤ 1/8 →
    let V := stationRowExchangeWord X Z G ports l * stationRowExchangeWord X Z' G' ports' l'
    let W := stationRowExchangeWord X Z A ports l * stationRowExchangeWord X Z' A' ports' l'
    ∃ K : Matrix (AxisIndex γ) (AxisIndex γ) ℝ,
      symplecticAdjoint K = -K ∧ NormedSpace.exp K * W = V ∧
      let B := stationPulseCoefficient K
      Bᵀ = B ∧ (-4:ℝ) • (B * symplecticMatrix γ) = -K ∧ stationHilbertSchmidt B ≤ cost := by
  obtain ⟨H,hH,hWord⟩ := stationRowWord hM
  refine ⟨H^4,one_le_pow₀ hH,?_⟩
  intro α β γ τ Row Row' _ _ _ _ X Z Z' A G A' G' hX hZ hZ' hXZ hXZ' hA hA' hx hz hz' ha hg ha' hg'
    ports l ports' l' k hd hk hd' hk' hGram hGram' δ δ' hδ hδ' hd₀ hd₁ hk₀ hk₁ cost hCost V W
  let V₀ := stationRowExchangeWord X Z G ports l
  let V₁ := stationRowExchangeWord X Z' G' ports' l'
  let W₀ := stationRowExchangeWord X Z A ports l
  let W₁ := stationRowExchangeWord X Z' A' ports' l'
  let e := Real.sqrt (Fintype.card (AxisIndex β):ℝ)*δ
  let e' := Real.sqrt (Fintype.card (AxisIndex τ):ℝ)*δ'
  have hH₀ := zero_le_one.trans hH
  obtain ⟨hv₀,hw₀,hV₀,hW₀,_,hD₀⟩ :=
    hWord X Z A G hX hZ hXZ hA hx hz ha hg ports l k hd hk hGram hδ hd₀ hk₀ le_rfl
  obtain ⟨hv₁,hw₁,hV₁,hW₁,_,hD₁⟩ :=
    hWord X Z' A' G' hX hZ' hXZ' hA' hx hz' ha' hg' ports' l' k hd' hk' hGram' hδ' hd₁ hk₁ le_rfl
  have hSymp (U T : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)
      (hu : symplecticAdjoint U * U = 1) (ht : symplecticAdjoint T * T = 1) :
      symplecticAdjoint (U*T) * (U*T) = 1 := by
    rw [pulseSharpMul, Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticAdjoint U),
      hu, one_mul, ht]
  have hHS : stationHilbertSchmidt (V-W) * ‖W‖ ≤ cost := by
    have hDiff : V-W = (V₀-W₀)*V₁ + W₀*(V₁-W₁) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    have hD : stationHilbertSchmidt (V₀-W₀) ≤ H*e :=
      hD₀.trans (mul_le_mul_of_nonneg_left (stationRowAlignment_cost hδ) hH₀)
    have hD' : stationHilbertSchmidt (V₁-W₁) ≤ H*e' :=
      hD₁.trans (mul_le_mul_of_nonneg_left (stationRowAlignment_cost hδ') hH₀)
    have h₀ : stationHilbertSchmidt ((V₀-W₀)*V₁) ≤ H*e*H :=
      (stationRowIdeal _ _).2.trans (mul_le_mul hD hV₁ (norm_nonneg _)
        ((stationHilbertSchmidt_nonneg _).trans hD))
    have h₁ : stationHilbertSchmidt (W₀*(V₁-W₁)) ≤ H*(H*e') :=
      (stationRowIdeal _ _).1.trans (mul_le_mul hW₀ hD' (stationHilbertSchmidt_nonneg _) hH₀)
    have hDiffHS : stationHilbertSchmidt (V-W) ≤ H*e*H + H*(H*e') := by
      rw [hDiff]
      exact (stationRowSolve_hs_add _ _).trans (add_le_add h₀ h₁)
    have hW : ‖W‖ ≤ H*H :=
      (norm_mul_le W₀ W₁).trans (mul_le_mul hW₀ hW₁ (norm_nonneg _) hH₀)
    refine (mul_le_mul hDiffHS hW (norm_nonneg _)
      ((stationHilbertSchmidt_nonneg _).trans hDiffHS)).trans_eq ?_
    change _ = H^4 * (e + e')
    ring
  have hOp := (mul_le_mul_of_nonneg_right (stationRowOp (V-W)) (norm_nonneg W)).trans hHS
  obtain ⟨K,hK,hExp,hB,hGen,_,hBound⟩ :=
    stationRowRelative V W (hSymp V₀ V₁ hv₀ hv₁) (hSymp W₀ W₁ hw₀ hw₁) (hOp.trans hCost)
  exact ⟨K,hK,hExp,hB,hGen,hBound.trans hHS⟩

end QG.Scalar.Measurements.Stations
