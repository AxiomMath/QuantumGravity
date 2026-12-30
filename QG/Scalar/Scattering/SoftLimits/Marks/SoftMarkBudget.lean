import QG.Scalar.Scattering.Trees.Expansion.DatedBareEnd
import QG.Scalar.Scattering.DatedPackets.DatedTestExpansion

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n : ℕ} {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c}

open private layer_degree from QG.Scalar.Scattering.DatedPackets.DatedCoefficientBudget

/-- The bare coefficients of ordered tests in the scaled Cartesian ball obey
the occupation, energy and norm budgets uniformly over dates and residue maps. -/
theorem DatedFlightColumns.bare_test_budget
    (D : ∀ j : Fin n → MarkKind, DatedFlightColumns z S T j) (i : EndKind n)
    (hT : OrderedVertex S σ T) (white : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hΓ : DatedRotation x S Z Γ) {d : ℕ} (hd : n ≤ d) {ρ H : ℝ}
    (hρ : 0 < ρ) (hH : 0 ≤ H) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ {r : ℝ} (Y : DatedResidueFamily z n (a*ρ)⁻¹ r),
      ∀ t u, DatedTest c (a*ρ) H u → ∀ k ≤ d, let v := bareCoefficient D Γ Y i t u k
        DatedDegree S n k v ∧ boundedEnergy x (datedBudget a ^ 5) v ∧
        ‖v‖ ≤ (datedBudget a ^ 5)^k * K := by
  let j := i.getD (fun _ => .both)
  have hη : (0 : ℝ) < 1/50 := by norm_num
  obtain ⟨K, hK, hTr⟩ := (D j).truncate hT white hF hΓ hd hη (by norm_num)
  obtain ⟨_, _, hPrice⟩ := (D j).path_price hT white hF hΓ hd hη
  have hL : Tendsto (fun a : ℝ => (a*ρ)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.atTop_mul_const (inv_pos.mpr hρ)
  refine ⟨K*H, mul_nonneg hK hH, ?_⟩
  filter_upwards [hL.eventually hTr, hL.eventually hPrice, hL.eventually (datedResidue_maps z j hη),
    datedBudget_dominates 1 hρ, datedBudget_dominates c.hbar hρ, eventually_mem_nhdsWithin]
    with a htail hpath hmaps h₁ h₂ ha
  change 0 < a at ha
  obtain ⟨P⟩ := hmaps
  intro r Y t u hu k hk
  dsimp only
  obtain ⟨ho, hn, hs⟩ := hu
  have hball : ∀ᵐ q ∂volume, cartesian c u q ≠ 0 → ∀ l, ‖q l‖ ≤ 1/(a*ρ)⁻¹ := by
    simpa only [one_div, inv_inv] using hs
  have hraw :
      DatedDegree S n k ((D j).coefficient Γ (Y j) t u k) ∧
      boundedEnergy x (datedBudget a ^ 5) ((D j).coefficient Γ (Y j) t u k) ∧
      ‖(D j).coefficient Γ (Y j) t u k‖ ≤ (datedBudget a ^ 5)^k * (K*H) := by
    rw [(D j).coefficient_agree Γ (Y j) P t ho hball k]
    have hcols := layer_degree hd hk (fun e => e.column (D j) Γ P t u)
      (S := S) (E := datedBudget a ^ 5) (fun e he =>
        let hv := hpath P e he t u ho hball
        ⟨hv.1, boundedEnergy_mono h₂.2 hv.2.1⟩)
    refine ⟨hcols.1, hcols.2, ((htail P t u ho hball).1 k hk).trans ?_⟩
    have hscale : (a*ρ)⁻¹ ^ (-1+1/50 : ℝ) ≤ datedBudget a ^ 5 := by
      simpa only [one_mul] using h₁.2
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hscale k)
      (mul_le_mul_of_nonneg_left hn hK) (mul_nonneg hK (Real.sqrt_nonneg _)) (by
        unfold datedBudget
        positivity)
  cases i with
  | some j' => exact hraw
  | none =>
    by_cases hk₀ : k = 0
    · subst k
      rw [bare_zero D Γ Y none t hF ho, ← (D j).coefficient_zero Γ (Y j) hF t ho]
      exact hraw
    · simp only [bareCoefficient, ite_eq_right hk₀]
      refine ⟨fun m hm => (hm (map_zero _)).elim, map_zero _, ?_⟩
      rw [norm_zero, datedBudget]
      positivity

end QG.Scalar.Scattering
