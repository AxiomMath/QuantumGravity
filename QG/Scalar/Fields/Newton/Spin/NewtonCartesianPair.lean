import QG.Scalar.Fields.Newton.Spin.NewtonSpinSlice
import QG.Scalar.Fields.Newton.Spin.NewtonSpinRow
import QG.Scalar.Fields.Newton.Spin.NewtonCountWindow
import QG.Scalar.Fields.Newton.Spin.NewtonAnnularTotal
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockBoseAverage
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockWindow

/-! Coherent pairings of the exact count-windowed Cartesian Wick series. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Scattering FittedCartesianSymmetry
open private trialAnnularFockChangedLegSlice_apply
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockBoseAverage
open private trialCartesianAnnularRow trialUnchangedEnergy_measurable
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries

set_option autoImplicit false

private theorem newton_divided_ladder_split (r : ℝ) (o i s : ℕ) :
    (trialDividedLadderFactor r o i s : ℂ) =
      ((r : ℂ) ^ o)⁻¹ * ((r : ℂ) ^ i)⁻¹ *
        ((Real.sqrt (((s+o).factorial : ℝ) / s.factorial) : ℂ) *
          (Real.sqrt (((s+i).factorial : ℝ) / s.factorial) : ℂ)) := by
  have h : trialDividedLadderFactor r o i s =
      (r ^ o)⁻¹ * (r ^ i)⁻¹ *
        (Real.sqrt (((s+o).factorial : ℝ) / s.factorial) *
          Real.sqrt (((s+i).factorial : ℝ) / s.factorial)) := by
    rw [trialDividedLadderFactor, Real.sqrt_mul (Nat.cast_nonneg _), pow_add,
      Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
      div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  exact_mod_cast h

variable {c : Constants} (x : Realized c) {V : Set Space3} (hV : MeasurableSet V)
    {m n : ℕ} {R C : ℝ}
    {K : Spins (m+2) → Spins (n+2) → Shell (m+2) × Shell (n+2) → ℂ}
    (hR : 0 ≤ R) (hmK : ∀ d e, Measurable (K d e)) (hC : ∀ d e z, ‖K d e z‖ ≤ C)
    (hK : ∀ d e {z}, K d e z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))

local notation "φ[" k "," hf "]" => newtonSpinProduct k (newton_indicator_amp hV hf)
local notation "Z[" f "]" => x.F.expVec f
local notation "P[" s "," d "]" => trialAnnularProjection x.F hV s d
local notation "A[" s "," d "]" => trialCartesianAnnularRow hV c hR hmK hC hK 0 s d

private theorem newton_cartesian_slice_pair (r : ℝ) (s d : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪Z[f], trialAnnularFockSlice x.F hV (m+2) (n+2) s d r A[s,d] (Z[g])⟫_ℂ =
      ((r : ℂ) ^ (m+2))⁻¹ * ((r : ℂ) ^ (n+2))⁻¹ *
        ⟪φ[m+2,hf], newtonSpinRow c hR hmK hC hK (φ[n+2,hg])⟫_ℂ *
        ⟪P[s,d] (Z[f]), P[s,d] (Z[g])⟫_ℂ := by
  let τ := spectatorMeasure V s d
  let hE := trialUnchangedEnergy_measurable s d
  let T := spatialTrialActiveSpinRow c τ hE hR hmK hC hK 0
  let u := trialAnnularFockChangedLegInput x.F hV s d (m+2) (Z[f])
  let v := trialAnnularFockChangedLegInput x.F hV s d (n+2) (Z[g])
  let α : ℂ := Real.sqrt (((s+(m+2)).factorial : ℝ) / s.factorial)
  let β : ℂ := Real.sqrt (((s+(n+2)).factorial : ℝ) / s.factorial)
  have hRow := newtonSpinRow_factor_ae c hR hmK hC hK τ hE (newtonSpectator V g)
    (φ[n+2,hg]) (β • v) (newton_annular_factor_ae x.F hV s d (n+2) hg)
  have hPair := newton_spin_pair τ (m+2) (α • u) (T (β • v))
    (newtonSpectator V f) (newtonSpectator V g) (φ[m+2,hf])
    (newtonSpinRow c hR hmK hC hK (φ[n+2,hg]))
    (newton_annular_factor_ae x.F hV s d (m+2) hf) hRow
  have hα : conj α = α := Complex.conj_ofReal _
  rw [map_smul, inner_smul_left, inner_smul_right, hα, ← mul_assoc,
    newton_spectator_pair x.F hV s d hf hg] at hPair
  rw [trialCartesianAnnularRow, trialAnnularFockChangedLegSlice_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  change (trialDividedLadderFactor r (m+2) (n+2) s : ℂ) * ⟪u, T v⟫_ℂ = _
  have hLadder : (trialDividedLadderFactor r (m+2) (n+2) s : ℂ) =
      ((r : ℂ) ^ (m+2))⁻¹ * ((r : ℂ) ^ (n+2))⁻¹ * (α * β) :=
    newton_divided_ladder_split r (m+2) (n+2) s
  rw [hLadder, mul_assoc (_ * _) (α * β), hPair]
  ring

variable (j : ℕ) (a : ℝ) {r B : ℝ} (hr : 1 ≤ r) (hB : 0 ≤ B)

local notation "W[" k "]" => newtonCountWindow x.F hV j a r k
local notation "w[" s "," k "]" => (trialAnnularEnergyWindow j a (((s + k : ℕ) : ℝ) / r ^ 2) : ℂ)

/-- The zero-time coherent pairing separates the active spin row from
the two shifted count windows on the common spectator occupations. -/
theorem newton_cartesian_pair (hSupport : ∀ y, B < y → trialAnnularEnergyWindow j a y = 0)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    ⟪Z[f], trialWindowedCartesianFockSeries x hV hR hmK hC hK hr hB
      (trialAnnularEnergyWindow j a) 0 (Z[g])⟫_ℂ =
      ((r : ℂ) ^ (m+2))⁻¹ * ((r : ℂ) ^ (n+2))⁻¹ *
        ⟪φ[m+2,hf], newtonSpinRow c hR hmK hC hK (φ[n+2,hg])⟫_ℂ *
        ⟪W[m+2] (Z[f]), W[n+2] (Z[g])⟫_ℂ := by
  let k : ℂ := ((r : ℂ) ^ (m+2))⁻¹ * ((r : ℂ) ^ (n+2))⁻¹ *
    ⟪φ[m+2,hf], newtonSpinRow c hR hmK hC hK (φ[n+2,hg])⟫_ℂ
  have hWindow (i s d : ℕ) (u : x.H.E) : P[s,d] (W[i] u) = w[s,i] • P[s,d] u := by
    unfold newtonCountWindow
    rw [trialAnnularProjection_window x.F hV _ r
      (fun y => trialAnnularEnergyWindow_bound j a (y + (i : ℝ) / r^2)) s d u,
      Nat.cast_add, add_div]
  have hSeries := (innerSL ℂ (Z[f])).hasSum
    (trialWindowedCartesianFockSeries_hasSum x hV hR hmK hC hK hr hB
      (trialAnnularEnergyWindow j a) (trialAnnularEnergyWindow_bound j a) hSupport 0 (Z[g]))
  have hCounts := (newton_annular_pair x.F hV (W[m+2] (Z[f])) (W[n+2] (Z[g]))).mul_left k
  refine hSeries.unique (hCounts.congr_fun ?_)
  rintro ⟨s, d⟩
  change ⟪Z[f], w[s,m+2] • (w[s,n+2] •
      trialAnnularFockSlice x.F hV (m+2) (n+2) s d r A[s,d] (Z[g]))⟫_ℂ =
    k * ⟪P[s,d] (W[m+2] (Z[f])), P[s,d] (W[n+2] (Z[g]))⟫_ℂ
  rw [hWindow, hWindow, inner_smul_left, Complex.conj_ofReal,
    inner_smul_right, inner_smul_right, inner_smul_right,
    newton_cartesian_slice_pair x hV hR hmK hC hK r s d hf hg]
  dsimp only [k]
  ring

end QG.Scalar.Fields
