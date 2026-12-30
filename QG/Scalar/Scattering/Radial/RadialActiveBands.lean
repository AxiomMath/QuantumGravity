import QG.Scalar.Scattering.Radial.RadialScalarWaves
import QG.Canonical.ActiveBands
import Mathlib.Analysis.Normed.Group.Tannery

/-! Scalar radial limits for the widths in finite lower-clock band truncations. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass QG.Canonical.ActiveBands

/-- The radial columns used by any fixed finite truncation of the active bands
have a common time threshold at each tolerance. Both active sides can apply
this bound on their own scalar radial fibres. -/
theorem activeBand_radial_free_conjugates_uniform (d : Data) (N : ℕ)
    (ϑ : Cutoff) (v : Space3) (outgoing : Bool) (u : Lp ℂ 2 (volume : Measure ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in (if outgoing then atTop else atBot), ∀ j ≤ N,
      ‖freeRadialPhase ϑ v (-t)
          (radialFourierOperator ϑ (width d j) (freeRadialPhase ϑ v t u)) -
        (if outgoing then Complex.I else -Complex.I) • u‖ < ε := by
  obtain ⟨k, -, hk⟩ := (Finset.range (N + 1)).exists_min_image (width d)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
  filter_upwards [radialFourierOperator_free_conjugates_uniform ϑ v
    (width_bounds d k).1 outgoing u hε] with t ht j hj
  exact ht (width d j) (hk j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- On a scalar radial fibre at fixed positive angular separation, the
actual original or other angular partition weights sum the dyadic radial
conjugates to the same signed scalar. -/
theorem activeBand_angular_radial_free (d : Data) (σ : ℝ) (hσ : 0 < σ)
    (original : Bool) (ϑ : Cutoff) (v : Space3) (outgoing : Bool)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun t : ℝ => ∑' k, d.angular k σ • freeRadialPhase ϑ v (-t)
      (radialFourierOperator ϑ (width d (if original then 2*k+1 else 2*k+2))
        (freeRadialPhase ϑ v t u)))
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • u)) := by
  let l : Filter ℝ := if outgoing then atTop else atBot
  let z := (if outgoing then Complex.I else -Complex.I) • u
  let K := radialMultiplierBound ϑ * ‖u‖
  let w := fun k : ℕ => width d (if original then 2*k+1 else 2*k+2)
  let V := fun (t : ℝ) (k : ℕ) => freeRadialPhase ϑ v (-t)
    (radialFourierOperator ϑ (w k) (freeRadialPhase ϑ v t u))
  have hnorm (t : ℝ) (k : ℕ) : ‖V t k‖ ≤ K := by
    dsimp only [V, K]
    rw [(freeRadialPhase ϑ v (-t)).norm_map, ← (freeRadialPhase ϑ v t).norm_map u]
    exact ((radialFourierOperator ϑ (w k)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (radialFourierOperator_norm_le ϑ (w k)) (norm_nonneg _))
  have hlim (k : ℕ) : Tendsto (fun t => d.angular k σ • V t k) l (𝓝 (d.angular k σ • z)) :=
    (radialFourierOperator_free_conjugates ϑ v (width_bounds d _).1 outgoing u).const_smul _
  have hs : Summable (fun k => d.angular k σ * K) := (d.sum_one σ hσ).summable.mul_right K
  have he : ∀ᶠ t in l, ∀ k : ℕ, ‖d.angular k σ • V t k‖ ≤ d.angular k σ * K := by
    refine Eventually.of_forall fun t k => (norm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (d.nonneg k σ)]
    exact mul_le_mul_of_nonneg_left (hnorm t k) (d.nonneg k σ)
  have ht := tendsto_tsum_of_dominated_convergence hs hlim he
  have hz : (∑' k, d.angular k σ • z) = z := by
    rw [((d.sum_one σ hσ).smul_const z).tsum_eq, one_smul]
  change Tendsto (fun t => ∑' k, d.angular k σ • V t k) l (𝓝 z)
  simpa only [hz] using ht

end QG.Scalar.Scattering
