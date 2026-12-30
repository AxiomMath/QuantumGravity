import QG.Scalar.Scattering.Clustering.FastFlowCorrection
import QG.Scalar.Scattering.LowerClock.LowerClockDataEnds
import QG.Scalar.Scattering.LowerClock.LowerGainInsert
import QG.Scalar.Scattering.LowerClock.LowerGainPrices

/-! The insertion derivative on the small-energy, finite-count input columns. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialGroup Fields

open private lowerGain_splice_action_small from QG.Scalar.Scattering.LowerClock.LowerGainInsert
open private lowerClock_free_boundedEnergy lowerClock_free_finiteCount
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- On energy at most `2 * b^5` and counts at most `N`, the inserted
flow has a derivative bounded by a uniform multiple of `b^9 * ‖u‖`. -/
theorem fastInsertion_column_count (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b^5 ≤ η →
      ∀ {u : x.H.E}, boundedEnergy x (2 * b^5) u → finiteCount x N u →
        FastFlowColumn L.insert (K * b^9 * ‖u‖) u := by
  obtain ⟨G⟩ := hp.gated
  obtain ⟨δ, hδ, C, hC, hgraph⟩ := lowerGain_small_graph h g hp.ordinary
  obtain ⟨ε, hε, M, hM, hbound⟩ := lowerGain_splice_action_small G h.ratio_eq h.mark_radius
    hp.rows hgain g L.total (occupationRadialCarrier_restScreen x ϑ _) hδ hC hgraph
    (ρ := 1 / 5) (by norm_num) (by norm_num)
  refine ⟨ε / 2, by positivity, M * ((N : ℝ) + 1) * (2 : ℝ)^(2 - (1 / 5 : ℝ)), by positivity, ?_⟩
  intro b hb hbε u hu hcount t
  let v : collisionCoreSubmodule x := ⟨x.F.free t u, N, 2 * b^5,
    lowerClock_free_boundedEnergy t hu, lowerClock_free_finiteCount t hcount⟩
  have hE : 2 * b^5 ∈ Ioc 0 ε := ⟨by positivity, by linarith⟩
  refine ⟨lowerClock_spliceAction g L.total G v,
    rareReturn_lowerClock_insert_derivative G h.ratio_eq h.mark_radius hp.rows
      g L.total L.insert L.lifted v, ?_⟩
  have hpow : (2 * b^5)^(2 - (1 / 5 : ℝ)) = (2 : ℝ)^(2 - (1 / 5 : ℝ)) * b^9 := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    calc
      (b^5)^(2 - (1 / 5 : ℝ)) = b^((5 : ℝ) * (2 - 1 / 5)) := by
        rw [Real.rpow_mul hb.le, Real.rpow_ofNat]
      _ = b^(9 : ℝ) := by norm_num
      _ = b^9 := Real.rpow_natCast b 9
  have hv := (hbound hE N v (lowerClock_free_boundedEnergy t hu)
    (lowerClock_free_finiteCount t hcount)).2
  change ‖lowerClock_spliceAction g L.total G v‖ ≤
    M * ((N : ℝ) + 1) * (2 * b^5)^(2 - (1 / 5 : ℝ)) * ‖x.F.free t u‖ at hv
  rw [hpow, free_norm] at hv
  exact hv.trans_eq (by ring)

/-- On energy at most `2 * b^5` and counts at most four, the inserted
flow has a derivative bounded by a uniform multiple of `b^9 * ‖u‖`. -/
theorem fastInsertion_column (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hgain : LowerGainOrdinaryRows p A) :
    ∃ η > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b^5 ≤ η →
      ∀ {u : x.H.E}, boundedEnergy x (2 * b^5) u → finiteCount x 4 u →
        FastFlowColumn L.insert (K * b^9 * ‖u‖) u :=
  fastInsertion_column_count L hp h g hgain 4

end QG.Scalar.Scattering
