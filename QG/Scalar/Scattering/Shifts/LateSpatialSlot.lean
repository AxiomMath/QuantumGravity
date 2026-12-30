import QG.Scalar.Scattering.Shifts.LateSpatialMode
import QG.Scalar.Scattering.Shifts.LateShiftLift

/-! The two count and energy projections and the sum over all
positive partitions at a physical spatial slot. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

private theorem late_gate_order {c : Constants} {n J : ℕ} {E : ℝ}
    (hn : n ≤ J) (h : E ≤ c.mass * Real.exp (-((J : ℝ)^2))) :
    E ≤ c.mass * Real.exp (-((n : ℝ)^2)) :=
  h.trans (mul_le_mul_of_nonneg_left (Real.exp_monotone (neg_le_neg
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _))) (planck_pos c).le)

theorem late_spatial_slot (c : Constants) (m l n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
      {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
      {d : FieldChart μ m} {f : FieldChart ν l} {H : (Shell n × Space3) × Y × X → ℂ}
      (h : FieldFibreBound (fieldChartBase n) μ ν H) {x : Realized c} (ϑ : Cutoff)
      (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {J N : ℕ} {t E D L A η B : ℝ},
      0 ≤ A → 0 ≤ D → 0 ≤ L → 0 ≤ E → 2*E ≤ c.hbar → η ∈ Ioc (0 : ℝ) 1 →
      1 ≤ |t| *η^6 → L ≤ D*(|t| *η^3) → LateSpatialFit c d f H A → 2*E < B →
      2*E ≤ c.mass * Real.exp (-((J : ℝ)^2)) → 2+m+n ≤ J → 2+l+n ≤ J →
      ∀ {u : x.H.E}, LateManyWave x N t E D L u →
        LateManyApprox x J t (2*E) (C*(A*D*η)) (C*(A*D)) (C*(A*(D+L)/η^4))
          (lateSpatialOp ϑ B J n a d f i j h.operator u) := by
  obtain ⟨P,hP,hp⟩ := late_spatial_mode c m l n
  let I := (Finset.univ : Finset (SignedPhasePartition (2+m+n)))
  refine ⟨I.card * P,by positivity,?_⟩
  intro X Y _ _ μ ν _ _ d f H h x ϑ a i j J N t E D L A η B
    hA hD hL hE he hη ht hl hfit hB hcap hj hk u hu
  have hE' : E ≤ 2*E := by linarith
  obtain ⟨v,hv,hr⟩ := hu.raw ϑ a i (hE'.trans_lt hB)
    (late_gate_order hj (hE'.trans hcap)) hj hD hL
  simp only [lateSpatialOp,comp_apply,hv,map_sum]
  rw [show I.card*P*(A*D*η) = I.card*(P*A*D*η) by ring,
    show I.card*P*(A*D) = I.card*(P*A*D) by ring,
    show I.card*P*(A*(D+L)/η^4) = I.card*(P*A*(D+L)/η^4) by ring]
  apply LateManyApprox.sum_const I
  intro π _
  rcases hr π with hz | ⟨hπ,g,hg,hs⟩
  · simp only [hz,map_zero]
    exact LateManyApprox.small (by rw [norm_zero]; positivity [hη.1]) (by positivity)
      (by positivity [hη.1])
  exact hp h ϑ a i j hA hD hL he hη ht hl hfit hB (late_gate_order hk hcap)
    hk (v π) hπ hg hs

end QG.Scalar.Scattering
