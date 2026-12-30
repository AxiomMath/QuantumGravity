import QG.Scalar.Scattering.LowerClock.LowerClockBandSlots

/-! The infinite angular sum at fixed occupation cutoff. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass
open Canonical.LowerClock (cut)

variable {c : Constants} {x : Realized c}

open private lowerClock_cut_adjoint from QG.Scalar.Scattering.LowerClock.LowerClockSlotEntry

private theorem lowerClock_cut_count (B : ℝ) (N : ℕ) (u : x.H.E) :
    finiteCount x N (cut x B N u) := by
  apply (finiteCount_iff N _).mpr
  intro k hk
  filter_upwards [LowerClock.cut_wave x B N k u] with z hz
  rw [hz, ite_eq_right (fun h => (Finset.mem_Icc.mp h.1).2.not_gt hk)]
  rfl

private theorem lowerClock_cut_idempotent (B : ℝ) (N : ℕ) (u : x.H.E) :
    cut x B N (cut x B N u) = cut x B N u := by
  apply wave_extensionality x.F
  intro n
  filter_upwards [LowerClock.cut_wave x B N n (cut x B N u),
    LowerClock.cut_wave x B N n u] with z h₁ h₂
  rw [h₁, h₂]
  split_ifs <;> rfl

/-- On a fixed physical occupation compression of the represented angular
series, both signed free limits are the sum of the corresponding bare
band operators. The bare operators are summable in operator norm. -/
theorem lowerClock_cutBands_free_tendsto (p : Packets x) (A : CollisionData)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ (G : LowerClockGatedOperator p A ϑ d B) (N : ℕ),
      ∃ Y : ℕ → Op x.H, Summable (fun b => ‖Y b‖) ∧
        (∀ b u v, ⟪v, Y b u⟫_ℂ =
          ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s - 1),
            RadialForms.lifted x
              (RadialForms.entry p (ActiveBands.block d A c b (a-n) (s-n))) n
              (cut x B N u) (cut x B N v)) ∧
        (∀ out u, Tendsto (fun t => delayFreeConjugate x (cut x B N * G.op * cut x B N) t u)
          (times out) (𝓝 ((if out then -Complex.I/2 else Complex.I/2) • (∑' b, Y b) u))) := by
  obtain ⟨E₁, hE₁, hband⟩ := lowerClock_cutBand_free_operators p A d hA hS hrows ϑ
  obtain ⟨E₂, hE₂, hsum⟩ := lowerClock_bandOperators p A ϑ d hA hS hrows
  refine ⟨min E₁ E₂, lt_min hE₁ hE₂, fun B hB G N => ?_⟩
  let P := cut x B N
  have hP : P.adjoint = P := lowerClock_cut_adjoint B N
  obtain ⟨R, hR, hG, hentry⟩ := hsum B ⟨hB.1, hB.2.trans (min_le_right _ _)⟩ G
  choose X Y hX hY hlim using fun b => hband B ⟨hB.1, hB.2.trans (min_le_left _ _)⟩ b N
  let C := ContinuousLinearMap.mulLeftRight ℂ (Op x.H) P P
  have he (b : ℕ) : X b = C (R b) := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.mulLeftRight_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      ← P.adjoint_inner_left, hP, hX]
    let q (w : x.H.E) : collisionCoreSubmodule x :=
      ⟨P w, N, B, LowerClock.cut_boundedEnergy x B N w, lowerClock_cut_count B N w⟩
    have h := hentry b N (q u) (q v) (lowerClock_cut_count B N u) (lowerClock_cut_count B N v)
    change ⟪P v, R b (P u)⟫_ℂ =
      LowerClock.band p A ϑ d b N (P (P u)) (P (P v)) at h
    rw [lowerClock_cut_idempotent, lowerClock_cut_idempotent] at h
    exact h.symm
  have hnorm (b : ℕ) : ‖X b‖ ≤ ‖C‖ * ‖R b‖ := by
    rw [he]
    exact C.le_opNorm _
  have hXsum : Summable (fun b => ‖X b‖) :=
    (hR.mul_left ‖C‖).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have hs : HasSum X (P * G.op * P) := by
    simpa only [← he, C, ContinuousLinearMap.mulLeftRight_apply] using C.hasSum hG
  have hYbound (b : ℕ) : ‖Y b‖ ≤ 2 * ‖X b‖ := by
    refine (Y b).opNorm_le_bound (by positivity) fun u => ?_
    have hn (t : ℝ) : ‖delayFreeConjugate x (X b) t u‖ ≤ ‖X b‖ * ‖u‖ := by
      rw [delayFreeConjugate_apply, free_norm, ← free_norm t u]
      exact (X b).le_opNorm _
    have h := hlim b true u
    change Tendsto _ atTop (𝓝 ((-Complex.I/2) • Y b u)) at h
    have hprice := le_of_tendsto' h.norm hn
    rw [norm_smul, show ‖(-Complex.I/2 : ℂ)‖ = 1/2 by norm_num [norm_div]] at hprice
    linarith
  have hYsum : Summable (fun b => ‖Y b‖) :=
    (hXsum.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) hYbound
  refine ⟨Y, hYsum, hY, fun out u => ?_⟩
  let α : ℂ := if out then -Complex.I/2 else Complex.I/2
  have h := lowerClock_bandOperator_sum_free_tendsto X (P * G.op * P) hXsum hs u
    (fun b => α • Y b u) (fun b => hlim b out u)
  have hmap := ((ContinuousLinearMap.apply ℂ x.H.E u).hasSum hYsum.of_norm.hasSum).const_smul α
  change HasSum (fun b => α • Y b u) (α • (∑' b, Y b) u) at hmap
  rw [hmap.tsum_eq] at h
  exact h

end QG.Scalar.Scattering
