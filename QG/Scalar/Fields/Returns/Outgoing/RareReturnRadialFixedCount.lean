import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialProductWeight

/-! The full prescribed collision lift supplies the fixed-count lower radial comparison. -/
noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering QG.Spectral Canonical LogMass

open private lowerClock_installedBounds FullCollisionCoreBounds.lowerClock_coreK_full_eq
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow
open private lowerClock_coreK from QG.Scalar.Scattering.LowerClock.LowerClockGatedTotal

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem rareReturn_cutoff_sup (ϑ : Cutoff) :
    ∃ D ≥ (0 : ℝ), ∀ t, |ϑ.value t| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((ϑ.smooth 0).continuous.continuousOn)
  refine ⟨max D 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact ((Real.norm_eq_abs (ϑ.value t)) ▸ hD t ht).trans (le_max_left _ _)
  · have hv : ϑ.value t = 0 := by
      by_contra h
      have h' := ϑ.support (subset_closure (show t ∈ Function.support ϑ.value from h))
      exact ht ⟨h'.1.le, h'.2.le⟩
    rw [hv, abs_zero]
    exact le_max_right _ _

private theorem rareReturn_full_collision_band_count (h : FullCollisionCoreBounds p A) (B : ℝ) :
    let y := h.fullSignedRealization
    ∃ M ≥ (0 : ℝ), ∀ n (u : collisionCoreSubmodule y) z,
      boundedEnergy y B u → finiteCount y n u →
      Graph y.K.operator u z → ‖z‖ ≤ M * ((n : ℝ)+1) * ‖(u : y.H.E)‖ := by
  intro y
  let H := lowerClock_installedBounds h
  obtain ⟨M, hM, hbound⟩ := collisionLiftCoreOperator_norm_le
    (symmetric_prescription A c true)
    (prescribedBlock_true_liftIntegrable h.fullSignedPackets A H.ratio_eq H.mark_radius H.integrable_ordinary)
    (prescribedBlock_true_count_bound h.fullSignedPackets A H.ratio_eq H.mark_radius
      H.integrable_ordinary H.ordinary_bound) B
  refine ⟨M, hM, fun n u z hu hN hz => ?_⟩
  have he : z = H.fullCoreOperator u :=
    (graphUnique hz (lowerClock_coreK_graph h.fullSignedRealization_generator u)).trans
      (FullCollisionCoreBounds.lowerClock_coreK_full_eq h u)
  rw [he]
  exact hbound n u hu hN

/-- The exact signed lower map of the full prescribed realization supplies
the homogeneous fixed-count premise used by the comoving pair comparison. -/
theorem rareReturn_radial_fixedCount_of_prescribed_lower
    (h : FullCollisionCoreBounds p A)
    {f : Factors h.fullSignedRealization}
    (R : RadialProduct.Data h.fullSignedPackets A f)
    (G : LowerClockGatedOperator h.fullSignedPackets A R.ϑ R.bands (c.mass * R.M.B))
    (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hB : 0 < c.mass * R.M.B) (hhalf : c.mass * R.M.B ≤ c.mass/2)
    (hR : R.low.shifts = hardShiftData c hB hhalf)
    {δ C q : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hsmall : LowerClockSmallGraph h.fullSignedRealization δ C) (N : ℕ) :
    ∃ η ∈ Ioo (0 : ℝ) (c.mass * R.M.B), ∃ J ≥ (0 : ℝ),
      RareReturnLowerFixedCount R N q η J 6 := by
  obtain ⟨M, hM, hprice⟩ := rareReturn_full_collision_band_count h (c.mass * R.M.B)
  obtain ⟨D, hD, hcut⟩ := rareReturn_cutoff_sup R.ϑ
  obtain ⟨η, hη, J, hJ, hbound⟩ := rareReturn_lowerClock_product_fixedCount R.low G
    h.ratio_eq h.mark_radius hrows h.fullSignedRealization_generator
    (occupationRadialCarrier_restScreen h.fullSignedRealization R.ϑ _)
    hB hhalf hR hδ hC hq hsmall N hD hcut hM hprice
  refine ⟨min η (c.mass * R.M.B / 2), ⟨lt_min hη (by positivity), ?_⟩, J, hJ, ?_⟩
  · exact (min_le_right _ _).trans_lt (by linarith)
  · intro e he heη u hu hN U hU
    exact hbound ⟨he, heη.trans (min_le_left _ _)⟩ hu hN U hU

end QG.Scalar.Fields
