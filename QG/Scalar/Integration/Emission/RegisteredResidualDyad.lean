import QG.Scalar.Integration.Emission.RegisteredResidualSlice
import QG.Scalar.Integration.Emission.RegisteredResidualProjection
import QG.Scalar.Integration.Emission.RegisteredAdmittedBand
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSignedGram

/-! At fixed dyad and depth the projection of a bounded-energy
input belongs to the closed span of the low residual slices. The
chart contributions need not have disjoint total-energy windows. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical Canonical.PolygonView
open Canonical.BH.IdleLaw (Live Feed)
open QG.Scalar.Binding.HardLarge (insert_energy chart_energy_le)
open QG.Scalar.Microscopic.PhysicalAdmittedDepths (level level_project level_fixed_iff space)
open QG.Scalar.Microscopic.PhysicalAdmittedSignedGram (orderedCoordinates_of_key cross_key_inner)
open private elementary_mem_generators dyadElementary dyad_span from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {barrier : Barrier} {Y : Canonical.BH.System w f J barrier}
    (W : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family Y)
    {feed : ∀ s : Live Y, Feed QG.Scalar.Binding.radiusCalibration (W.table.atKey s)}
    {IZ : Iso x.H x.H}
    (D : ∀ s : Live Y, EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration (W.table.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (W.table.atKey s).d (W.table.atKey s).polygonShapes IZ)

def lowDyad (d j : ℕ) (t : ℝ) : Set x.H.E :=
  {v | ∃ q : Live Y, q.val.1 = j ∧ v ∈ slice (D q) d (Iic t)}

theorem low_mem {d j : ℕ} {t : ℝ} {v : x.H.E}
    (hv : v ∈ lowDyad W D d j t) : v ∈ space D d j := by
  obtain ⟨q, hq, hv⟩ := hv
  exact subset_closure (Submodule.subset_span
    (show v ∈ QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators D d j from
      ⟨q, hq, elementary_mem_generators (D q) d (slice_subset_elementary (D q) d _ hv)⟩))

theorem low_image (d j : ℕ) (t : ℝ) :
    IZ '' lowDyad W D d j t = lowDyad W D (d+1) j t := by
  ext v
  constructor
  · rintro ⟨u, ⟨q, hq, hu⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [← slice_image (D q) (orderedCoordinates_of_key W q) d (Iic t)]
    exact mem_image_of_mem _ hu
  · rintro ⟨q, hq, hv⟩
    rw [← slice_image (D q) (orderedCoordinates_of_key W q) d (Iic t)] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, ⟨q, hq, hu⟩, rfl⟩

private theorem high_energy (q : Live Y) {d : ℕ} {t : ℝ} {v : x.H.E}
    (hv : v ∈ slice (D q) d (Ioi t)) : x.F.energy.P (Ioi t) v = v := by
  have h := slice_energy_support (D q) measurableSet_Ioi hv
  obtain ⟨_, _, _, _, _, hp⟩ := slice_subset_elementary (D q) d _ hv
  apply energy_fixed hp.1 measurableSet_Ioi
  intro odd
  filter_upwards [h odd] with a ha hdom n
  filter_upwards [ha hdom n] with k hk σ z hne
  have hmass : 0 ≤ q.val.2.1 :=
    le_trans (by unfold r; positivity) q.property.2.1.1
  have hr : 0 ≤ reserve q.val := div_nonneg hmass (Real.sqrt_nonneg _)
  have he : 0 ≤ a.energy := (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2)).trans
    (((W.table.atKey q).polygonChart.regular odd a hdom).2.1.1)
  rw [insert_energy hdom, mul_add]
  exact lt_of_lt_of_le (hk σ z hne) (le_add_of_nonneg_left (mul_nonneg mass_pos.le he))

theorem low_energy {d j : ℕ} {t : ℝ} {v : x.H.E}
    (hr : 9 ≤ r Y.clock.s.floor)
    (hv : v ∈ lowDyad W D d j t) :
    x.F.energy.P (Iic (t + 5 * c.mass * r j)) v = v := by
  obtain ⟨q, rfl, hv⟩ := hv
  have h := slice_energy_support (D q) measurableSet_Iic hv
  obtain ⟨_, _, _, _, _, hp⟩ := slice_subset_elementary (D q) d _ hv
  have hR : 9 ≤ r q.val.1 :=
    hr.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) q.property.1.1)
  apply energy_fixed hp.1 measurableSet_Iic
  intro odd
  filter_upwards [h odd] with a ha hdom n
  filter_upwards [ha hdom n] with k hk σ z hne
  rw [insert_energy hdom, mul_add]
  change c.mass * a.energy + c.mass * Body.energy c k ≤ t + 5 * c.mass * r q.val.1
  rw [add_comm t]
  apply add_le_add _ (show c.mass * Body.energy c k ≤ t from hk σ z hne)
  calc
    _ ≤ c.mass * (5 * r q.val.1) :=
      mul_le_mul_of_nonneg_left (chart_energy_le hdom hR q.property.2.1) mass_pos.le
    _ = _ := by ring

theorem bounded_projection (d j : ℕ) {t : ℝ} {v : x.H.E}
    (hv : x.F.energy.P (Iic t) v = v) :
    level D d j v ∈ closure (Submodule.span ℂ (lowDyad W D d j t) : Set x.H.E) := by
  refine projected_low (x := x) (level_project D d j) (G := dyadElementary D d j) ?_ ?_ ?_
  · intro u
    rw [level_fixed_iff, dyad_span D (orderedCoordinates_of_key W)]
  · rintro _ ⟨q, hq, hu⟩
    exact ⟨q, hq, slice_subset_elementary (D q) d _ hu⟩
  · rintro u ⟨q, hq, hu⟩
    obtain ⟨l, hl, z, hz, he⟩ := slice_split (D q) (orderedCoordinates_of_key W q) d t hu
    refine ⟨l, ⟨q, hq, hl⟩, z, he,
      high_orthogonal (high_energy W D q hz) hv le_rfl, ?_⟩
    rintro w ⟨q', _, hw⟩
    by_cases h : q' = q
    · subst q'
      exact slice_orthogonal (D q) hw hz
    · exact cross_key_inner W h (D q') (D q)
        (elementary_mem_generators (D q') d (slice_subset_elementary (D q') d _ hw))
        (elementary_mem_generators (D q) d (slice_subset_elementary (D q) d _ hz))

end QG.Scalar.Integration.RegisteredEmission
