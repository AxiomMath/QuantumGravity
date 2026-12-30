import QG.Scalar.Integration.Emission.RegisteredPolygonCopies
import QG.Scalar.Integration.Emission.RegisteredResidualSlice
import QG.Scalar.Integration.Emission.RegisteredResidualProjection

/-! Decompose the actual admitted level of the polygon copies by the
residual energy. The low slices need no separation of their total energy. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.PolygonCopies

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Binding.HardLarge (insert_energy chart_energy_le)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open QG.Scalar.Microscopic.PhysicalAdmittedColours (elementary span_eq_elementary)
open private elementary_mem_generators from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedColours
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
    {Y : AdmittedEnclosure E} {C₀ : ℝ} {N : ℕ}
    (D : PolygonCopies Y C₀ N)

private def elementaryDyad (d j : ℕ) : Set x.H.E :=
  {u | ∃ q : D.Key, (D.s q).1 = j ∧ u ∈ elementary (D.copies q) d}

private theorem dyad_span (d j : ℕ) :
    Submodule.span ℂ (Y.generators d j) = Submodule.span ℂ (D.elementaryDyad d j) := by
  rw [D.generators]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨q, hq, hu⟩
    have hin : elementary (D.copies q) d ⊆ D.elementaryDyad d j := fun _ h => ⟨q, hq, h⟩
    apply Submodule.span_mono hin
    rw [← span_eq_elementary (D.copies q) (D.ordered q) d]
    exact Submodule.subset_span hu
  · apply Submodule.span_mono
    rintro u ⟨q, hq, hu⟩
    exact ⟨q, hq, elementary_mem_generators (D.copies q) d hu⟩

/-- Genuine signed slots at the given dyad with residual energy at most t. -/
def lowDyad (d j : ℕ) (t : ℝ) : Set x.H.E :=
  {u | ∃ q : D.Key, (D.s q).1 = j ∧ u ∈ slice (D.copies q) d (Iic t)}

theorem low_fixed {d j : ℕ} {t : ℝ} {u : x.H.E} (hu : u ∈ D.lowDyad d j t) :
    E.source.level d (j, true) u = u := by
  obtain ⟨q, rfl, hu⟩ := hu
  exact D.fixed q (elementary_mem_generators (D.copies q) d
    (slice_subset_elementary (D.copies q) d _ hu))

/-- The copy equation uses the very source shift that appears in the cut. -/
theorem low_image (d j : ℕ) (t : ℝ) :
    E.source.shift '' D.lowDyad d j t = D.lowDyad (d+1) j t := by
  ext v
  constructor
  · rintro ⟨u, ⟨q, hq, hu⟩, rfl⟩
    refine ⟨q, hq, ?_⟩
    rw [← slice_image (D.copies q) (D.ordered q) d (Iic t)]
    exact mem_image_of_mem _ hu
  · rintro ⟨q, hq, hv⟩
    rw [← slice_image (D.copies q) (D.ordered q) d (Iic t)] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact ⟨u, ⟨q, hq, hu⟩, rfl⟩

private theorem high_energy (q : D.Key) {d : ℕ} {t : ℝ} {v : x.H.E}
    (hv : v ∈ slice (D.copies q) d (Ioi t)) : x.F.energy.P (Ioi t) v = v := by
  have h := slice_energy_support (D.copies q) measurableSet_Ioi hv
  obtain ⟨_, _, _, _, _, hp⟩ := slice_subset_elementary (D.copies q) d _ hv
  apply energy_fixed hp.1 measurableSet_Ioi
  intro odd
  filter_upwards [h odd] with a ha hdom n
  filter_upwards [ha hdom n] with k hk σ z hne
  have hmass : 0 ≤ (D.s q).2.1 :=
    le_trans (by unfold r; positivity) (D.band q).1
  have hr : 0 ≤ reserve (D.s q) := div_nonneg hmass (Real.sqrt_nonneg _)
  have he : 0 ≤ a.energy := (div_nonneg hr (by norm_num : (0:ℝ) ≤ 2)).trans
    (((D.chart q).regular odd a hdom).2.1.1)
  rw [insert_energy hdom, mul_add]
  exact lt_of_lt_of_le (hk σ z hne) (le_add_of_nonneg_left (mul_nonneg mass_pos.le he))

theorem low_energy (hN : 9 ≤ r N) {d j : ℕ} {t : ℝ} {v : x.H.E}
    (hv : v ∈ D.lowDyad d j t) :
    x.F.energy.P (Iic (t + 5 * c.mass * r j)) v = v := by
  obtain ⟨q, rfl, hv⟩ := hv
  have h := slice_energy_support (D.copies q) measurableSet_Iic hv
  obtain ⟨_, _, _, _, _, hp⟩ := slice_subset_elementary (D.copies q) d _ hv
  have hR : 9 ≤ r (D.s q).1 :=
    hN.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (D.floor q))
  apply energy_fixed hp.1 measurableSet_Iic
  intro odd
  filter_upwards [h odd] with a ha hdom n
  filter_upwards [ha hdom n] with k hk σ z hne
  rw [insert_energy hdom, mul_add]
  change c.mass * a.energy + c.mass * Body.energy c k ≤ t + 5 * c.mass * r (D.s q).1
  rw [add_comm t]
  apply add_le_add _ (show c.mass * Body.energy c k ≤ t from hk σ z hne)
  calc
    _ ≤ c.mass * (5 * r (D.s q).1) :=
      mul_le_mul_of_nonneg_left (chart_energy_le hdom hR (D.band q)) mass_pos.le
    _ = _ := by ring

theorem bounded_projection (d j : ℕ) {t : ℝ} {v : x.H.E}
    (hv : x.F.energy.P (Iic t) v = v) :
    E.source.level d (j,true) v ∈ closure (Submodule.span ℂ (D.lowDyad d j t) : Set x.H.E) := by
  refine projected_low (x := x) (E.source.projection d (j,true))
    (G := D.elementaryDyad d j) ?_ ?_ ?_
  · intro u
    rw [Y.enclosure, D.dyad_span]
  · rintro _ ⟨q, hq, hu⟩
    exact ⟨q, hq, slice_subset_elementary (D.copies q) d _ hu⟩
  · rintro u ⟨q, hq, hu⟩
    obtain ⟨l, hl, z, hz, he⟩ := slice_split (D.copies q) (D.ordered q) d t hu
    refine ⟨l, ⟨q, hq, hl⟩, z, he, high_orthogonal (D.high_energy q hz) hv le_rfl, ?_⟩
    rintro w ⟨q', _, hw⟩
    by_cases h : q' = q
    · subst q'
      exact slice_orthogonal (D.copies q) hw hz
    · exact D.distinct d h _
        (elementary_mem_generators (D.copies q') d (slice_subset_elementary (D.copies q') d _ hw)) _
        (elementary_mem_generators (D.copies q) d (slice_subset_elementary (D.copies q) d _ hz))

end QG.Scalar.Integration.RegisteredEmission.PolygonCopies
