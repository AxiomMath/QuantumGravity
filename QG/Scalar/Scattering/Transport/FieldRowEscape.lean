import QG.Scalar.Scattering.Transport.FieldRowMarker
import QG.Scalar.Scattering.Transport.FieldMarkerFactor
import QG.Scalar.Scattering.Transport.FieldCutBose

/-! Scalar escape on every closed marker row. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH Canonical.BindingRanges

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
    {k g m : ℕ} {copy : Bool} {U : Set ℝ} {v : ℕ → x.H.E}

/-- Marker rows have no support below occupation three. At every
higher occupation, the test reduces to one relative profile on
a single Bose patch, with no restriction on the moving coefficient. -/
theorem FieldCutTest.of_row (hm : 1024 ≤ m)
    (h : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C) (hrow : ∀ j, v j ∈ rowSpan x p m copy U)
    (s : Spins k) : FieldCutTest c g (fun j q => x.F.wave k (v j) q s) := by
  by_cases hk : 3 ≤ k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hD := fieldMarkerPatch_measurable c (scale m) copy n
    refine FieldCutTest.of_bose h hD
      (fun j => ae_all_iff.mpr fun s => fieldRowMarker_cover hm (hrow j) s) ?_ s
    intro σ
    exact FieldCutTest.of_marker_factor c g n _
      (fun j => ((x.F.valid _ (v j)).1 σ).indicator hD.nullMeasurableSet)
      (fieldCut_bound_indicator h σ hD) (fieldMarkerWeight c (scale m) copy n)
      (fun j => fieldRowMarker_factor (hrow j) σ)
  · refine FieldCutTest.zero.congr fun j => ?_
    have hz := fieldCut_span_support (x := x) s (fun _ => False) (by
      rintro u ⟨l,_,_,hoff,_⟩
      filter_upwards [hoff k (by omega)] with q hq hn
      exact hn (by simp [hq])) (hrow j)
    exact hz.mono fun _ hq => (not_ne_iff.mp hq).symm

/-- The carrier is a support for the entire closed canonical row. -/
theorem fieldRow_carrier {v : x.H.E} (hv : v ∈ rowSpan x p m copy U) (s : Spins k) :
    ∀ᵐ q ∂volume, x.F.wave k v q s ≠ 0 → q ∈ QG.Scalar.Binding.RowTableCarrier.carrier p c m copy k := by
  apply fieldCut_span_support (x := x) s _ _ hv
  rintro u ⟨l,_,_,hoff,hw⟩
  by_cases hk : k = l + 3
  · subst k
    filter_upwards [hw] with q hq hn
    rw [hq] at hn
    exact QG.Scalar.Binding.RowTableCarrier.sectionWave_mem_carrier p c hn
  · filter_upwards [hoff _ hk] with q hq hn
    exact (hn (by simp [hq])).elim

end QG.Scalar.Scattering
