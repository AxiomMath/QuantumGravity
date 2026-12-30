import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEscape
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitMixerDensity
import QG.Scalar.BlackHoles.Microscopic.Residence.MixingBounds

/-! Common finite-menu selection and exact vacuum drainage. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical Topology Matrix Matrix.Norms.L2Operator ENNReal

namespace QG.Scalar.Microscopic

open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- Preserve all the strict inequalities in a common finite menu and
complete its selected tuple to the same physical right mixer at every
charge. Outside the menu choose observing matrices on the same loss
axes. The terminal levels already drain under the all-trigger gate. -/
theorem stationary_mix_of_open (B : StationaryContactData d) (D : Allocation d)
    (hRadiates : ∀ m, main d m ∨ lowRange d m →
      ∃ i, ordinaryVacuumResidual D F m i < 1)
    (J : Finset ℕ) (G : Set (MixerTuple fun j : J => dimension d j.val))
    (hG : IsOpen G) (hGne : G.Nonempty) :
    ∃ A : StationaryContactData d,
      (fun j : J => (⟨A.mix j.val, A.unitary j.val⟩ : LevelMixer (dimension d j.val))) ∈ G ∧
      ∀ m, 0 < m → Tendsto
        (fun n : ℕ => ‖stationaryVacuum (stationaryGates A D F) m ^ n‖) atTop (𝓝 0) := by
  let a (m : ℕ) : Fin (dimension d m) :=
    if h : main d m ∨ lowRange d m then (hRadiates m h).choose else ⟨0, dimension_pos d m⟩
  obtain ⟨U, hU, hobs⟩ := visitObservation_choose_open _ (fun j : J => a j.val) G hG hGne
  let default (m : ℕ) := exists_observingMixer (a m)
  let V (m : ℕ) : LevelMixer (dimension d m) :=
    if h : m ∈ J then U ⟨m, h⟩ else ⟨(default m).choose, (default m).choose_spec.1⟩
  let A : StationaryContactData d := { B with mix := fun m => (V m).val, unitary := fun m => (V m).property }
  have hAobs (m) : observesEigenvectors (A.mix m * (A.mix m)ᵀ) (a m) := by
    by_cases h : m ∈ J
    · simpa only [A, V, dite_eq_left h] using hobs ⟨m, h⟩
    · simpa only [A, V, dite_eq_right h] using (default m).choose_spec.2
  refine ⟨A, ?_, fun m hm => ?_⟩
  · convert hU using 1
    funext j
    simp only [A, V, dite_eq_left j.property, Subtype.coe_eta]
  have hpow : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ‖stationaryVacuum (stationaryGates A D F) m ^ n‖ ≤ r ^ n := by
    by_cases ho : main d m ∨ lowRange d m
    · exact ordinary_vacuum_power_decay A D ho
        (by simpa only [a, dite_eq_left ho] using (hRadiates m ho).choose_spec) (hAobs m)
    · by_cases hb : boundary d m
      · exact terminal_vacuum_power_decay A D hb
      · exact fallback_vacuum_power_decay A D hm ho hb (by simpa only [a, dite_eq_right ho] using hAobs m)
  obtain ⟨r, hr, hb⟩ := hpow
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)

end QG.Scalar.Microscopic
