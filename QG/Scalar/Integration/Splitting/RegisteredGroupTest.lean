import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Scattering.Products.FieldGroupSupport
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.RadialRegistration

/-! Energy-clipped tests suffice for bounded operators on finite groups. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)
open private fieldGroupSupport_count_comm from QG.Scalar.Scattering.Products.FieldGroupSupport
open private fieldJoinSupport_energy_wave from QG.Scalar.Scattering.DatedPackets.FieldJoinSupport
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false

theorem group_test (c : Constants) (out : Bool) (T : Op completedHilbert)
    {n r : ℕ}
    (h : ∀ d ≥ (0 : ℝ), ∀ v : Fin n → completedHilbert.E,
      (∀ i, v i ∈ orderedLow completedSectors r) →
      (∀ i, orderedCount completedSectors 0 (v i) = 0) →
      (∀ i, boundedEnergy (base c) d (v i)) →
      (fun t => T (fieldGroup (x := base c) completedSectors r v t)) ∈
        fieldClose out (groupFamilies (base c)))
    (v : Fin n → completedHilbert.E)
    (hv : ∀ i, v i ∈ orderedLow completedSectors r)
    (hz : ∀ i, orderedCount completedSectors 0 (v i) = 0) :
    (fun t => T (fieldGroup (x := base c) completedSectors r v t)) ∈
      fieldClose out (groupFamilies (base c)) := by
  let x := base c
  let E : Spectrum completedHilbert := x.F.energy
  apply fieldClose_approx
  intro ε hε
  let η := ε / (‖T‖ + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hUniform⟩ := fieldGroup_uniform (x := x) completedSectors r v hη
  have hNear : ∀ᶠ d : ℕ in atTop, ∀ i : Fin n, ‖E.P (Iic (d : ℝ)) (v i) - v i‖ < δ := by
    apply eventually_all.mpr
    intro i
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto E (v i))) δ hδ
  obtain ⟨d, hd⟩ := hNear.exists
  let P : Op completedHilbert := E.P (Iic (d : ℝ))
  let w : Fin n → completedHilbert.E := fun i => P (v i)
  have hComm (k : ℕ) (u : completedHilbert.E) :
      orderedCount completedSectors k (P u) = P (orderedCount completedSectors k u) :=
    fieldGroupSupport_count_comm (x := x) completedSectors P
      (fun _ p => (freeTotal c.hbar p).1 ≤ (d : ℝ))
      (fieldJoinSupport_energy_wave (x := x) completedSectors rfl d) k u
  have hw (i : Fin n) : w i ∈ orderedLow completedSectors r := by
    intro k hk
    change orderedCount completedSectors k (P (v i)) = 0
    rw [hComm, hv i k hk, map_zero]
  have hwz (i : Fin n) : orderedCount completedSectors 0 (w i) = 0 := by
    change orderedCount completedSectors 0 (P (v i)) = 0
    rw [hComm, hz, map_zero]
  have hFixed (i : Fin n) : boundedEnergy x d (w i) := by
    change (E.P (Iic (d : ℝ)) * E.P (Iic (d : ℝ))) (v i) = E.P (Iic (d : ℝ)) (v i)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  refine ⟨_, h d (Nat.cast_nonneg d) w hw hwz hFixed, Eventually.of_forall fun t => ?_⟩
  let a : completedHilbert.E := fieldGroup (x := x) completedSectors r v t
  let b : completedHilbert.E := fieldGroup (x := x) completedSectors r w t
  have hDiff : ‖b - a‖ ≤ η := hUniform w (fun i => (hd i).le) t
  change ‖T a - T b‖ ≤ ε
  rw [← T.map_sub]
  calc
    ‖T (a - b)‖ ≤ ‖T‖ * ‖a - b‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * η := by
      rw [norm_sub_rev]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hDiff (norm_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end QG.Scalar.Integration.RegisteredSplitting
