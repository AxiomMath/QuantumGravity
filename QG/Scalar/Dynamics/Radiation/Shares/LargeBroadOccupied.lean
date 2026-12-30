import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSquareInstalled

/-! A unitary supported on the occupied carrier fixes the broad approximation. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Einstein
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open Canonical.CellRegion (carrier)
open QG.Scalar.Integration.RegisteredSplitting (occupiedProjection)
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Both orientations act as the identity to arbitrary inverse-power accuracy
at the same laboratory displacement. -/
theorem broad_motion_occupied {c : Constants} {L : ℕ → ℝ} {y : ℕ → Amp}
    {W : Windows} {start : ℝ} (hL : Tendsto L atTop atTop)
    (hy : BroadLabels c L y) (hi : BroadIntervals c W L y)
    (V : Unitary completedHilbert completedHilbert)
    (hV : let P := occupiedProjection c W start; ∀ u, V u - u = P (V (P u) - P u))
    (sign : Bool) :
    let u := fun n => L n • toAmp c (y n)
    BroadMotion (base c) completedSectors L u u (fun _ => if sign then V else V.symm) := by
  let U : Unitary completedHilbert completedHilbert := if sign then V else V.symm
  refine broadMotion_of_rapid hL ?_
  intro φ hφ R D v hv p hp
  have hScale := hL.comp hφ
  filter_upwards [hScale.eventually_ge_atTop (2 : ℝ), hv.1,
    hv.excluded hScale (hy.comp hφ) (hi.comp hφ) start (add_pos hp one_pos)]
    with n hn hInput hCut
  intro u
  obtain ⟨z, hz, hSupport⟩ := hCut
  have hOutside : OuterShellSupport c (fun _ k => ¬ carrier c W start k) z := by
    intro m
    filter_upwards [hSupport m] with k hk σ hσ
    exact fun hCarrier => hk (fun he => hσ (congrFun he σ)) (Or.inr hCarrier)
  have hFixed := outerSquare_occupied_fixed W start hOutside (fun _ _ hk => hk) V hV
  have hFix : U z = z := by
    cases sign
    · exact hFixed.2
    · exact hFixed.1
  change ‖U u - u‖ ≤ _
  have hD : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
  calc
    ‖U u - u‖ = ‖U (u - z) - (u - z)‖ := by
      rw [map_sub, hFix]
      congr 1
      abel
    _ ≤ ‖U (u - z)‖ + ‖u - z‖ := norm_sub_le _ _
    _ = 2 * ‖u - z‖ := by rw [LinearIsometryEquiv.norm_map, two_mul]
    _ ≤ 2 * ((L (φ n))^(-(p+1))*D n) := mul_le_mul_of_nonneg_left hz (by norm_num)
    _ ≤ _ := broad_tail_absorb ((by norm_num : (0 : ℝ) < 2).trans_le hn) hn hD

end QG.Scalar.Dynamics.Radiation
