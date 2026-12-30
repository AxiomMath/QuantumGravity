import QG.Scalar.Fields.Newton.Profiles.NewtonColourForms
import QG.Scalar.Integration.Splitting.RegisteredConversionStarts
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareInterior

/-! Choose square position transfer before installing the unmasked colours. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (FromRows middleRow difference)
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open private colour_widths from QG.Scalar.Fields.Newton.Profiles.NewtonColourForms
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

/-- The spatial floor pays the strict square transfer and both actual
middle difference norms, uniformly over subsequent installations. -/
theorem opening_square_space {c : Constants} {N j₀ visible : ℕ}
    {η Ec δ a : ℝ} {W : Windows} {cube : WickVertexCubeFamily N}
    {Z : Choice c cube 25 η j₀ W} (Y : NewtonRows Z visible Ec δ a)
    (hW : TrialOnsets W) (g : Bump) :
    ∃ space₀ : ℕ → ℝ, ∀ (space : ℕ → ℝ), space₀ ≤ space →
      ∀ {s : Schedule} {first : ℕ} {T : Bool → ℕ → Op completedHilbert}
        {B : ℝ} {U : Unitary completedHilbert completedHilbert},
        FromRows c s visible first (fun j => W.stage (r j)) Y.K (Y.A false)
          (nearTest c g space) T 1 B U →
        ∀ᶠ j : ℕ in atTop, ∃ w > (0 : ℝ),
          w ≤ (W.stage (r j) : ℝ)^(-11/16 : ℝ)/2 ∧
          OpeningSquarePositionTransfer c j (nearTest c g space j) w ∧
          ∀ i, 24 * (16*(c.mass*r j))^(1/4 : ℝ) * w ≤ 1 ∧
            24 * (16*(c.mass*r j))^(1/4 : ℝ) * w *
              ‖difference c visible (fun k => W.stage (r k)) (T i) j‖ ≤ 1 := by
  obtain ⟨rawFloor, hRaw⟩ := eventually_atTop.mp Y.raw
  obtain ⟨u, hWidth, hPrice⟩ := colour_widths (hRaw rawFloor le_rfl)
  let scale (j : ℕ) := (16*(c.mass*r j))^(1/4 : ℝ)
  let size (j : ℕ) := max 1 (scale j)
  let cap (j : ℕ) := (max 1 (W.stage (r j) : ℝ))^(-11/16 : ℝ)/2
  let w (j : ℕ) := min (u j / size j) (cap j)
  have hScale (j : ℕ) : 0 < scale j :=
    Real.rpow_pos_of_pos (by have := mass_pos c; unfold r; positivity) _
  have hSize (j : ℕ) : 0 < size j := zero_lt_one.trans_le (le_max_left _ _)
  have hw (j : ℕ) : 0 < w j := by
    have hCap : 0 < cap j :=
      div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _) (by norm_num)
    exact lt_min (div_pos (hWidth j).1 (hSize j)) hCap
  have hScaleWidth (j : ℕ) : 24 * scale j * w j ≤ 24 * u j := by
    have hShrink : w j ≤ u j / size j := min_le_left _ _
    have hMul : scale j * w j ≤ u j := calc
      _ ≤ size j * w j := mul_le_mul_of_nonneg_right (le_max_right _ _) (hw j).le
      _ ≤ u j := by simpa only [mul_comm (size j) (w j)] using (le_div_iff₀ (hSize j)).mp hShrink
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hMul (by norm_num)
  choose space₀ hSpace₀ using fun j => eventually_atTop.mp (opening_square_position c g j (hw j))
  refine ⟨space₀, ?_⟩
  intro space hSpace s first T B U installed
  obtain ⟨late, hLate, hVisible, hLaterRaw, hStarts⟩ :=
    ((eventually_ge_atTop first).and ((eventually_ge_atTop (visible+7)).and
      (Y.raw.and (QG.Scalar.Integration.registeredConversionStarts c W hW.step visible j₀)))).exists
  let stage := fun j => W.stage (r j)
  have hDiff (i : Bool) (j : ℕ) (hj : late ≤ j) (b : ℝ) (hb : 0 ≤ b)
      (hRow : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
        ‖middleRow c visible stage (Y.K i) (Y.A false i) j n v‖ ≤ b * ‖v‖) :
      ‖difference c visible stage (T i) j‖ ≤ b := by
    obtain ⟨T', _, hEq, hNorm⟩ :=
      newton_colour_extension c visible late stage (Y.K i) (Y.A false i) (T i)
        (Y.hidden i) zero_le_one (hLaterRaw false i) hVisible
        (fun j hj => (hStarts j hj).2.2.2.2)
        (fun j hj => installed.read i j (hLate.trans hj))
    rw [← hEq j hj]
    exact hNorm j hj b hb hRow
  filter_upwards [eventually_ge_atTop late, eventually_ge_atTop rawFloor,
    (W.unbounded.comp radialDyad_tendsto).eventually_ge_atTop (1 : ℕ)] with j hj hRawj hStage
  have hStageReal : (1 : ℝ) ≤ W.stage (r j) := by exact_mod_cast hStage
  have hHalf : w j ≤ (W.stage (r j) : ℝ)^(-11/16 : ℝ)/2 := by
    have h : w j ≤ cap j := min_le_right _ _
    simpa only [cap, max_eq_right hStageReal] using h
  have hTransfer : OpeningSquarePositionTransfer c j (nearTest c g space j) (w j) :=
    hSpace₀ j (space j) (hSpace j)
  refine ⟨w j, hw j, hHalf, hTransfer, ?_⟩
  intro i
  obtain ⟨b, hb, hPaid, hRow⟩ := hPrice j hRawj false i
  refine ⟨(hScaleWidth j).trans (hWidth j).2.2, ?_⟩
  calc
    _ ≤ (24 * scale j * w j) * b := mul_le_mul_of_nonneg_left
      (hDiff i j hj b hb hRow) (by positivity [(hScale j), (hw j)])
    _ ≤ (24 * u j) * b := mul_le_mul_of_nonneg_right (hScaleWidth j) hb
    _ ≤ 1 := hPaid

end QG.Scalar.Dynamics.Einstein
