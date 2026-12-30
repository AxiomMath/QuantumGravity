import QG.Scalar.Integration.ClockLines.RegisteredLineBand
import QG.Scalar.Integration.ClockLines.RegisteredLinePartition
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineRowDensity
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineSpatialSum

/-! The original spatial multiplicity at the measured mass and
fraction. All keys and the entered spectrum use one finite measure,
chosen before extending the source or placing any clock block. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeAmbient (Row encode)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {c : Constants} {s : Schedule} {J : ℝ}
    (d : Canonical.BH.Compression (elementaryInputs c).witness J s) (j : ℕ)
    (Z : ℝ → Spectrum completedHilbert)

/-- The two hats in the order of the launch analysis on the actual band. -/
abbrev lineBandAnalyse (b z : ℝ) : Op completedHilbert :=
  lineAnalyse s j d.C (Canonical.BH.bandProject d j) Z b z

theorem lineAnalyse_eq {x : Realized c} {f : Factors x} (clock : Canonical.BH.HighClock x f J)
    (Z₀ : ℝ → Spectrum x.H) (b z : ℝ) :
    lineAnalyse clock.s j clock.data.C (Canonical.BH.bandProject clock.data j) Z₀ b z =
      Canonical.BH.analyse clock Z₀ j b z := rfl

variable {H K : Hilbert} (L : Spectral K Front.Fine) (enter : Between H K)
    (σ : ℕ → ℝ → ℝ → Measure Row) (hσ : ∀ j b z, Eligible s j b z → SFinite (σ j b z))
    (S : Canonical.SpatialInput.Residual (elementaryInputs c).witness)

local notation "μ" => (RegisteredLineReference.measure L enter s σ hσ)
local notation "ν" => (Measure.prod μ (volume : Measure Space3))
local notation "ρ" => (fun (i : ℕ) (b z : ℝ) => Measure.map (encode i b z) (σ i b z))

/-- It suffices to test each raw spatial row on the range of its own analysis.
No uniform bound on the density or on the number of centres is needed. -/
theorem exists_lineOriginal (hs : mesh s) (hj : 10 ≤ j)
    (hρ : ∀ k : SpatialKey s j, SigmaFinite (ρ j k.val.1 k.val.2))
    (hraw : ∀ (k : SpatialKey s j) (u : completedHilbert.E),
      let v := lineBandAnalyse d j Z k.val.1 k.val.2 u
      let f := S.full j k.val.1 k.val.2 v
      let m := (ρ j k.val.1 k.val.2).prod (volume : Measure Space3)
      MemLp f 2 m ∧ (∫ q, ‖f q‖ ^ 2 ∂m) = ‖v‖ ^ 2) :
    ∃ R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν,
      (∀ u, ‖R u‖ = ‖Canonical.BH.bandProject d j u‖) ∧
      ∀ u, R u =ᵐ[ν] RegisteredLineReference.spatialRead j (lineBandAnalyse d j Z) ((QG.Scalar.Binding.NativeRows.residual S ρ μ).full j) u := by
  have hμ := native L enter s σ hσ
  have hmass := lineAnalyse_partition s j d.C (Canonical.BH.bandProject d j) Z hs hj
    (lineBand_supported d j)
  have hrow := spatialCLM_rowDensity L enter s j σ hσ S (lineBandAnalyse d j Z) hρ hraw
  let read := (QG.Scalar.Binding.NativeRows.residual S ρ μ).full j
  exact ⟨spatialCLM s j μ hμ (lineBandAnalyse d j Z) _ read hmass hrow (lineBand_project d j),
    spatialCLM_norm s j μ hμ (lineBandAnalyse d j Z) _ read hmass hrow (lineBand_project d j),
    spatialCLM_ae s j μ hμ (lineBandAnalyse d j Z) _ read hmass hrow (lineBand_project d j)⟩

end QG.Scalar.Integration.RegisteredClockBlocks
