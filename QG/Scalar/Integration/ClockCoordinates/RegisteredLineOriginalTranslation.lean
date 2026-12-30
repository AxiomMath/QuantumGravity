import QG.Scalar.Integration.ClockLines.RegisteredLineBandSymmetry
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginal
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginalAction
import QG.Scalar.Integration.ClockLines.RegisteredLineVacuum

/-! The off-vacuum translation law on the original rows survives the
two hats, the return and the change to the common label measure. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeAmbient (Row encode)
open Canonical.SpatialInput (translate)

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {c : Constants} {s : Schedule} {J : ℝ}
    (d : Canonical.BH.Compression (elementaryInputs c).witness J s)
    (Z : ℝ → Spectrum completedHilbert)
    {H K : Hilbert} (L : Spectral K Front.Fine) (enter : Between H K)
    (σ : ℕ → ℝ → ℝ → Measure Row) (hσ : ∀ j b z, Eligible s j b z → SFinite (σ j b z))
    (S : Canonical.SpatialInput.Residual (elementaryInputs c).witness)

local notation "X" => (elementaryInputs c).witness
local notation "μ" => (RegisteredLineReference.measure L enter s σ hσ)
local notation "ν" => (Measure.prod μ (volume : Measure Space3))
local notation "ρ" => (fun (i : ℕ) (b z : ℝ) => Measure.map (encode i b z) (σ i b z))
local notation "B₀" => (QG.Scalar.Binding.NativeRows.residual S ρ μ)

/-- At an eligible mass only the spectral events of the energy and
fraction have to be tested. -/
theorem lineBandAnalyse_commute (j : ℕ) (k : SpatialKey s j) (U : Op completedHilbert)
    (hC : ∀ E, MeasurableSet E → Commute U (d.C.P E))
    (hZ : ∀ b, 0 < b → ∀ E, MeasurableSet E → Commute U ((Z b).P E)) :
    Commute U (lineBandAnalyse d j Z k.val.1 k.val.2) := by
  apply lineAnalyse_commute_of_band d j Z _ _ _ _ hC (hZ k.val.1 k.property.1.1)
  rw [lineBand_event]
  exact hC _ measurableSet_Icc

/-- Every eligible input to the spatial read is orthogonal to the
vacuum. Thus the physical off-vacuum translation test suffices. -/
theorem lineOriginal_translates (j : ℕ)
    (R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
    (hR : ∀ u, R u =ᵐ[ν] RegisteredLineReference.spatialRead j (lineBandAnalyse d j Z) ((B₀).full j) u)
    (hC : ∀ Y U, MeasurableSet U → Commute (translate X Y) (d.C.P U))
    (hZ : ∀ Y b, 0 < b → ∀ U, MeasurableSet U → Commute (translate X Y) ((Z b).P U))
    (hρ : ∀ k : SpatialKey s j, SigmaFinite (ρ j k.val.1 k.val.2))
    (rows : ∀ (k : SpatialKey s j) (v : completedHilbert.E) (Y : Space3), ⟪(X).o,v⟫_ℂ = 0 →
      let b := k.val.1
      let z := k.val.2
      S.full j b z (translate X Y v) =ᵐ[(ρ j b z).prod (volume : Measure Space3)]
        fun q : Front.Fine × Space3 => S.full j b z v (q.1, q.2 - Y)) :
    ∀ Y v, ∀ᵐ q ∂ν, R (translate X Y v) q = R v (q.1, q.2 - Y) := by
  let A := lineBandAnalyse d j Z
  have hA (k : SpatialKey s j) (Y : Space3) :
      Commute (translate X Y) (A k.val.1 k.val.2) :=
    lineBandAnalyse_commute d Z j k _ (hC Y) (hZ Y)
  intro Y v
  let I := LinearIsometryEquiv.refl ℂ completedHilbert.E
  let rot := LinearIsometryEquiv.refl ℝ Space3
  have act : lineSpatialAction μ I id (MeasurePreserving.id μ) rot Y (R v) =
      R (translate X Y v) := by
    refine lineOriginal_action s j μ I id (MeasurePreserving.id μ) rot Y A ((B₀).full j)
      R (translate X Y) hR (native L enter s σ hσ) (fun _ => rfl) (fun k => hA k Y) ?_ v
    intro k u
    have : SigmaFinite (ρ j k.val.1 k.val.2) := hρ k
    have hv := lineAnalyse_vacuum_orthogonal d j Z k.val.1 k.val.2 (hA k) u
    exact ae_restrict_of_ae (QG.Scalar.Binding.NativeRows.fullTranslation S ρ
      (row_dominated L enter s σ hσ k.property) _ Y (rows k _ Y hv))
  rw [← act]
  exact lineSpatialAction_ae μ I id (MeasurePreserving.id μ) rot Y (R v)

end QG.Scalar.Integration.RegisteredClockBlocks
