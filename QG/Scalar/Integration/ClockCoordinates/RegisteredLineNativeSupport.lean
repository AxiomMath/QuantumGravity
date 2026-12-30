import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginalSupport
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginalTranslation

/-! The original dyad and its spatial complement on the finite
measure fixed by the entered spectrum and the physical row laws. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeAmbient (Row encode)
open Canonical.SpatialInput (translate)
open Canonical.BH (bandProject)

set_option autoImplicit false
set_option maxHeartbeats 850000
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

variable (j : ℕ)

local notation "P" => bandProject d j
local notation "Q" => QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 100))

/-- Only the physical rows off the vacuum are needed. Derive reduction
by the momentum cut before using the late-band price estimate. -/
theorem exists_nativeOriginal
    (hs : mesh s) (hj : 10 ≤ j) (hne : ∀ i b z, Eligible s i b z → σ i b z ≠ 0)
    (hC : ∀ Y U, MeasurableSet U → Commute (translate X Y) (d.C.P U))
    (hZ : ∀ Y b, 0 < b → ∀ U, MeasurableSet U → Commute (translate X Y) ((Z b).P U))
    (hρ : ∀ k : SpatialKey s j, SigmaFinite (ρ j k.val.1 k.val.2))
    (rows : ∀ (k : SpatialKey s j) (v : completedHilbert.E) (Y : Space3), ⟪(X).o,v⟫_ℂ = 0 →
      let b := k.val.1
      let z := k.val.2
      S.full j b z (translate X Y v) =ᵐ[(ρ j b z).prod (volume : Measure Space3)]
        fun q : Front.Fine × Space3 => S.full j b z v (q.1, q.2 - Y))
    (hraw : ∀ (k : SpatialKey s j) (v : completedHilbert.E), ⟪(X).o,v⟫_ℂ = 0 →
      let f := S.full j k.val.1 k.val.2 v
      let m := (ρ j k.val.1 k.val.2).prod (volume : Measure Space3)
      MemLp f 2 m ∧ (∫ q, ‖f q‖ ^ 2 ∂m) = ‖v‖ ^ 2)
    (cut : Commute Q P → ∀ u, Q (P u) = P u) :
    ∃ R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν,
      (∀ v, ‖R v‖ = ‖P v‖) ∧
      (∀ v, R v =ᵐ[ν] RegisteredLineReference.spatialRead j (lineBandAnalyse d j Z) ((B₀).full j) v) ∧
      (∀ Y v, ∀ᵐ q ∂ν, R (translate X Y v) q = R v (q.1, q.2 - Y)) ∧
      (∀ u, Q (P u) = P u) ∧
      R.range ≤ spatialSpace μ j ∧ ¬ FiniteDimensional ℂ ↥(spatialSpace μ j ⊓ R.rangeᗮ) := by
  have hv (k : SpatialKey s j) (u : completedHilbert.E) :
      ⟪(X).o, lineBandAnalyse d j Z k.val.1 k.val.2 u⟫_ℂ = 0 :=
    lineAnalyse_vacuum_orthogonal d j Z _ _
      (fun Y => lineBandAnalyse_commute d Z j k _ (hC Y) (hZ Y)) u
  obtain ⟨R, norm, hR⟩ := exists_lineOriginal d j Z L enter σ hσ S hs hj hρ
    (fun k u => hraw k _ (hv k u))
  have shift := lineOriginal_translates d Z L enter σ hσ S j R hR hC hZ hρ rows
  have hp := lineBand_project d j
  have fixed := cut (lineOriginal_reduce R shift hp norm _ measurableSet_closedBall)
  refine ⟨R, norm, hR, shift, fixed, lineOriginal_spatial R shift hp norm j
    (dyad_pos L enter s σ hσ hne j) ?_ fixed⟩
  intro v
  filter_upwards [hR v] with q hq hn
  by_contra h
  exact hn (hq.trans (ite_eq_right h))

end QG.Scalar.Integration.RegisteredClockBlocks
