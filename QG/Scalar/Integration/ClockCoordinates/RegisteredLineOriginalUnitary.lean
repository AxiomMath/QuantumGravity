import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedDensityAction
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginalTranslation
import QG.Scalar.Scattering.Radial.RadialMotion

/-! Scalar sign and rest rotations on the original positive summand
before any puts. Work on each physical row off the vacuum and use
the same half-density also where the row law vanishes. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeAmbient (Row encode)
open Canonical.SpatialInput (translate)

open Scattering (RadialMotion)

set_option autoImplicit false
set_option maxHeartbeats 900000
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

local notation "hrev" => RegisteredLineReference.reverse L enter s σ hσ

open private transport from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedDensityAction

/-- Lift one of the two physical unitary actions to the common read.
The label involution is applied before the change of density. -/
theorem lineOriginal_unitary (j : ℕ)
    (R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν)
    (hR : ∀ u, R u =ᵐ[ν] RegisteredLineReference.spatialRead j (lineBandAnalyse d j Z) ((B₀).full j) u)
    (events : ∀ m : RadialMotion, ∀ E, MeasurableSet E → Function.Commute (d.C.P E) (m.act X))
    (fractions : ∀ m : RadialMotion, ∀ b, 0 < b → ∀ E, MeasurableSet E →
      Function.Commute ((Z b).P E) (m.act X))
    (hρ : ∀ k : SpatialKey s j, SigmaFinite (ρ j k.val.1 k.val.2))
    (m : RadialMotion) (U : Unitary completedHilbert completedHilbert)
    (hu : ∀ v, m.act X v = U v) (T : Front.Fine → Front.Fine)
    (hT : T = Front.reverse ∨ T = id) (hμ : MeasurePreserving T μ μ)
    (hTρ : ∀ k : SpatialKey s j, let m₀ := ρ j k.val.1 k.val.2
      MeasurePreserving T m₀ m₀)
    (D : Space3 ≃ₗᵢ[ℝ] Space3)
    (rows : ∀ (k : SpatialKey s j) (v : completedHilbert.E), ⟪(X).o,v⟫_ℂ = 0 →
      let b := k.val.1
      let z := k.val.2
      ∀ᵐ q : Front.Fine × Space3 ∂(ρ j b z).prod volume,
        S.full j b z (U v) q = U (S.full j b z v (T q.1, D q.2))) :
    ∀ u, lineSpatialAction μ U T hμ D 0 (R u) = R (U u) := by
  have tag : ∀ q, (T q).1 = q.1 := by rcases hT with rfl | rfl <;> exact fun _ => rfl
  have comm (k : SpatialKey s j) (V : Op completedHilbert) (a : RadialMotion)
      (h : ∀ v, a.act X v = V v) :
      Commute V (lineBandAnalyse d j Z k.val.1 k.val.2) := by
    apply lineBandAnalyse_commute d Z j k V
    · intro E hE
      exact ContinuousLinearMap.ext (show Function.Commute (⇑V) (d.C.P E) by
        rw [← funext h]
        exact (events a E hE).symm)
    intro b hb E hE
    exact ContinuousLinearMap.ext (show Function.Commute (⇑V) ((Z b).P E) by
      rw [← funext h]
      exact (fractions a b hb E hE).symm)
  refine lineOriginal_action s j μ U T hμ D 0 _ _ R (unitaryOp U) hR
    (native L enter s σ hσ) tag (fun k => comm k _ m hu) ?_
  intro k u
  have : SigmaFinite (ρ j k.val.1 k.val.2) := hρ k
  have hv := lineAnalyse_vacuum_orthogonal d j Z k.val.1 k.val.2
    (fun Y => comm k (translate X Y) (.spatial (c.length • Y)) (fun _ => rfl)) u
  apply ae_restrict_of_ae
  filter_upwards [transport (H := completedHilbert) (row_dominated L enter s σ hσ k.property)
    hT (hTρ k) hrev U D (rows k _ hv)] with q hq
  rw [sub_zero]
  exact hq

end QG.Scalar.Integration.RegisteredClockBlocks
