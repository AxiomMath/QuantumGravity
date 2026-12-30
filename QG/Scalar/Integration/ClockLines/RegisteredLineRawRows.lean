import QG.Scalar.BlackHoles.Binding.Occupation.NativeFlags
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginalUnitary
import QG.Scalar.Integration.ClockLines.RegisteredLinePlacedSource

/-! The raw incidence data used by the two spatial actions on a
dyad. These tests precede any placement or registration. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeAmbient (Row)
open QG.Scalar.Binding.NativeSelected (law)
open Canonical.SpatialInput (translate)

open QG.Scalar.Binding.MovingAttachmentRotation (restLift)

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section

variable (c : Constants) (s : Schedule)

local notation "X" => (elementaryInputs c).witness
local notation "sgn" => (X).θ.boundary.symmetry.sign
local notation "rot" => (X).F.boost
local notation "ν₀" => (volume : Measure Space3)

/-- Unscaled row tests. Only high, eligible keys see a spatial
column, and only on the orthogonal complement of the vacuum. -/
structure LineRows where
  σ : ℕ → ℝ → ℝ → Measure Row
  finite : ∀ i b z, Eligible s i b z → SigmaFinite (σ i b z)
  nonzero : ∀ i b z, Eligible s i b z → σ i b z ≠ 0
  S : Canonical.SpatialInput.Residual (elementaryInputs c).witness
  reverse : ∀ j ≥ s.floor, ∀ k : SpatialKey s j,
    let m := law σ j k.val.1 k.val.2
    MeasurePreserving Front.reverse m m
  gram : ∀ j ≥ s.floor, ∀ (k : SpatialKey s j) (v : completedHilbert.E), ⟪(X).o,v⟫_ℂ = 0 →
    let f := S.full j k.val.1 k.val.2 v
    let m := (law σ j k.val.1 k.val.2).prod ν₀
    MemLp f 2 m ∧ (∫ q, ‖f q‖ ^ 2 ∂m) = ‖v‖ ^ 2
  shift : ∀ j ≥ s.floor, ∀ (k : SpatialKey s j) (v : completedHilbert.E) (Y : Space3),
    ⟪(X).o,v⟫_ℂ = 0 →
    let b := k.val.1
    let z := k.val.2
    S.full j b z (translate X Y v) =ᵐ[(law σ j b z).prod ν₀]
      fun q : Front.Fine × Space3 => S.full j b z v (q.1, q.2 - Y)
  scalar : ∀ j ≥ s.floor, ∀ (k : SpatialKey s j) (v : completedHilbert.E), ⟪(X).o,v⟫_ℂ = 0 →
    let b := k.val.1
    let z := k.val.2
    ∀ᵐ q : Front.Fine × Space3 ∂(law σ j b z).prod ν₀,
      S.full j b z (sgn v) q = sgn (S.full j b z v (Front.reverse q.1, q.2))
  rotation : ∀ j ≥ s.floor, ∀ (A : Lorentz) (hA : A.L (1,0) = (1,0)),
    ∀ (k : SpatialKey s j) (v : completedHilbert.E), ⟪(X).o,v⟫_ℂ = 0 →
    let b := k.val.1
    let z := k.val.2
    ∀ᵐ q : Front.Fine × Space3 ∂(law σ j b z).prod ν₀,
      S.full j b z (rot A v) q =
        rot A (S.full j b z v (q.1, (restLift A hA).momentum.symm q.2))

end

variable {c : Constants} {s : Schedule} (W : LineRows c s)
    {H K : Hilbert} (L : Spectral K Front.Fine) (enter : Between H K)

theorem LineRows.sfinite (i : ℕ) (b z : ℝ) (hk : Eligible s i b z) : SFinite (W.σ i b z) := by
  have := W.finite i b z hk
  infer_instance

/-- The common finite reference, including the entered laws. -/
abbrev LineRows.labels := RegisteredLineReference.measure L enter s W.σ W.sfinite

theorem LineRows.reversal : MeasurePreserving Front.reverse (W.labels L enter) (W.labels L enter) :=
  RegisteredLineReference.reverse L enter s W.σ W.sfinite

theorem LineRows.positive (j : ℕ) : 0 < W.labels L enter {q | q.1.1 = j} :=
  dyad_pos L enter s W.σ W.sfinite W.nonzero j

theorem LineRows.encoded (j : ℕ) (k : SpatialKey s j) :
    SigmaFinite (law W.σ j k.val.1 k.val.2) :=
  QG.Scalar.Binding.NativeFlags.law_sigmaFinite W.σ j _ _ (W.finite _ _ _ k.property)

end QG.Scalar.Integration.RegisteredClockBlocks
