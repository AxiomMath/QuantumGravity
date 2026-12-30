import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeGram
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeRange
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineOriginal
import QG.Scalar.BlackHoles.Binding.Occupation.NativeSelected

/-! Use the same reference and actual band for the original and the
extra multiplicity. The common reference is fixed before the puts. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson RegisteredLineReference
open QG.Scalar.Binding.NativeAmbient (Row encode)
open Canonical.ReleasedColumn (ReleaseIndex)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {c : Constants} {J : ℝ} (Z : RegisteredClockBlocks) (j : ℕ)
    (d : Canonical.BH.Compression (elementaryInputs c).witness J Z.s)
    (μ : Measure Front.Fine) [IsFiniteMeasure μ]

local notation "ν" => μ.prod (volume : Measure Space3)
/-- The original projection on the elementary carrier. -/
abbrev lineBandProject : Op completedHilbert := Canonical.BH.bandProject d j

local notation "P" => lineBandProject Z j d

/-- Once the original read has been chosen, the only extra spectral
choice is an isometric identification with its spatial complement. -/
theorem exists_nativeGram {R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 ν}
    (hR : ∀ v, ‖R v‖ = ‖P v‖)
    {W : Submodule ℂ (Lp completedHilbert.E 2 ν)} (hRW : R.range ≤ W)
    {A N : Op completedHilbert} (hA : IsStarProjection A) (hN : IsStarProjection N)
    (apart : P * A = 0) (sum : P + A + N = 1)
    (e : A.range ≃ₗᵢ[ℂ] ↥(W ⊓ R.rangeᗮ)) :
    let y := lineUnwind Z.s j d.C R (lineAdditional e)
    (∀ t, Set.range (fun u => y u t) = (W : Set (Lp completedHilbert.E 2 ν))) ∧
    ∃ f : completedHilbert.E → ReleaseIndex → completedHilbert.E,
      Z.LineGram j μ N f ∧ (∀ u, StronglyMeasurable (f u)) ∧
      ∀ u, ∀ᵐ t : ℝ ∂volume, (fun p : Front.Fine × Space3 => f u (p.1,t,p.2)) =ᵐ[ν] ⇑(y u t) := by
  have hP := lineBand_project d j
  have comm := lineBand_phase_commute d j
  have orth (u v : completedHilbert.E) : ⟪R u, lineAdditional e v⟫_ℂ = 0 := by
    have hv : lineAdditional e v ∈ W ⊓ R.rangeᗮ :=
      (lineAdditional_range e) ▸ ⟨v, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal (show R u ∈ R.range from ⟨u, rfl⟩) hv.2
  exact ⟨lineUnwind_range Z.s j hP hA apart hR hRW e comm,
    exists_lineGram μ Z j d.C P A N hP hA hN sum comm R (lineAdditional e)
      hR (lineAdditional_norm e) orth⟩

section Installed

variable {x : Realized c} {w : Field x} {f : Factors x} {F : Barrier}
    {sys : QG.Canonical.BH.System w f J F} {ε : ℝ} {ρ : Measure Mat3} {C : Front.Centre}
    (read : QG.Canonical.BH.Front.Read sys ε ρ C)
    (σ : ℕ → ℝ → ℝ → Measure Row)
    (hσ : ∀ i b z, QG.Scalar.Binding.NativeAmbient.Eligible sys i b z → SFinite (σ i b z))

/-- On the registered label law the extended binding rows agree with the rows used before
registration, simultaneously for every vector and spatial coordinate on the true dyad. -/
theorem lineOriginal_selected (S : Canonical.SpatialInput.Residual x) :
    let m := RegisteredLineReference.measure read.L read.enter sys.clock.s σ hσ
    let L := QG.Scalar.Binding.NativeRows.residual S (QG.Scalar.Binding.NativeSelected.law σ) m
    ∀ᵐ p ∂m, ∀ v Y, L.full p.1.1 (BH.total p.1) p.1.2.2.1 v (p,Y) =
      (QG.Scalar.Binding.NativeSelected.spatial read σ hσ S).full p.1.1 (BH.total p.1) p.1.2.2.1 v (p,Y) := by
  filter_upwards [native read.L read.enter sys.clock.s σ hσ] with p hp v Y
  exact (QG.Scalar.Binding.NativeSelected.full_of_eligible read σ hσ S hp v (p,Y)).symm

end Installed

end QG.Scalar.Integration.RegisteredClockBlocks
