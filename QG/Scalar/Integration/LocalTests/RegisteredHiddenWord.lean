import QG.Scalar.Integration.LocalTests.RegisteredColourPair
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! Finite strings for `sp:I:qu:hidden-test`. At a fixed visible dyad the two colours may
alternate. Only the original count projections and the four kinds of energy intervals in
the installation occur. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- The common slab, full boundary and the two adjacent intersections. -/
inductive Piece (B : ℝ) : Set ℝ → Prop
  | slab (j : ℕ) : Piece B (rareReturn_outerDyadicSlab B j)
  | full (j : ℕ) : Piece B (rareReturn_outerDyadicBoundaryWindow B j)
  | left (j : ℕ) : Piece B
      (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B j)
  | right (j : ℕ) : Piece B
      (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B (j+1))

theorem Piece.measurable {B : ℝ} {A : Set ℝ} (h : Piece B A) (hB : 0 < B) :
    MeasurableSet A := by
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  cases h with
  | slab j => exact hI j
  | full j => exact hJ j
  | left j => exact (hJ j).inter (hI j)
  | right j => exact (hJ j).inter (hI (j+1))

/-- The count-compressed hidden operator within one selected visible carrier. -/
def hiddenLetter (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (i n : ℕ) : Op completedHilbert :=
  let N : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  let D := outerVisibleCarrierProjection completedSectors c visible i stage
  N * (D * K n i * D) * N

inductive HiddenWord (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (B : ℝ) (i : ℕ) :
    (ℝ → completedHilbert.E) → Prop
  | free (v : completedHilbert.E) (hv : v ∈ collisionCore (base c)) :
      HiddenWord c visible stage K B i (fun t => (base c).F.free t v)
  | cut {u} (hu : HiddenWord c visible stage K B i u) {A : Set ℝ} (hA : Piece B A) :
      HiddenWord c visible stage K B i (fun t => (base c).F.energy.P A (u t))
  | count {u} (hu : HiddenWord c visible stage K B i u) (n : ℕ) :
      HiddenWord c visible stage K B i (fun t => (base c).F.number.P (Iic (n : ℝ)) (u t))
  | act {u} (hu : HiddenWord c visible stage K B i u) (b : Bool) (n : ℕ) :
      HiddenWord c visible stage K B i (fun t => hiddenLetter c visible stage (K b) i n (u t))

/-- The span permits different visible dyads in different summands. -/
def hiddenFamilies (c : Constants) (visible : ℕ) (stage : ℕ → ℕ)
    (K : Bool → ℕ → ℕ → Op completedHilbert) (B : ℝ) :
    Submodule ℂ (ℝ → completedHilbert.E) :=
  Submodule.span ℂ {u | ∃ i ≥ visible, HiddenWord c visible stage K B i u}

variable {c : Constants} {visible : ℕ} {stage : ℕ → ℕ}
variable {K : Bool → ℕ → ℕ → Op completedHilbert} {B : ℝ} {u : ℝ → completedHilbert.E}

theorem HiddenWord.mem {i : ℕ} (hu : HiddenWord c visible stage K B i u) (hi : visible ≤ i) :
    u ∈ hiddenFamilies c visible stage K B :=
  Submodule.subset_span ⟨i, hi, hu⟩

theorem hidden_free (visible : ℕ) (stage : ℕ → ℕ) (K : Bool → ℕ → ℕ → Op completedHilbert)
    (B : ℝ) {v : completedHilbert.E} (hv : v ∈ collisionCore (base c)) :
    (fun t => (base c).F.free t v) ∈ hiddenFamilies c visible stage K B :=
  (HiddenWord.free v hv).mem (le_refl visible)

theorem hidden_map {T : Op completedHilbert}
    (hT : ∀ i ≥ visible, ∀ u, HiddenWord c visible stage K B i u →
      (fun t => T (u t)) ∈ hiddenFamilies c visible stage K B)
    (hu : u ∈ hiddenFamilies c visible stage K B) :
    (fun t => T (u t)) ∈ hiddenFamilies c visible stage K B := by
  let P := hiddenFamilies c visible stage K B
  unfold hiddenFamilies at hu
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨i, hi, hw⟩ := h
    exact hT i hi u hw
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact P.zero_mem
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, map_add]
    exact P.add_mem hu hv
  | smul z u _ hu =>
    simp only [Pi.smul_apply, map_smul]
    exact P.smul_mem z hu

theorem hidden_cut {A : Set ℝ} (hA : Piece B A) (hu : u ∈ hiddenFamilies c visible stage K B) :
    (fun t => (base c).F.energy.P A (u t)) ∈ hiddenFamilies c visible stage K B :=
  hidden_map (fun _ hi _ hw => (hw.cut hA).mem hi) hu

theorem hidden_count (n : ℕ) (hu : u ∈ hiddenFamilies c visible stage K B) :
    (fun t => (base c).F.number.P (Iic (n : ℝ)) (u t)) ∈ hiddenFamilies c visible stage K B :=
  hidden_map (fun _ hi _ hw => (hw.count n).mem hi) hu

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
