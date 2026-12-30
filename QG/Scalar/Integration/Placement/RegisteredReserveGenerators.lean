import QG.Scalar.Integration.Placement.RegisteredBinWaves
import QG.Scalar.Integration.Placement.RegisteredTagWaves
import QG.Scalar.Integration.Placement.RegisteredReserveSpan

/-! Use the same lower index on every entry and flight tag, after
fixing the energy floor of the hard copies. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH
open Canonical.BindingRanges (shape)
open Canonical.BodyPlacement (Supported)

set_option autoImplicit false

/-- One generating wave for the auxiliary span. The bin and spare
conditions are on whole waves. On the entry and tag part the dyad
and the tag set may vary with the configuration. -/
def ReserveGenerator {c : Constants} (x : Realized c) (M C t b : ℝ) (w : ℕ → ℝ)
    (first : ℕ) (v : x.H.E) : Prop :=
  Supported x v (fun n k _ => 7 ≤ n ∧ M ≤ Body.energy c k ∧
    ‖Body.momentum c k‖ ≤ Body.energy c k / 10 ∧ ∃ i, (1/10 : ℝ) ≤ ‖shape k i‖) ∨
  (∃ (I : Set ℝ) (a : ℕ × ℕ), I ⊆ Ici M ∧
    (QG.Scalar.Binding.vacancyFramePatch x I (spareLabel a)).reads v) ∨
  Supported x v (fun _ k _ => ∃ j ≥ first, EntryOrTagSupport c C t b (r j) (w j) k)

/-- Choose the common threshold before the schedule, the guard or
any of the generators in the span. -/
theorem reserve_generators (c : Constants) (M C t : ℝ) {b : ℝ} (hb : b ≤ 1/20)
    {w : ℕ → ℝ} (hw : subpower atTop r w 0) :
    ∃ first : ℕ, ∀ {x : Realized c} {v : x.H.E},
      ReserveGenerator x M C t b w first v → ReserveWave x M t b v := by
  obtain ⟨first, ready⟩ := entryTag_reserveWave_of_tail c (C := C) (M := M) (t := t) hb hw
  refine ⟨first, ?_⟩
  intro x v h
  rcases h with bin | ⟨I, a, high, reads⟩ | tag
  · exact reserveWave_of_bin_support bin
  · exact reserveWave_of_spare_patch high reads
  · exact ready v tag

end QG.Scalar.Integration.RegisteredPrincipalVacancies
