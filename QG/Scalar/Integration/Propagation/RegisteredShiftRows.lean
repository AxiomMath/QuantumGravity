import QG.Scalar.Integration.Propagation.RegisteredShiftVacancy
import QG.Scalar.Integration.Placement.RegisteredShiftEntry
import QG.Scalar.Integration.Propagation.RegisteredShiftTriangle
import QG.Scalar.Integration.Placement.RegisteredReserveGenerators
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftEnclosed

/-! The low multipliers and retained hard tests on one table.
The threshold for the entry and travelling supports is independent
of the eventual retained price and of the choice of copies. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Fields
open Canonical.BindingRanges (shape)
open Canonical.BodyPlacement (Supported)
open RegisteredPrincipalVacancies
open QG.Scalar.Dynamics.Radiation (ShiftRows ShiftLowTest)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {C R₀ K t b : ℝ} {w : ℝ → ℝ}

/-- The same hard patch is used to include the old copies and to
test the complementary supports at every dyadic threshold. -/
def rows (c : Constants) (hC : 1 ≤ C) (hR : Real.exp 1 ≤ R₀) (top : ℝ)
    (order : ResponseRetainedRow ≃ ℕ) (K : ℝ) (w : ℝ → ℝ) : ShiftRows c :=
  ⟨C, hC, R₀, hR, patch c C, top, order, ShiftLowTest c K w (patch c C)⟩

theorem enclosed (c : Constants) (hC : 1 ≤ C) (hR : Real.exp 1 ≤ R₀) (top : ℝ)
    (order : ResponseRetainedRow ≃ ℕ) (hK : 100 ≤ K) (hw : subpower atTop id w 0) :
    (rows c hC hR top order K w).Enclosed := by
  refine ⟨⟨K, by linarith only [hK], w, hw, rfl⟩, Eventually.of_forall ?_⟩
  rintro _ i rfl
  exact patch_exterior c C i

/-- Use the triangular subpatch of `sp:I:sec:placement` for higher counts. These same
generators supply the reserve and shift tests. -/
def Generator (x : Realized c) (M A t b : ℝ) (width : ℕ → ℝ)
    (start : ℕ) (v : x.H.E) : Prop :=
  Supported x v (fun n k _ => 7 ≤ n ∧ M ≤ Body.energy c k ∧
    ‖Body.momentum c k‖ ≤ Body.energy c k / 10 ∧ ∃ i, (3/10 : ℝ) ≤ ‖shape k i‖) ∨
  (∃ (I : Set ℝ) (a : ℕ × ℕ), I ⊆ Ici M ∧
    (QG.Scalar.Binding.vacancyFramePatch x I (spareLabel a)).reads v) ∨
  Supported x v (fun _ k _ => ∃ j ≥ start, EntryOrTagSupport c A t b (r j) (width j) k)

theorem Generator.reserve {x : Realized c} {M A : ℝ} {width : ℕ → ℝ} {start : ℕ}
    {v : x.H.E} (h : Generator x M A t b width start v) :
    ReserveGenerator x M A t b width start v := by
  rcases h with bin | other
  · left
    intro n
    filter_upwards [bin n] with k hk σ hσ
    obtain ⟨hn, hM, recoil, i, hi⟩ := hk σ hσ
    exact ⟨hn, hM, recoil, i, (by norm_num : (1/10 : ℝ) ≤ 3/10).trans hi⟩
  · exact Or.inr other

/-- One width function works for all configurations, for both
registrations, and for every later increase in the energy cap. -/
theorem generators (c : Constants) (A : ℝ) (ht : 0 < t) (hb : b ∈ Ioc (0:ℝ) (1/20))
    {width : ℕ → ℝ} (hw : subpower atTop r width 0) :
    ∃ K₀ ≥ (100 : ℝ), ∃ f : ℝ → ℝ, subpower atTop id f 0 ∧
      ∀ K ≥ K₀, ∀ (C : ℝ) {x : Realized c} {M : ℝ} {start : ℕ} {v : x.H.E},
        Generator x M A t b width start v → Supported x v (ShiftLowTest c K f (patch c C)) := by
  obtain ⟨K₀, h₀, f, hf, tag⟩ := entryOrTagSupport_shiftLow c A ht hb.1 hb.2 hw
  refine ⟨K₀, h₀, f, hf, ?_⟩
  intro K hK C x M start v hv
  have h := h₀.trans hK
  rcases hv with bin | ⟨I, a, _, reads⟩ | travel
  · intro n
    filter_upwards [bin n] with k hk σ hσ
    obtain ⟨hn, _, recoil, large⟩ := hk σ hσ
    exact triangle_low h f _ k σ hn recoil large
  · exact (onSide_sparePatch x I a).low reads h f C
  · intro n
    filter_upwards [travel n] with k hk σ hσ
    obtain ⟨j, _, hEntry⟩ := hk σ hσ
    exact tag K hK _ j k σ hEntry

end QG.Scalar.Integration.RegisteredShift
