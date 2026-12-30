import QG.Scalar.Integration.Placement.RegisteredPlacedClock
import QG.Scalar.Integration.Placement.RegisteredLatePowers
import QG.Spectral.Core

/-! The full inactive clock projection in the original placed energy graph. -/

noncomputable section
open Set ContinuousLinearMap QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration
open QG.Scalar.Binding.MovingShiftGraph (HeadBand)
open ClockBlocks
open private total range range_le_total total_complete mem_complement coordinates sourceSum coordinate_eq
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockBlocks

attribute [local instance] total_complete

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} (A : ClockBlocks H ℕ)

/-- Both rotated columns are read by the orthogonal projection onto the
closed sum of the actual active blocks. -/
def responseClockActive : Op H :=
  (total A).starProjection

theorem response_clock_active_sum (v : H.E) :
    HasSum (fun j => (A.block j).activeProjection v) (responseClockActive A v) := by
  let T := responseClockActive A
  have hi (j : ℕ) : T (coordinates A v (some j) : H.E) = coordinates A v (some j) :=
    Submodule.starProjection_eq_self_iff.mpr
      (range_le_total A j (coordinates A v (some j)).property)
  have hn : T (coordinates A v none : H.E) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (coordinates A v none).property
  have h := (sourceSum A v).mapL T
  have hs := (Option.some_injective ℕ).hasSum_iff
    (f := fun i => T (coordinates A v i : H.E)) (a := T v)
  have hz : ∀ i ∉ Set.range (some : ℕ → Option ℕ), T (coordinates A v i : H.E) = 0 := by
    rintro (none | i) hz
    · exact hn
    · exact (hz ⟨i, rfl⟩).elim
  apply ((hs hz).mpr h).congr_fun
  intro j
  exact (coordinate_eq A v j).symm.trans (hi j).symm

theorem response_clock_inactive (v : H.E) :
    ∀ j, (A.block j).activeProjection (v - responseClockActive A v) = 0 := by
  apply (mem_complement A _).mp
  exact Submodule.sub_starProjection_mem_orthogonal v

variable {c : Constants} {x : Realized c}

theorem response_initial_placed_inactive_power (B : ClockBlocks x.H ℕ)
    (V : Unitary x.H x.H)
    (band : HeadBand x (fun j v => V ((B.block j).activeProjection v)) QG.ScalarModel.BH.r)
    (hE : x.F.energy.nonnegative) {q : ℝ} (hq : 0 ≤ q) :
    ∃ C ≥ (0 : ℝ), ∀ v y : x.H.E, Graph (x.F.energy.power q) v y →
      x.F.energy.graphBound q (V (V.symm v - responseClockActive B (V.symm v)))
        (C * ‖y‖) := by
  let T : Op x.H := unitaryOp V * responseClockActive B
  have ht (j : ℕ) (v : x.H.E) :
      T ((B.block j).activeProjection v) = V ((B.block j).activeProjection v) := by
    change V (responseClockActive B ((B.block j).activeProjection v)) = _
    rw [show responseClockActive B ((B.block j).activeProjection v) =
        (B.block j).activeProjection v from
      Submodule.starProjection_eq_self_iff.mpr (range_le_total B j ⟨v, rfl⟩)]
  have hg : CutGrowth x.F.energy (T * unitaryOp V.symm) 1 := by
    apply CutGrowth.placed T V (fun j => (B.block j).activeProjection)
      (fun j => (B.block j).activeProjection_project.isSelfAdjoint)
      (fun v => ((response_clock_active_sum B v).mapL (unitaryOp V)).congr_fun
        (fun j => (ht j v))) zero_le_one band
    exact ⟨band.lower, band.upper, band.lower_pos, band.lower_le_upper, fun j v => by
      rw [Real.rpow_one, ht]
      exact band.fixes j v⟩
  obtain ⟨C, hC, h⟩ := hg.power hE zero_lt_one hq
  rw [one_mul] at h
  refine ⟨1 + C, by positivity, fun v y hv => ?_⟩
  obtain ⟨z, hz, hn⟩ := h v (mem_univ _) y hv
  have hval : v - (T * unitaryOp V.symm) v =
      V (V.symm v - responseClockActive B (V.symm v)) := by
    change v - V (responseClockActive B (V.symm v)) = _
    rw [map_sub, V.apply_symm_apply]
  exact ⟨y - z, hval ▸ graphSub hv hz,
    (norm_sub_le _ _).trans (by rw [add_mul, one_mul]; exact add_le_add_right hn _)⟩

end QG.Scalar.Fields
