import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum
import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Closed span and spectral support of the original clock puts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open QG.Recognition (onTotal totalSpan)
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.MovingShiftGraph (kineticBand)
open Scattering (wave_extensionality)
open private mass_pos energyProjection_of_shell freeTotal_eq_mass_mul
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants}

local notation "X" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)

/-- Split pairs determine the closed span, recoil cut and kinetic band of
every put in the same clock block. -/
theorem put_of_pairs (Z : RegisteredClockBlocks) (S : Set completedHilbert.E) (j : ℕ)
    (pairs : ∀ v y,
      let w := Z.put j ((Z.join j).pair v y)
      w ∈ closure (Submodule.span ℂ S : Set completedHilbert.E) ∧
        Supported X w (fun _ k _ =>
          ((1/4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) ∧
            ‖Body.momentum c k‖ ≤ r j / 50)) :
    ∀ u, Z.put j u ∈ closure (Submodule.span ℂ S : Set completedHilbert.E) ∧
      QG.Scalar.Binding.RowMomentum.cut X (Metric.closedBall 0 (r j / 50)) (Z.put j u) = Z.put j u ∧
      (X).F.energy.P (kineticBand c (1/4) 4 (r j)) (Z.put j u) = Z.put j u := by
  let T : Between (Z.H j) completedHilbert := (Z.put j).toContinuousLinearMap
  let M := Submodule.span ℂ S
  let R : Set Space3 := Metric.closedBall 0 (r j / 50)
  let P : Op completedHilbert := QG.Scalar.Binding.RowMomentum.cut X R
  let E : Op completedHilbert := (X).F.energy.P (kineticBand c (1/4) 4 (r j))
  have hTotal := pairTotal (Z.join j)
  have hSpan : Submodule.span ℂ (Set.range
      (fun p : completedHilbert.E × Z.line.H.E => (Z.join j).pair p.1 p.2)) ≤
      M.topologicalClosure.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v, y⟩, rfl⟩
    exact (pairs v y).1
  have hCuts (w : completedHilbert.E)
      (h : Supported X w (fun _ k _ =>
        ((1/4 : ℝ) * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) ∧
          ‖Body.momentum c k‖ ≤ r j / 50)) : P w = w ∧ E w = w := by
    constructor
    · apply wave_extensionality (X).F
      intro n
      have hR : MeasurableSet R := Metric.isClosed_closedBall.measurableSet
      filter_upwards [QG.Scalar.Binding.RowMomentum.cut_wave X hR n w, h n] with k hCut hSupport
      change (X).F.wave n (QG.Scalar.Binding.RowMomentum.cut X R w) k = (X).F.wave n w k
      rw [hCut]
      split_ifs with hMem
      · rfl
      · funext σ
        symm
        apply not_ne_iff.mp
        intro hNonzero
        exact hMem (by simpa only [R, Metric.mem_closedBall, dist_zero_right] using
          (hSupport σ hNonzero).2)
    · apply energyProjection_of_shell X measurableSet_Icc
      intro n
      filter_upwards [h n] with k hSupport σ hNonzero
      obtain ⟨hLow, hHigh⟩ := (hSupport σ hNonzero).1
      rw [freeTotal_eq_mass_mul]
      change (c.mass * (1/4)) * r j ≤ c.mass * Body.energy c k ∧
        c.mass * Body.energy c k ≤ (c.mass * 4) * r j
      rw [mul_assoc, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left hLow mass_pos.le, mul_le_mul_of_nonneg_left hHigh mass_pos.le⟩
  have hP : P ∘L T = T :=
    onTotal hTotal fun a => (hCuts _ (pairs a.1 a.2).2).1
  have hE : E ∘L T = T :=
    onTotal hTotal fun a => (hCuts _ (pairs a.1 a.2).2).2
  intro u
  refine ⟨?_, DFunLike.congr_fun hP u, DFunLike.congr_fun hE u⟩
  exact closure_minimal hSpan (M.isClosed_topologicalClosure.preimage T.continuous)
    ((totalSpan _).mp hTotal u)

end QG.Scalar.Integration.RegisteredClockBlocks
