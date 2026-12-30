import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourDomain
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRows

/-! Recovery of the interval generator from the finite colour rows. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C : ℝ} {A : Set ℝ}

/-- Dyadic count tails recover the interval generator on the full input.
Its value is close to the projected series on the given finite column. -/
theorem newton_colour_recover (D : Interval c s visible first stage K near T C A)
    (hC : 0 ≤ C) (hA : MeasurableSet A) {b : ℝ} (hSub : A ⊆ Iic b)
    {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (v w : completedHilbert.E)
    (hw : (base c).F.energy.P A w = w) (hn : finiteCount (base c) n w) (herr : ‖v - w‖ ≤ δ)
    (htail : let N : Spectrum completedHilbert := (base c).F.number
      ∀ k : ℕ, ‖v - N.P (Iic ((2^k * n : ℕ) : ℝ)) v‖ ≤ δ * (1/4 : ℝ)^k) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∃ y, Graph D.generator.operator v y ∧
      ‖y - E.P A (newtonColourSeries c s visible first stage K near T n w)‖ ≤
        40 * C * ((n : ℝ) + 1) * δ := by
  intro E
  let N : Spectrum completedHilbert := (base c).F.number
  let P := E.P A
  let cut (k : ℕ) := N.P (Iic ((2^k * n : ℕ) : ℝ)) v
  let u : ℕ → completedHilbert.E
    | 0 => w
    | k + 1 => P (cut (k + 1))
  have hwFix : P w = w := hw
  have hwEnergy : boundedEnergy (base c) b w :=
    (congrArg (E.P (Iic b)) hwFix.symm).trans
      ((outer_projection_of_subset E hA measurableSet_Iic hSub w).trans hwFix)
  have hCountCut (k : ℕ) : finiteCount (base c) (2^k * n) (cut k) :=
    outer_projection_of_subset N measurableSet_Iic measurableSet_Iic Subset.rfl v
  have hCount (k : ℕ) : finiteCount (base c) (2^k * n) (u k) := by
    cases k with
    | zero => simpa only [u, pow_zero, one_mul] using hn
    | succ k => exact outer_energy_project_finiteCount hA (hCountCut (k + 1))
  have hCore (k : ℕ) : u k ∈ collisionCore (base c) := by
    refine ⟨2^k * n, b, ?_, hCount k⟩
    cases k with
    | zero => exact hwEnergy
    | succ k => exact outer_projection_of_subset E hA measurableSet_Iic hSub (cut (k + 1))
  have hContract := (fromSpectral E).toEvents.contract hA
  have hError (k : ℕ) : ‖P v - u k‖ ≤ δ * (1/4 : ℝ)^k := by
    cases k with
    | zero =>
      change ‖P v - w‖ ≤ _
      calc
        _ = ‖P (v - w)‖ := by rw [map_sub, hwFix]
        _ ≤ ‖v - w‖ := hContract _
        _ ≤ _ := by simpa only [pow_zero, mul_one] using herr
    | succ k =>
      change ‖P v - P (cut (k + 1))‖ ≤ _
      rw [← map_sub]
      exact (hContract _).trans (htail (k + 1))
  obtain ⟨y, hy, hEstimate⟩ := newton_colour_domain D hC hδ (P v) u hCore hCount hError
  have hSeries := D.series ⌈b⌉₊ n w (boundedEnergy_mono (Nat.le_ceil b) hwEnergy) hn
  change Graph D.generator.operator w
    (P (newtonColourSeries c s visible first stage K near T n (P w))) at hSeries
  rw [hwFix] at hSeries
  have hId : P (P v) = P v := outer_projection_of_subset E hA hA Subset.rfl v
  have hZero := D.off hA (v - P v) (by change P (v - P v) = 0; rw [map_sub, hId, sub_self])
  have hGraph : Graph D.generator.operator (P v + (v - P v)) (y + 0) :=
    graphMem.mpr (D.generator.operator.graph.add_mem (graphMem.mp hy) (graphMem.mp hZero))
  rw [add_comm (P v), sub_add_cancel, add_zero] at hGraph
  exact ⟨y, hGraph, hEstimate _ hSeries⟩

end QG.Scalar.Laboratory
