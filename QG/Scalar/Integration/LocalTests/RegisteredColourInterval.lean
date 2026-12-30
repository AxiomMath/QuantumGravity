import QG.Scalar.Integration.Splitting.RegisteredColourClosure
import QG.Scalar.Integration.Splitting.RegisteredColourCore
import QG.Scalar.Integration.LocalTests.RegisteredColourMatrix
import QG.Scalar.Integration.Splitting.RegisteredColourMotion
import QG.Scalar.Integration.Splitting.RegisteredColourSupport

/-! The closed evolution on a bounded interval is constructed from
the hidden rows, the physical near test and the compressed difference. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open RegisteredSubtraction (middle)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- One interval with its physical core, action and uniform count price.
The interval can be a slab, a full boundary window or either intersection. -/
structure Interval (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert)
    (C : ℝ) (A : Set ℝ) where
  generator : Spectrum completedHilbert
  flow : ℝ → Unitary completedHilbert completedHilbert
  stone : Stone generator flow
  core : IsGraphCore generator.operator (collisionCore (base c))
  series : GraphReadback c s generator A visible first stage K near (middle c visible stage) T
  step : ∀ n (v : completedHilbert.E), v ∈ collisionCore (base c) →
    finiteCount (base c) n v → ∃ y, Graph generator.operator v y ∧
      finiteCount (base c) (n + 1) y ∧ ‖y‖ ≤ 5 * C * ((n : ℝ) + 1) * ‖v‖
  kernels : ColourKernelTests c generator visible
  motion : ∀ (M : RadialMotion) (t : ℝ), Function.Commute (flow t) (M.act (base c))
  cutoffs : ∃ d : ℝ, A ⊆ Iic d ∧ CountEvolution (base c)
    (matrix c s visible first stage K near T A d) flow

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
variable {C d : ℝ} {A : Set ℝ}

/-- No interval spectrum is prescribed. Essential self-adjointness uses
the single count step at all energies, with an interval-independent price. -/
theorem close (s : Schedule) (hC : 0 ≤ C) (hK : Hidden c visible K C)
    (hNear : Position c first near) (hT : Difference c visible first stage T C)
    (hA : MeasurableSet A) (hd : A ⊆ Iic d) :
    Nonempty (Interval c s visible first stage K near T C A) := by
  let F := matrix c s visible first stage K near T A d
  have hStep (n : ℕ) {v : completedHilbert.E} (hv : finiteCount (base c) n v) :=
    matrix_step s hA hC hK hNear hT d n hv
  obtain ⟨G, U, hU, hCore, hAct, hGraph⟩ := exists_colourClosure (x := base c) F
    (show 0 ≤ 5 * C by positivity) (matrix_consistent s hA hK hNear hT d)
    (fun n => matrix_symmetric s hA hK hNear hT d n n)
    (fun n _ hv => (hStep n hv).1) (fun n v _ => matrix_energy s hA hd n v)
    (fun n _ hv => (hStep n hv).2)
  have hSeries := matrix_readback s hA hd hGraph
  have hRead := hSeries.readback hA
  have hKernel := registeredColourKernels s hA hRead
    (fun n j hj => hK.vacuum j (Finset.mem_Ico.mp hj).1 n)
  refine ⟨⟨G, U, hU, hCore, hSeries, fun n v hv hn =>
    ⟨F n v, hGraph n v hv hn, hStep n hn⟩, hKernel, ?_, ⟨d, hd, hAct⟩⟩⟩
  intro M t
  refine colourStone_motion_of_core hU M hCore ?_ t
  exact hRead.signed_graph_motion (first := first) s hA M
    (fun _ _ hj => (Finset.mem_Ico.mp hj).1) (fun _ _ hj => (Finset.mem_Ico.mp hj).1)
    (fun j _ => visible_motion c visible j stage M)
    (fun _ _ => subtraction_motion c visible _ _ M) (fun j hj => hNear.motion j hj M)
    (fun j _ => middle_motion c visible stage j M) (fun n j hj => hK.motion j hj n M)
    (fun j hj => hT.motion j hj M)

namespace Interval

variable (g : Interval c s visible first stage K near T C A)

theorem off (hA : MeasurableSet A) (v : completedHilbert.E)
    (hv : (base c).F.energy.P A v = 0) : Graph g.generator.operator v 0 :=
  (g.series.readback hA).kernel_off hA hv

theorem support (hA : MeasurableSet A) :
    (∀ t (v : completedHilbert.E), (base c).F.energy.P A v = 0 → g.flow t v = v) ∧
    (∀ t (v : completedHilbert.E),
      (base c).F.energy.P A (g.flow t v) = g.flow t ((base c).F.energy.P A v)) :=
  (g.series.readback hA).stone_support hA g.stone

end Interval

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
