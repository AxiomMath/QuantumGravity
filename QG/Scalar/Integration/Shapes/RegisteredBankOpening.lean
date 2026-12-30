import QG.Scalar.Integration.Emission.RegisteredMarkedBank
import QG.Scalar.Integration.Experiments.RegisteredMarkedFamily

/-! Build the marked opening from the copy isometry, the original
admitted column and the angular resolution on the whole clock head. -/

noncomputable section
open Set

namespace QG.Scalar.Integration.RegisteredEmission.RawCopies

open ScalarModel ScalarModel.BH Witness Boson Recognition

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {IZ : Iso completedHilbert completedHilbert}

variable (D : RawCopies (elementaryInputs c).witness IZ (max 22 sched.C) N)
    (O : RegisteredReserveInputs (.marked T))
    (column : ℕ → Op completedHilbert) (support : ∀ j, column j * O.Q j = column j)
    (bound : ∀ j, ‖column j‖ ≤ 1)
    (hRead : ∀ j v, column j v ∈ closure (Submodule.span ℂ (D.waves 0 j) : Set (elementaryInputs c).witness.H.E))
    (resolution : ℕ → Spectral completedHilbert QG.Scalar.Microscopic.PhysicalClockFactor.Label)
    (angle : QG.Scalar.Microscopic.PhysicalClockFactor.Label → ℝ)
    (cosineBorel : IsBoundedBorel (fun t => (Real.cos (angle t) : ℂ)))
    (sineBorel : IsBoundedBorel (fun t => (Real.sin (angle t) : ℂ)))
    (reduces : ∀ j U, MeasurableSet U → Commute (O.Q j) ((resolution j).P U))

/-- The range and full head equations, source chain, enclosure and
mixed shift are determined before either registered cut. -/
def opening : Marked.Opening O :=
  ⟨(D.bank O.initialSources).1, (D.bank O.initialSources).2, D.enclosure O.initialSources,
    (D.bank_spec O.initialSources).1, (D.bank_spec O.initialSources).2.2.2,
    ⟨column, support, bound, hRead⟩, resolution, angle, cosineBorel, sineBorel, reduces⟩

local notation "M" =>
  D.opening O column support bound hRead resolution angle cosineBorel sineBorel reduces

/-- The same original setting, law, chart, price and generator sets
are available for both the installed orders and the polygon escape. -/
theorem opening_spec :
    let L := M
    let copies : PolygonCopies L.generators (max 22 sched.C) N := D.polygon O.initialSources
    L.read.column = column ∧ L.resolution = resolution ∧ L.angle = angle ∧
    L.generators.generators = D.waves ∧
    (∀ d j v, v ∈ D.slots d j → L.bank.source.shift v = IZ v) ∧
    (∀ q d, (copies.copies q).generators d = (D.copies q).generators d) ∧
    (∀ q, uniformFrames (copies.μ q)) ∧
    ∀ q, (copies.chart q).pole = QG.Scalar.Microscopic.PhysicalPolygonPoles.pole :=
  ⟨rfl, rfl, rfl, rfl, D.mixed_shift O.initialSources, fun _ _ => rfl, D.uniform, D.pole⟩

end QG.Scalar.Integration.RegisteredEmission.RawCopies
