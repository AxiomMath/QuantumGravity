import QG.Scalar.Laboratory.Communication.Controllers.RetainBank
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! Elementary bands for estimates on the retained Fock data. -/

noncomputable section

open Set
open QG.ScalarModel QG.ScalarModel.Lab QG.Recognition
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Canonical

namespace QG.Scalar.Measurements.Laboratory.Registration

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} (r : Registration c) {j : ℕ}

/-- The same selector read on the elementary Fock space. -/
def baseLabels (D : Labels r.x j) : Labels (base c) j :=
  ⟨D.U, D.selects, D.momentum, D.reads⟩

private def baseBank {n : ℕ} (B : Timing.DialBank r.x n) : Timing.DialBank (base c) n := { B with }

private def emptyFrame {x : Realized c} (w : Field x) : OscFrame w Empty where
  rem := x.H
  V := fun _ => (LinearIsometryEquiv.refl ℂ _).toLinearIsometry
  orthogonal := fun a b hab => (hab (Subsingleton.elim a b)).elim
  total := dense_univ.mono fun v _ => by
    have hv : v ∈ ⋃ _ : Empty → ℕ, Set.range (LinearIsometryEquiv.refl ℂ x.H.E).toLinearIsometry :=
      mem_iUnion.mpr ⟨Empty.elim, v, rfl⟩
    exact Submodule.subset_span hv
  q := Empty.elim
  p := Empty.elim
  skew := ⟨fun i => i.elim, fun i => i.elim⟩
  numbers := fun i => i.elim

private def baseBandWith {ι ι₀ : Type} {A : OscFrame r.field ι}
    {A₀ : OscFrame (baseField c) ι₀} {ε : ℝ}
    (U : Timing.StockBand A j ε) (D₀ : Ordinary A₀)
    (hClock : Timing.clockPlane (r.baseBank U.modes) A₀) : Timing.StockBand A₀ j ε where
  labels := r.baseLabels U.labels
  B := U.B
  E := U.E
  narrow := U.narrow
  D := D₀
  r := U.r
  modes := r.baseBank U.modes
  orthogonal := hClock
  d := U.d
  symmetry := U.symmetry
  kernel := U.kernel
  shifted := U.shifted
  bounded := U.bounded
  P := 0
  support := by
    refine ⟨by simp, by simp, by simp, ?_, fun _ => Commute.zero_left _,
      fun _ _ => Commute.zero_left _, Commute.zero_left _, ?_⟩
    · exact ⟨0, Fin.elim0, fun z => by
        rw [zero_apply]
        exact subset_closure (Submodule.zero_mem _)⟩
    · intro v
      simp only [zero_apply]
      exact (map_zero (QG.Scalar.Binding.RowMate.mateOp (base c).θ.boundary.symmetry)).symm
  fit := by
    intro v
    have hZero : Graph (base c).D.energy.operator 0 0 :=
      graphMem.mpr (base c).D.energy.operator.graph.zero_mem
    refine ⟨⟨0, ?_, by simp⟩, fun t => by simp⟩
    simpa only [zero_apply, map_zero] using hZero

/-- An elementary band on matching quadratures, with the same ordinary
columns, selector, dial and kernel and zero projection. -/
def baseBand {ι : Type} {A : OscFrame r.field ι}
    {A₀ : OscFrame (baseField c) ι} {ε : ℝ}
    (hq : A₀.q = A.q) (hp : A₀.p = A.p) (U : Timing.StockBand A j ε) :
    Timing.StockBand A₀ j ε :=
  r.baseBandWith (A₀ := A₀) U
    ⟨U.D.toColumns, by
      rw [hq, hp, ← r.ordinary]
      exact U.D.ladder⟩
    (by
      unfold Timing.clockPlane
      rw [hq, hp]
      exact U.orthogonal)

/-- The data used by frame-independent flight estimates on the elementary
Fock space, with no addressed modes and zero projection. -/
def baseFlightBand {ι : Type} {A : OscFrame r.field ι} {ε : ℝ}
    (U : Timing.StockBand A j ε) : Timing.StockBand (emptyFrame (baseField c)) j ε :=
  r.baseBandWith U ⟨(emptyFrame (baseField c)).toColumns, fun i => i.elim⟩
    (fun _ _ i => i.elim)

end QG.Scalar.Measurements.Laboratory.Registration
