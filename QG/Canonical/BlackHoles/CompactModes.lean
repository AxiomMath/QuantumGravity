import QG.ScalarModel.Canonical

/-! Volume V · The compact conjugate of an ordinary list has one change of coordinates for
all its operations. The number graph is taken before that change in either direction. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Classical

namespace QG.Canonical.CompactModes
open ScalarModel

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

def numberGraph (x : Realized c) (v : x.H.E) (K : ℝ) : Prop :=
  0 ≤ K ∧ HasSum (fun n : ℕ =>
    (1 + (n:ℝ))^3 * ‖x.F.number.P {(n:ℝ)} v‖^2) (K^2)

/-- The approximation in ordinary coordinates includes the removal of
the contracted Wick phase. Locality below is on the conjugated list. -/
structure Control (x : Realized c) (δ : ℝ) where
  V : Unitary x.H x.H
  close : ∀ v K, numberGraph x v K →
    ‖V v - v‖ ≤ δ*K ∧ ‖V.symm v - v‖ ≤ δ*K

variable {δ : ℝ}

def Control.put (C : Control x δ) : Unitary x.H x.H := C.V.trans x.J

def matrix (F : Columns x.H (ι → ℕ)) (a b : ι → ℕ) : Op x.H :=
  (F.V a).toContinuousLinearMap.comp (F.V b).toContinuousLinearMap.adjoint

/-- Identify the entire ordinary Fock factor by displacement of every
zero column, including arbitrary vectors of the complementary modes.
The physical columns are the images under the same compact conjugation
for every occupation, including above the guard. -/
structure Installed (C : Control x δ) (axis : ι → Amp) (region : Algebra x.H)
    (F : Columns x.H (ι → ℕ)) : Prop where
  orthogonal : ∀ i j, Amplitude (axis i) ∧
    pairAmp (axis i) (axis j) = if i = j then 1 else 0
  vacuum : ∃ v, F.V 0 v = C.put x.F.o
  coherent : ∀ (z : ι → ℂ) (v : F.rem.E),
    let f := ∑ i, z i • axis i
    HasSum (fun n : ι → ℕ =>
      (∏ i, z i ^ n i / Real.sqrt (n i).factorial) • C.put.symm (F.V n v))
      (Real.exp ((∑ i, ‖z i‖^2)/2) • x.F.D f (C.put.symm (F.V 0 v)))
  localized : ∀ a b, matrix F a b ∈ region

end QG.Canonical.CompactModes
