import QG.ScalarModel.LabCompression

/-! Volume III · Graph-device. The physical offer and the comparator open the same listed
ports with the same pilot angle. The reverse tested columns include the adjoint gate and
signed wait. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable {A : OscFrame w ι} {D : Ordinary A} {L : Pilot ι}

structure Compared (D : Ordinary A) (o : Opening A) (W : Dials A L)
    (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) where
  α : Values → ℝ
  decides : angleDecision W n S tag t o α
  meter : Spectral x.H Values
  axes : ∀ i U, MeasurableSet U →
    meter.P {y | y i ∈ U} = (w.freeΦ (A.q (L i))).P U
  write : Letter → Iso x.H x.H
  doubles : ∀ l a v, write l (D.V a v) = D.V (pressed o.input l a) v

variable {o : Opening A} {W : Dials A L} {n j : ℕ} {S t ε : ℝ} {tag : ℤ}

def branch (o : Opening A) (l : Letter) : Flag → Op x.H
  | none => (o.write l).toContinuousLinearMap * o.accept
  | some k => if k = l then o.reject else 0

def Compared.row (a : Compared D o W n S tag t) (l : Letter) : Flag → Op x.H
  | none => (a.write l).toContinuousLinearMap *
      a.meter.bounded (fun y => ↑(Real.sin (a.α y)) : Values → ℂ)
  | some k => if k = l then a.meter.bounded (fun y => ↑(Real.cos (a.α y)) : Values → ℂ) else 0

variable (U : StockBand A j ε)

def bareColumn (ρ : State x.H) (j : ℕ) (a : ℝ) (i : ℕ) :=
  x.wait (c.length*(a+physicalS j)) (ρ.vec i)

def lowColumn (τ : State x.H) (a : ℝ) (i : ℕ) (X : Forty) :=
  packet U.E j X • lowWait U X (a+physicalS j) (τ.vec i)

def before (q : ℕ) (t : ℝ) (ρ τ : State x.H) :=
  ∀ a ∈ Set.Icc (-physicalS j) t, costThrough U q a
    (bareColumn ρ j a) (lowColumn U τ a)

def operated (q : ℕ) (endTime : ℝ) (ρ τ : State x.H)
    (E : Compared U.D o W n (physicalS j) tag t) :=
  ∀ l f, ∀ a ∈ Set.Icc t endTime,
    let v := fun i => x.wait (c.length*(a-t)) (branch o l f (bareColumn ρ j t i))
    let u := fun i X => lowWait U X (a-t) (E.row l f (lowColumn U τ t i X))
    costThrough U q a v u ∧
    ∀ l' f', ∀ b ∈ Set.Icc (-physicalS j) t,
      costThrough U q b
        (fun i => x.wait (c.length*(b-t))
          ((branch o l' f').adjoint (x.wait (c.length*(t-a)) (v i))))
        (fun i X => lowWait U X (b-t)
          ((E.row l' f').adjoint (lowWait U X (t-a) (u i X))))

theorem rejectLabel (o : Opening A) (l k : Letter) (h : k ≠ l) :
    branch o l (some k) = 0 ∧ branch o l (some l) = o.reject := by
  simp [branch,h]

end Lab

end QG.ScalarModel
