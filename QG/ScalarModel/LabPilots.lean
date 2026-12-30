import QG.ScalarModel.LabProgram

/-! Volume III · Six rigid derivatives of one TT stencil. The pilot values, the two opening
effects and the timing report come from the indicated commuting quadratures. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

abbrev Values := Fin 10 → ℝ
abbrev Pilot (ι : Type) := Fin 10 → ι
abbrev Rigid := Fin 6

def crossOp (a : Space3) : Mat3 :=
  !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0]

def rigidRate (p : Space3) (d : ℝ) (f : TT) (a : Rigid) (i k : Axis) (r : Space3) :=
  let v := axis ⟨a.val % 3, by omega⟩
  let B := if a.val < 3 then 0 else crossOp v
  let M : Mat3 := Matrix.of fun l m => f.val l m r
  let u := if a.val < 3 then d • v else WithLp.toLp 2 (B.mulVec (r-p))
  (B*M + M*B.transpose) i k - ∑ l, u l * partialD (f.val i k) l r

def printed (F : ι → Slice) (L : Pilot ι) (p : Space3) (d C : ℝ) :=
  Function.Injective L ∧
  (∀ i, (F (L i)).2 = 0 ∧ SliceSupport (F (L i)) (Metric.ball p (0.4*d))) ∧
  ∃ M : Matrix Rigid Rigid ℝ,
    (∀ t : Rigid → ℝ, (∑ i, t i ^ 2) ≤ C^2 * ∑ j, (∑ i, t i*M i j)^2) ∧
    ∀ a i k r, rigidRate p d (F (L 0)).1 a i k r =
      ∑ j, M a j * (F (L ⟨j.val+1,by omega⟩)).1.val i k r

def targetRow (S : ℝ) (tag : ℤ) (u : ℝ → ℝ) (t : ℝ) : Values :=
  ![1,0,0,0,0,0,0,t/S+1/2,tag,u t]

def resolution (n : ℕ) (i : Fin 10) : ℝ := if i.val ≤ 7 then (n:ℝ)^(-5:ℤ) else 1/5
def gain (n : ℕ) := (n:ℝ)^12

def passes (n : ℕ) (y z : Values) (b : ℝ) :=
  ∀ i, |y i / gain n - z i| ≤ b*resolution n i

structure Dials (A : OscFrame w ι) (L : Pilot ι) where
  joint : Spectral x.H Values
  read : ∀ i U, MeasurableSet U →
    joint.P {u | u i ∈ U} = (w.Φ (A.q (L i))).P U

variable {A : OscFrame w ι} {L : Pilot ι}

def covers (D : Dials A L) (σ : State x.H) (n : ℕ) (z : Values) (δ : ℝ) :=
  1 - probability σ (D.joint.P {y | passes n y z 1}) ≤ (δ/((n:ℝ)+1)^8)^2

/-- A wrong tag or an unlit switch can never select the inner pass. -/
def angleDecision (D : Dials A L) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (o : Opening A)
    (α : Values → ℝ) :=
  let z := targetRow S tag (fun _ => 1) t
  (∀ k : ℕ, ContDiff ℝ k α) ∧
    (∀ y, α y ∈ Set.Icc 0 (Real.pi/2) ∧ (passes n y z 1 → α y = Real.pi/2) ∧
      (¬passes n y z 2 → α y = 0)) ∧
    o.accept = D.joint.bounded (fun y => ↑(Real.sin (α y)) : Values → ℂ) ∧
    o.reject = D.joint.bounded (fun y => ↑(Real.cos (α y)) : Values → ℂ)

def switchAt (enabled : Bool) (t d : ℝ) (u : ℝ → ℝ) :=
  (∀ k : ℕ, ContDiff ℝ k u) ∧ ∀ a, u a ∈ Set.Icc (0:ℝ) 1 ∧
    (enabled → |a-t| ≤ 0.01*d → u a = 1) ∧
    (enabled = false ∨ 0.011*d ≤ |a-t| → u a = 0)

abbrev Stamp := ℕ × (ℕ → ℝ)

def encodeStamp (l : List ℝ) : Stamp := (l.length,fun j => l[j]?.getD 0)

/-- Infer crossings from the observed clock phase. Report a failed
alignment with the empty list. Earlier crossings are tested on copies. -/
def stamp (s : Program) (S : ℝ) (n : ℕ) (tag : ℤ)
    (slots : List (ℝ × ℝ)) (y : Values) :=
  let now := S*(y 7 / gain n - 1/2)
  let a := terminal s S n .second
  if passes n y (targetRow S tag (fun _ => 1) a) 1 then
    encodeStamp ((slots.filter (fun z => decide (z.1 ≤ now))).map (fun z => z.1 - (now-a)))
  else encodeStamp []

def printedTimes (D : Dials A L) (s : Program) (S : ℝ) (n : ℕ) (tag : ℤ)
    (slots : List (ℝ × ℝ)) (I : Instrument x.H x.H Stamp Stamp) :=
  let read := stamp s S n tag slots
  Measurable read ∧ ∀ U, MeasurableSet U →
    (I.event 0 U).pull 1 = D.joint.P (read ⁻¹' U)

theorem disabledPilot (n : ℕ) (S t : ℝ) (i : ℤ) (y : Values)
    (ok : passes n y (targetRow S i (fun _ => 0) t) 1) :
    ¬passes n y (targetRow S i (fun _ => 1) t) 2 := by
  intro bad
  have h := ok 9
  have k := bad 9
  norm_num [targetRow, resolution, abs_le] at h k
  linarith

theorem refusalPreserves (o : Opening A) (l : Letter) (v : x.H.E)
    (off : o.accept v = 0) (back : o.reject v = v) :
    o.supply.enter l v = o.split.pair v (ket (some l)) := by
  have z : o.split.pair 0 (ket none) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [o.split.inner]
    simp
  rw [o.branches, off, back, map_zero, z, zero_add]

end Lab

end QG.ScalarModel
