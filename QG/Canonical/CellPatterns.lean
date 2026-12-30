import QG.ScalarModel.Laboratory
import QG.Canonical.Programs

/-! Volume III · Fix the unit-cell patterns and their pose patch before the laboratory
design runs through the dyads. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Canonical.CellPatterns

open QG.ScalarModel QG.ScalarModel.Lab

abbrev Pose := EuclideanSpace ℝ Rigid

def turnX (t : ℝ) : Mat3 :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

def turnY (t : ℝ) : Mat3 :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

def turnZ (t : ℝ) : Mat3 :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

def poseOverlap (f g : Slice) (p : Pose) : ℝ :=
  let A := turnZ (p 5) * turnY (p 4) * turnX (p 3)
  let X : Space3 := WithLp.toLp 2 ![p 0, p 1, p 2]
  ∫ y : Space3,
    let k : Space3 := WithLp.toLp 2 (A.transpose.mulVec (y-X))
    let B := A * (Matrix.of fun i j => g.1.val i j k) * A.transpose
    ∑ i, ∑ j, f.1.val i j y * B i j

def poseRows (u : Fin 10 → Slice) (p : Pose) : Pose :=
  WithLp.toLp 2 (fun a => poseOverlap (u ⟨a.val+1, by omega⟩) (u 0) p)

def Screen (C : Mat3) (q : TT) : Prop :=
  ∃ g : Test, HasCompactSupport g ∧
    ∀ i j k, transform (q.val i j) k =
      ‖k‖^6 * TTproject k C i j * transform g k

def Dilated (f g : Slice) (p : Space3) (d : ℝ) : Prop :=
  0 < d ∧ ∀ y,
    let z := d⁻¹ • (y-p)
    let a := d^(-3/2:ℝ)
    f.2 y = a*g.2 z ∧ ∀ i j, f.1.val i j y = a*g.1.val i j z

structure Library where
  extraTag : Timing.Check → Option Bool → ℤ
  distinctTags : Function.Injective (Function.uncurry extraTag)
  count : ℕ
  pattern : Fin count → Slice
  unit : ∀ i, flat (pattern i) (pattern i) = 1
  compact : ∀ i, SliceSupport (pattern i) (Metric.ball 0 0.4)
  form : Bool → Mat3
  symmetry : ∀ b, (form b).IsSymm
  independent : LinearIndependent ℝ (fun b => TTproject (axis 2) (form b))
  presets : ℕ
  pilot : Fin presets → Fin 10 → Fin count
  control : ℝ
  positive : 0 < control
  rigid : ∀ i, printed pattern (pilot i) 0 1 control
  radius : ℝ
  patch : 0 < radius
  inverseSlope : ∀ (i : Fin presets) (a : Pose), ‖a‖ ≤ control * ‖fderiv ℝ (poseRows (pattern ∘ pilot i)) 0 a‖
  continuousRows : ∀ i p, ‖p‖ < radius →
    DifferentiableAt ℝ (poseRows (pattern ∘ pilot i)) p ∧
    ‖fderiv ℝ (poseRows (pattern ∘ pilot i)) p -
      fderiv ℝ (poseRows (pattern ∘ pilot i)) 0‖ ≤ (2*control)⁻¹
  clockVisible : ∀ i p, ‖p‖ < radius →
    (1/2:ℝ) ≤ poseOverlap (pattern (pilot i 7)) (pattern (pilot i 7)) p

namespace Library

variable {ι : Type} (D : Library) (F : ι → Slice)

def atCell (k : ι) (p : Space3) (d : ℝ) : Prop :=
  ∃ j, Dilated (F k) (D.pattern j) p d

def working (I : Rails ι) (p : Space3) (d : ℝ) : Prop :=
  (∀ b, D.atCell F (I false b) p d) ∧
  ∀ b, ∃ j, Screen (D.form b) (D.pattern j).1 ∧
    Dilated (F (I true b)) (D.pattern j) p d

def pilotAt (L : Pilot ι) (p : Space3) (d : ℝ) : Prop :=
  ∃ i, ∀ k, Dilated (F (L k)) (D.pattern (D.pilot i k)) p d

/-- Distinct simultaneous working columns and heads have disjoint support
balls. The six derivative rows deliberately share the fiducial support. -/
def disjointCells (I : Set ι) (d : ℝ) : Prop :=
  ∃ a : ι → Space3, ∃ r : ι → ℝ,
    (∀ k ∈ I, 0 < r k ∧ r k < 0.4*d ∧ SliceSupport (F k) (Metric.ball (a k) (r k))) ∧
    I.PairwiseDisjoint (fun k => Metric.ball (a k) (r k))

variable {c : Constants} {x : Realized c} {w : Field x} [Fintype ι]

def installed (T : Installation w ι) (S : ℝ) (n : ℕ) : Prop :=
  let d := c.length * cell S n
  (∀ s z role, D.extraTag z role ∉ Set.Icc (T.label s) (T.label s+2)) ∧
  (∀ s, Disjoint (Set.range (Function.uncurry (T.stage s)))
    (Set.range (fun p : Bool × Bool × Fin 4 => T.write s p.1 p.2.1 p.2.2))) ∧
  (∀ i ≤ n, D.working T.shapes (T.station i) (((i:ℝ)*link S n*c.length) • axis 2) d) ∧
  ∀ s, let p := c.length • readPoint s S
    D.working T.shapes (T.stage s) p d ∧
    (∀ k, D.working T.shapes (T.rails s k) p d) ∧
    (∀ j b i, D.atCell T.shapes (T.write s j b i) p d) ∧
    (∀ t, |t-offer s S n| ≤ 0.01*cell S n →
      D.working T.shapes (T.openAt s t).input (c.length • sourcePoint s S n) d)

def grid (T : Installation w ι) (S : ℝ) (n : ℕ) (s : Program)
    (Q : PilotGrid T.modes (T.pilot s) n) : Prop :=
  let d := c.length * cell S n
  D.pilotAt T.shapes (T.pilot s) (c.length • sourcePoint s S n) d ∧
  D.pilotAt T.shapes Q.last (c.length • readPoint s S) d ∧
  (∀ i, D.pilotAt T.shapes (Q.relay i) (c.length • gridPoint S n i) d) ∧
  Disjoint (Set.range (T.pilot s)) (Set.range Q.last) ∧
  (∀ i, Disjoint (Set.range (Q.relay i)) (Set.range (T.pilot s) ∪ Set.range Q.last)) ∧
  Pairwise (fun i k => Disjoint (Set.range (Q.relay i)) (Set.range (Q.relay k)))

omit [Fintype ι] in
theorem pilotAt.fixedClock {D : Library} {F : ι → Slice} {L : Pilot ι}
    {p : Space3} {d : ℝ} (h : D.pilotAt F L p d) :
    ∃ i, ∀ q, ‖q‖ < D.radius →
      Dilated (F (L 7)) (D.pattern (D.pilot i 7)) p d ∧
      (1/2:ℝ) ≤ poseOverlap (D.pattern (D.pilot i 7)) (D.pattern (D.pilot i 7)) q := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun q hq => ⟨hi 7, D.clockVisible i q hq⟩⟩

end Library

end QG.Canonical.CellPatterns
