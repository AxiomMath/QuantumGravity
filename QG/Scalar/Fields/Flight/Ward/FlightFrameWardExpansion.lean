import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEntry
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardHarmonic
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardSymbol

/-! Finite sums used to recover the original first jet after
clearing the radial denominators in the Ward reading. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

open QG.Geometry

structure FlightFrameWardField (ι : Type) where
  K : Set Param
  U : Set QuotientPoint
  mark : ι → Param
  site : ∀ i, mark i ∈ K
  compact : IsCompact K
  field : Param → Label → Source
  point : Param × QuotientPoint × Space3 → ScalarModel.Four
  smooth : ∀ x ∈ K, ∀ q ∈ U, ∀ n, ContDiffAt ℝ ∞ point (x,q,n)
  regular : ∀ x ∈ K, ∀ q ∈ U, ∀ n w a,
    ContDiffAt ℝ ∞ (flightFrameWardCoordinate (field x w) a) (point (x,q,n))

variable {ι : Type}

inductive FlightFrameWardExpansion (D : FlightFrameWardField ι) :
    (ι → ModeIndex → Label → QuotientPoint → ℝ) → Prop where
  | zero : FlightFrameWardExpansion D (fun _ _ _ _ => 0)
  | jet (l : Option (Index × Index)) (a : Option ScalarModel.Four) (d : Option (Axis × Option Axis))
      (g : Param × QuotientPoint × Space3 → ℝ)
      (hg : ∀ x ∈ D.K, ∀ q ∈ D.U, ∀ n, ContDiffAt ℝ ∞ g (x,q,n)) :
      FlightFrameWardExpansion D (fun i j w q =>
        ∫ n : Angle, g (D.mark i,q,n.val) *
          flightFrameWardEntry (D.field (D.mark i) w) l a (D.point (D.mark i,q,n.val)) *
          flightFrameWardHarmonic j d n.val ∂solid)
  | add {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}
      (hf : FlightFrameWardExpansion D f) (hg : FlightFrameWardExpansion D g) :
      FlightFrameWardExpansion D (fun i j w q => f i j w q + g i j w q)
  | scale {g : ι → ModeIndex → QuotientPoint → ℝ}
      {f : ι → ModeIndex → Label → QuotientPoint → ℝ}
      (hg : FlightFrameWardSymbol ι D.U g) (hf : FlightFrameWardExpansion D f) :
      FlightFrameWardExpansion D (fun i j w q => g i j q * f i j w q)
  | congr {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}
      (hf : FlightFrameWardExpansion D f)
      (he : ∀ i j w, ∀ q ∈ D.U, 0 < q.2 → g i j w q = f i j w q) :
      FlightFrameWardExpansion D g

namespace FlightFrameWardExpansion

variable {D : FlightFrameWardField ι} {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}

theorem neg (hf : FlightFrameWardExpansion D f) :
    FlightFrameWardExpansion D (fun i j w q => -f i j w q) :=
  (scale (.const (-1)) hf).congr fun _ _ _ _ _ _ => (neg_one_mul _).symm

theorem sub (hf : FlightFrameWardExpansion D f) (hg : FlightFrameWardExpansion D g) :
    FlightFrameWardExpansion D (fun i j w q => f i j w q - g i j w q) :=
  (hf.add hg.neg).congr fun _ _ _ _ _ _ => sub_eq_add_neg ..

theorem mul (hf : FlightFrameWardExpansion D f) {a : ι → ModeIndex → QuotientPoint → ℝ}
    (ha : FlightFrameWardSymbol ι D.U a) :
    FlightFrameWardExpansion D (fun i j w q => f i j w q * a i j q) :=
  (scale ha hf).congr fun _ _ _ _ _ _ => mul_comm ..

theorem div (hf : FlightFrameWardExpansion D f) {a : ι → ModeIndex → QuotientPoint → ℝ}
    (ha : FlightFrameWardSymbol ι D.U (fun i j q => (a i j q)⁻¹)) :
    FlightFrameWardExpansion D (fun i j w q => f i j w q / a i j q) :=
  (hf.mul ha).congr fun _ _ _ _ _ _ => div_eq_mul_inv ..

theorem sum {β : Type} [Fintype β] {F : β → ι → ModeIndex → Label → QuotientPoint → ℝ}
    (h : ∀ a, FlightFrameWardExpansion D (F a)) :
    FlightFrameWardExpansion D (fun i j w q => ∑ a, F a i j w q) := by
  classical
  suffices ∀ S : Finset β, FlightFrameWardExpansion D (fun i j w q => ∑ a ∈ S, F a i j w q)
    from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (D := D))
  | @insert a S ha ih =>
    exact ((h a).add ih).congr fun _ _ _ _ _ _ => Finset.sum_insert ha

theorem choose (P : ModeIndex → Prop) [DecidablePred P]
    (hf : FlightFrameWardExpansion D f) (hg : FlightFrameWardExpansion D g) :
    FlightFrameWardExpansion D (fun i j w q => if P j then f i j w q else g i j w q) := by
  have mask : FlightFrameWardSymbol ι D.U (fun _ j _ => if P j then (1:ℝ) else 0) :=
    .mode _ 0 zero_le_one (fun j => by split <;> simp)
  refine ((scale mask hf).add (scale ((.const 1 : FlightFrameWardSymbol ι D.U _).sub mask) hg)).congr ?_
  intro i j w q _ _
  by_cases hj : P j <;> simp only [hj,↓reduceIte,one_mul,sub_self,zero_mul,add_zero,sub_zero,zero_add]

end FlightFrameWardExpansion

end QG.Scalar.Fields
