import QG.Scalar.Fields.Flight.Columns.FlightFrameRateCoefficient

/-! The spatial constant in each Cartesian symbol is its flat
value. In any product, subtract it before estimating the spectrum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

def FlightFrameAtInfinity (I : Set E) (f : E → Function3) (c : ℝ) : Prop :=
  FlightFrameCoefficient I (fun t x => f t x - c)

namespace FlightFrameAtInfinity

variable {a b : ℝ}

theorem vanishing (h : FlightFrameCoefficient I f) : FlightFrameAtInfinity I f 0 :=
  h.congr fun _ _ => funext fun _ => sub_zero _

theorem const (a : ℝ) : FlightFrameAtInfinity I (fun _ _ => a) a :=
  FlightFrameCoefficient.zero.congr fun _ _ => funext fun _ => sub_self _

theorem congr (hf : FlightFrameAtInfinity I f a) (h : EqOn g f I) (he : b = a) :
    FlightFrameAtInfinity I g b :=
  FlightFrameCoefficient.congr hf fun t ht => funext fun x => by rw [he,h ht]

theorem add (hf : FlightFrameAtInfinity I f a) (hg : FlightFrameAtInfinity I g b) :
    FlightFrameAtInfinity I (fun t x => f t x + g t x) (a + b) := by
  refine (FlightFrameCoefficient.add hf hg).congr fun _ _ => funext fun _ => ?_
  simp only [Pi.add_apply]
  ring

theorem mul (hf : FlightFrameAtInfinity I f a) (hg : FlightFrameAtInfinity I g b) :
    FlightFrameAtInfinity I (fun t x => f t x * g t x) (a * b) := by
  have h := (FlightFrameCoefficient.mul hf hg).add
    ((FlightFrameCoefficient.scale hf b).add (FlightFrameCoefficient.scale hg a))
  refine h.congr fun _ _ => funext fun _ => ?_
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → E → Function3} {A : ι → ℝ}
    (h : ∀ i ∈ s, FlightFrameAtInfinity I (F i) (A i)) :
    FlightFrameAtInfinity I (fun t x => ∑ i ∈ s, F i t x) (∑ i ∈ s, A i) := by
  have hv := FlightFrameCoefficient.sum s (a := fun i t x => F i t x - A i) h
  exact hv.congr fun _ _ => funext fun _ => by simp only [Finset.sum_apply,Finset.sum_sub_distrib]

theorem zero (hf : FlightFrameAtInfinity I f 0) : FlightFrameCoefficient I f :=
  FlightFrameCoefficient.congr hf fun _ _ => funext fun _ => (sub_zero _).symm

end FlightFrameAtInfinity

end QG.Scalar.Fields
