import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableMatrix
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableOff

/-! Finite separation of the degree minus two inverse on each
isotropic physical slice, including the longitudinal correction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000


open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open Matrix QG.Geometry.Hamiltonian

local notation "Mat" => Matrix AuxiliarySlot AuxiliarySlot ℝ
local notation "Vec" => AuxiliarySlot → ℝ

private theorem separated_mulVec {M : E → Space3 → Space3 → Mat} {N : Space3 → Mat}
    {a : E → Space3 → Space3 → Vec} {d : Space3 → Vec}
    (hM : ∀ i j, FlightFrameSeparable I (fun t x k => (M t x k i j : ℂ))
      (fun k => (N k i j : ℂ)))
    (ha : ∀ i, FlightFrameSeparable I (fun t x k => (a t x k i : ℂ))
      (fun k => (d k i : ℂ))) (i : AuxiliarySlot) :
    FlightFrameSeparable I (fun t x k => ((M t x k).mulVec (a t x k) i : ℂ))
      (fun k => ((N k).mulVec (d k) i : ℂ)) := by
  simp only [mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul]
  exact .sum Finset.univ fun j _ => (hM i j).mul (ha j)

private theorem separated_solve (c : Constants) {H : E → Space3 → DensityValues}
    {ψ : E → Function3} (hψ : FlightFrameAtInfinity I ψ 1)
    (hi : FlightFrameAtInfinity I (fun t x => (ψ t x)⁻¹) 1)
    (hM : ∀ i j, FlightFrameSeparable I
      (fun t x k => (flightFramePlaneMatrix c (H t x) (fun r => k r) i j : ℂ))
      (fun k => (flightFramePlaneMatrix c flatValues (fun r => k r) i j : ℂ)))
    (g : Vec) (j : AuxiliarySlot) :
    FlightFrameSeparable I (fun t x k =>
      (flightFramePlaneSolve c (H t x) (ψ t x) (fun r => k r) g j : ℂ))
      (fun k => (flightFramePlaneSolve c flatValues 1 (fun r => k r) g j : ℂ)) := by
  let n (k : Space3) := fun i => k i
  let M (t : E) (x k : Space3) := flightFramePlaneMatrix c (H t x) (n k)
  let N (k : Space3) := flightFramePlaneMatrix c flatValues (n k)
  let u (t : E) (x k : Space3) := flightFrameOffInverse c (ψ t x) (n k) (fun i => g (true,i))
  let v (k : Space3) := flightFrameOffInverse c 1 (n k) (fun i => g (true,i))
  have hu (i) : FlightFrameSeparable I (fun t x k => (u t x k i : ℂ)) (fun k => (v k i : ℂ)) :=
    flight_frame_separable_off c hψ hi (g := fun _ _ _ i => g (true,i))
      (d := fun _ i => g (true,i)) (fun _ => .momentum contDiffOn_const) i
  let a (t : E) (x k : Space3) (j : AuxiliarySlot) := if j.1 then (0:ℝ) else u t x k j.2
  let d (k : Space3) (j : AuxiliarySlot) := if j.1 then (0:ℝ) else v k j.2
  have ha (i) : FlightFrameSeparable I (fun t x k => (a t x k i : ℂ)) (fun k => (d k i : ℂ)) := by
    rcases i with ⟨(_|_),r⟩
    · exact hu r
    · change FlightFrameSeparable I (fun _ _ _ => ((0 : ℝ) : ℂ)) (fun _ => ((0 : ℝ) : ℂ))
      exact .momentum contDiffOn_const
  have hMa := separated_mulVec (M := M) (N := N) (a := a) (d := d) hM ha
  let R (t : E) (x k : Space3) (i) := g (false,i) - (M t x k).mulVec (a t x k) (false,i)
  let S (k : Space3) (i) := g (false,i) - (N k).mulVec (d k) (false,i)
  have hR (i) : FlightFrameSeparable I (fun t x k => (R t x k i : ℂ)) (fun k => (S k i : ℂ)) := by
    have hG : FlightFrameSeparable I (fun _ _ _ => (g (false,i) : ℂ))
        (fun _ => (g (false,i) : ℂ)) := .momentum contDiffOn_const
    have hNeg : FlightFrameSeparable I (fun _ _ _ => (-1:ℂ)) (fun _ => (-1:ℂ)) :=
      .momentum contDiffOn_const
    apply (hG.add (hNeg.mul (hMa (false,i)))).congr <;> intros <;>
      simp only [R,S,Complex.ofReal_add,Complex.ofReal_neg,neg_one_mul,sub_eq_add_neg]
  rcases j with ⟨(_|_),r⟩
  · exact hu r
  exact flight_frame_separable_off c hψ hi (g := R) (d := S) hR r

theorem flight_frame_separable_inverse (c : Constants) {H : E → Space3 → DensityValues}
    {ψ : E → Function3} (hψ : FlightFrameAtInfinity I ψ 1)
    (hi : FlightFrameAtInfinity I (fun t x => (ψ t x)⁻¹) 1)
    (hH : ∀ t ∈ I, ∀ x, 0 < ψ t x ∧ (H t x).metric = (ψ t x)^4 • (1:Mat3))
    (hM : ∀ i j, FlightFrameSeparable I
      (fun t x k => (flightFramePlaneMatrix c (H t x) (fun r => k r) i j : ℂ))
      (fun k => (flightFramePlaneMatrix c flatValues (fun r => k r) i j : ℂ)))
    (i j : AuxiliarySlot) :
    FlightFrameSeparable I
      (fun t x k => ((flightFramePlaneMatrix c (H t x) (fun r => k r))⁻¹ i j : ℂ))
      (fun k => ((flightFramePlaneMatrix c flatValues (fun r => k r))⁻¹ i j : ℂ)) := by
  have he (P : DensityValues) {r : ℝ} (hr : 0 < r) (hp : P.metric = r^4 • (1:Mat3))
      (k : Space3) (hk : k ≠ 0) :
      ((flightFramePlaneMatrix c P (fun s => k s))⁻¹ i j : ℂ) =
        (flightFramePlaneSolve c P r (fun s => k s) (Pi.single j 1) i : ℂ) := by
    have hn : (fun s => k s) ≠ (0 : Axis → ℝ) := fun h =>
      hk (PiLp.ext fun s => congrFun h s)
    rw [← flight_frame_plane_solve c P hr hp _ hn, Matrix.mulVec_single_one]
    rfl
  refine (separated_solve c (H := H) hψ hi hM (Pi.single j 1) i).congr ?_ ?_
  · exact fun t ht x => he _ (hH t ht x).1 (hH t ht x).2
  exact he flatValues one_pos (by simp [flatValues])

end QG.Scalar.Fields
