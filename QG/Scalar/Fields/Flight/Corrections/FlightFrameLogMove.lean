import QG.Scalar.Fields.Flight.Corrections.FlightFramePolarMove
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogRow

/-! Leading equation of the physical normalized velocity after
the exact logarithmic tangent change, including the flat end. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 320000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul


local notation "Mask" => flightFrameProjector
local notation "Model" => Space3 → Plane

local notation "direct" => flightFramePlaneDirect
open QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet QG.Geometry Canonical.BH.RegularFlow
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}
variable {p q : E → Function3}

private theorem flat_move (c : Constants) {k : Space3} (hk : k ≠ 0) :
    flightFramePlaneMove (fun p => flightFramePolar 1 p false)
      (flightFrameNormalizedPlane c (fun _ => (flatValues.coords,0)) (fun _ => flatValues) 0) k =
      direct (fun w => (‖w‖:ℂ)) k := by
  have h₁ : flightFrameRoot flatValues = 1 := by
    change Real.sqrt (Real.sqrt 1) = 1
    simp
  have h₂ : flatValues.metric = flightFrameRoot flatValues ^ 4 • (1:Mat3) := by
    rw [h₁,one_pow,one_smul]
    rfl
  have h₃ : flightFrameCone flatValues = fun w => (‖w‖:ℂ) := by
    funext w
    rw [flightFrameCone,h₁]
    simp [flatValues]
  have h₄ : (DensityRates.ofEntry 0).entry = 0 := funext (DensityRates.entry_ofEntry _)
  have hFlat := flight_frame_polar_move c (fun _ => (flatValues.coords,0)) (fun _ => flatValues)
    0 (by rw [h₁]; exact one_pos) h₂ (DensityRates.ofEntry 0) (by rw [h₄]) hk
  rw [h₁,h₃] at hFlat
  exact hFlat

theorem flight_frame_log_move (hI : IsOpen I) (hValue : ∀ t ∈ I, ∀ x, 0 < flightFrameRoot (H t x) ∧
      (H t x).metric = flightFrameRoot (H t x)^4 • (1:Mat3) ∧
      0 < 1+(H t x).lapseCorrection)
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (hp : FlightFrameCoefficient I p) (hq : FlightFrameCoefficient I q)
    (hpH : ∀ t ∈ I, ∀ x, p t x = Real.log ((H t x).metric 0 0)) (m : ℕ) :
    let L := fun t => flightFrameLogColumn (p t) (q t)
    let R := fun t l => flightFrameMove (flightFrameRow (L t) false) (flightFrameRow (L t) true)
      (flightFrameNormalized c (z t) (H t) m l) l
    FlightFrameSplit I 1 R (fun t x => direct (flightFrameCone (H t x)))
      (direct (fun k => (‖k‖:ℂ))) := by
  intro L R
  let ψ := fun t x => flightFrameRoot (H t x)
  have hH (t : E) (ht : t ∈ I) (x : Space3) :
      ∃ a > (0:ℝ), (H t x).metric = a^4 • (1:Mat3) :=
    ⟨_,(hValue t ht x).1,(hValue t ht x).2.1⟩
  have hψ (t : E) (ht : t ∈ I) (x : Space3) : 0 < ψ t x ∧ p t x = Real.log (ψ t x ^ 4) := by
    refine ⟨(hValue t ht x).1,?_⟩
    rw [hpH t ht x,(hValue t ht x).2.1]
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,ψ]
  have hCol := flight_frame_log_row hI hp hq hψ
  have hP : FlightFrameSplit I 0 (fun t _ => flightFrameRow (L t) false)
      (fun t x k => flightFramePolar (ψ t x) k false) (fun k => flightFramePolar 1 k false) :=
    fun s => (hCol s).1
  choose W hW using fun s => (hCol s).2
  have hZ : FlightFrameSplit I 0 (fun t _ => flightFrameRow (L t) true)
      (fun t x k s => W s t x k) 0 := fun s => hW s
  have h := (flight_frame_normalized_plane hI hH hz hA hN m).move hP hZ hI
  refine h.congr (fun _ _ _ _ => rfl) ?_ ?_
  · intro t ht x k hk
    obtain ⟨a,ha⟩ := hz t ht x
    exact (flight_frame_polar_move c (z t) (H t) x (hValue t ht x).1
      (hValue t ht x).2.1 a ha hk).symm
  exact fun k hk => (flat_move c hk).symm

end QG.Scalar.Fields
