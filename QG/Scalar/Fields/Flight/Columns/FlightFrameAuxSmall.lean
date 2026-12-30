import QG.Scalar.Fields.Flight.Columns.FlightFrameAuxAnnihilate
import QG.Scalar.Fields.Flight.Columns.FlightFrameSchur
import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenDual

noncomputable section

open Set
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian Boson.TensorTests

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

private theorem rectangular_tail {ι κ : Type*} {d : ℝ}
    {L : E → ℝ → Matrix ι κ Op} {p : Space3 → Matrix ι κ ℂ}
    (h : FlightFrameMatrix I d L 0 p) :
    ∃ X : E → Space3 → Space3 → Matrix ι κ ℂ,
      FlightFrameMatrix I (d-1) (fun t l => (l:ℂ)^2 • L t l) X 0 := by
  choose U hU h₀ using fun i j => h i j
  refine ⟨fun t x k => Matrix.of fun i j => U i j 1 t x k, ?_⟩
  intro i j
  exact ⟨_, (hU i j).tail (h₀ i j), fun _ _ _ _ _ => rfl⟩

theorem flight_frame_aux_small (hI : IsOpen I) (hValue : ∀ t ∈ I, ∀ x, 0 < flightFrameRoot (H t x) ∧
      (H t x).metric = flightFrameRoot (H t x)^4 • (1:Mat3) ∧
      0 < 1+(H t x).lapseCorrection)
    (hz : ∀ t ∈ I, ∀ x, ∃ A : DensityRates, z t x = ((H t x).coords,A.entry))
    (hA : ∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
      (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0))
    (hN : ∀ i j, FlightFrameSeparable I
      (fun t x k => flightFramePlaneN c (H t x) k i j)
      (fun k => flightFramePlaneN c flatValues k i j))
    (m : ℕ) (s b : Bool) :
    let D := flightFrameAuxColumn
    let A := flightFrameJetMatrix c
    let F := flightFrameFreeColumn
    let N := flightFrameConstraint c
    let S := flightFrameScreenOp
    FlightFrameMatrix I 0 (fun t l => (l:ℂ)^2 •
      (S * (((F s l)ᴴ * (A (z t) l * D l)) * (N (z t) (H t) m l * ((D l)ᴴ * (A (z t) l * F b l)))) * S)) 0 0 := by
  intro D A F N S
  have hH (t : E) (ht : t ∈ I) (x : Space3) :
      ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3) :=
    ⟨flightFrameRoot (H t x), (hValue t ht x).1, (hValue t ht x).2.1⟩
  have hConstraint := (flight_frame_constraint hI hH hz hA hN m).1
  have hD := flight_frame_aux_column hI
  have hF := flight_frame_free_column hI s
  have hG := flight_frame_free_column hI b
  have hS := flight_frame_screen_matrix hI
  have hLeft := hS.mul (hF.pair hD hI hA) hI
  have hRight := (hD.pair hG hI hA).mul hS hI
  have hAnnihilate (t : E) (ht : t ∈ I) (x k : Space3) (hk : k ≠ 0) (u : Bool) :
      let D₀ := flightFrameAuxPlane k
      let M₀ := flightFrameJetPrincipal c (z t) x
      let F₀ := flightFrameFreePlane u k
      let S₀ := flightFrameProjector k
      D₀ᴴ * (M₀ * F₀) * S₀ = 0 ∧ S₀ * (F₀ᴴ * (M₀ * D₀)) = 0 := by
    obtain ⟨r, hr⟩ := hz t ht x
    exact flight_frame_aux_annihilate c (z t) x (H t x) (hValue t ht x).1
      (hValue t ht x).2.1 r hr hk u
  have hLeftZero := hLeft.congr (S := 0)
    (T := fun t l => S * ((F s l)ᴴ * (A (z t) l * D l)))
    (fun _ _ _ _ => rfl) (fun t ht x k hk => (hAnnihilate t ht x k hk s).2.symm)
    (fun _ _ => rfl)
  have hRightZero := hRight.congr (S := 0)
    (T := fun t l => (D l)ᴴ * (A (z t) l * F b l) * S)
    (fun _ _ _ _ => rfl) (fun t ht x k hk => (hAnnihilate t ht x k hk b).1.symm)
    (fun _ _ => rfl)
  obtain ⟨P, hP⟩ := rectangular_tail hLeftZero
  have hProduct := hP.mul (hConstraint.mul hRightZero hI) hI
  rw [show 0 + ((1:ℝ)/2 + 1) - 1 + (-2 + (1 + 1/2 + 0)) = 0 by norm_num] at hProduct
  refine hProduct.congr (fun t _ l _ => ?_) (fun t _ x k _ => ?_) (fun k _ => ?_)
  · calc
      _ = (l:ℂ)^2 • ((S * ((F s l)ᴴ * (A (z t) l * D l))) *
            (N (z t) (H t) m l * ((D l)ᴴ * (A (z t) l * F b l) * S))) := by
        simp only [Matrix.mul_assoc]
      _ = _ := (Matrix.smul_mul ((l:ℂ)^2) (S * ((F s l)ᴴ * (A (z t) l * D l)))
        (N (z t) (H t) m l * ((D l)ᴴ * (A (z t) l * F b l) * S))).symm
  · simp only [Pi.zero_apply, Matrix.mul_zero]
  · simp only [Pi.zero_apply, Matrix.zero_mul]

end QG.Scalar.Fields
