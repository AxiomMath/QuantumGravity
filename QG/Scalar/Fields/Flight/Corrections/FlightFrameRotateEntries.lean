import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateIntegral
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotationSpectra

/-! Transfer the physical rotation identities to the Fourier
kernels, simultaneously at all angular inputs. -/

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

open Metric QG.Scalar.Binding.PressureFillingGateCovariance

local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3
local notation "Mat" => Matrix Component Component ℂ

variable {ι : Type} [Fintype ι]


theorem flight_frame_rotate_entries (U : Rot) (i j : ι → Component) (a : ι → Space3 → ℂ)
    {d : ι → Space3 → ℂ} (hd : ∀ n, Integrable (d n)) {p : ι → Function3}
    (he : ∀ n x, radialAngularInverse (d n) x = (p n x : ℂ))
    (h : ∀ x k w,
      flightFrameEntrySum i j a (fun n => p n (U x)) (U k) ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec (flightFrameEntrySum i j a (fun n => p n x) k w)) :
    ∀ᵐ η ∂volume, ∀ k w,
      flightFrameEntrySum i j a (fun n => d n (U η)) (U k) ((componentRotation U).mulVec w) =
        (componentRotation U).mulVec (flightFrameEntrySum i j a (fun n => d n η) k w) := by
  let V (k : Space3) (w : Fibre) (n : ι) : Fibre :=
    Pi.single (i n) (conj (a n (-k)) * w (j n))
  let A := (componentRotation U).mulVecLin
  have hsum (b : ι → ℂ) (k : Space3) (w : Fibre) :
      flightFrameEntrySum i j a b k w = ∑ n, b n • V k w n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [V]
    rw [mul_assoc,← smul_eq_mul,Pi.single_smul']
  have hl (b : ι → ℂ) (k : Space3) (w : Fibre) (r : Component) :
      flightFrameEntrySum i j a b k w r = ∑ n, b n * V k w n r := by
    rw [hsum,Finset.sum_apply]
    rfl
  have hr (b : ι → ℂ) (k : Space3) (w : Fibre) (r : Component) :
      (componentRotation U).mulVec (flightFrameEntrySum i j a b k w) r =
        ∑ n, b n * A (V k w n) r := by
    change A (flightFrameEntrySum i j a b k w) r = _
    simp only [hsum,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  filter_upwards [flight_frame_rotation_spectra U hd] with η hη k w
  funext r
  rw [hl,hr]
  apply hη
  intro x
  simp only [he]
  exact (hl _ _ _ _).symm.trans ((congrFun (h x k w) r).trans (hr _ _ _ _))

end QG.Scalar.Fields
