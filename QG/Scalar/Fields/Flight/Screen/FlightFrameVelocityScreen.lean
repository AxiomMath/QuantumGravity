import QG.Scalar.Fields.Peierls.WaitRestoredTensorSlots
import QG.Scalar.Fields.Peierls.WaitAngularFourierJets
import QG.Scalar.Geometry.Flow.TangentLaws

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

open scoped InnerProductSpace
open QG.Scalar.Geometry.Dirichlet

open QG.Canonical.BH.RegularFlow in
open private velocity_slotFourier amplitude_of_smoothEnergy from QG.Scalar.Fields.Peierls.WaitRestoredTensorSlots in
open private momentumSpectrum_screen from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm in
open private velocity_jet from QG.Scalar.Geometry.Dirichlet.StationaryRateJets in
theorem flight_frame_velocity_screen :
    ∃ C ≥ (1:ℝ), ∀ {y : Amp}, SmoothEnergy y →
    ∃ (u : Component → PhysicalL2) (w : Component → Axis → PhysicalL2),
      (∀ᵐ k ∂volume, Screen k (fun i => angularFourierL2 (u i) k)) ∧
      ∀ i, (⇑(u i) =ᵐ[volume] velocity y i) ∧ ‖u i‖ ≤ C * xNorm 2 y ∧
        ∀ j, (⇑(w i j) =ᵐ[volume] partialD (velocity y i) j) ∧ ‖w i j‖ ≤ C * xNorm 2 y ∧
          (⇑(angularFourierL2 (w i j)) =ᵐ[volume] derivWeight j (angularFourierL2 (u i))) := by
  let R : Component × Option Axis → Phase →L[ℝ] PhysicalL2
    | (i, none) => rateDerivativeL2 [] (by simp) ∘L velocityInput i
    | (i, some j) => rateDerivativeL2 [j] (by simp) ∘L velocityInput i
  let C : ℝ := max 1 (∑ s, ‖R s‖)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro y hy
  let u (i : Component) := R (i, none) (coordinates 2 y)
  let w (i : Component) (j : Axis) := R (i, some j) (coordinates 2 y)
  have hBound (s : Component × Option Axis) : ‖R s (coordinates 2 y)‖ ≤ C * xNorm 2 y := by
    have hR : ‖R s‖ ≤ ∑ r, ‖R r‖ :=
      Finset.single_le_sum (fun r _ => norm_nonneg (R r)) (Finset.mem_univ s)
    calc
      _ ≤ ‖R s‖ * ‖coordinates 2 y‖ := (R s).le_opNorm _
      _ ≤ ‖R s‖ * xNorm 2 y :=
        mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm (hy 2)) (norm_nonneg _)
      _ ≤ C * xNorm 2 y :=
        mul_le_mul_of_nonneg_right (hR.trans (le_max_right _ _)) (xNorm_nonneg 2 y)
  have hU (i : Component) : ⇑(u i) =ᵐ[volume] velocity y i :=
    velocityInput_ae i [] (by simp) hy
  have hW (i : Component) (j : Axis) : ⇑(w i j) =ᵐ[volume] partialD (velocity y i) j :=
    velocityInput_ae i [j] (by simp) hy
  let jets (i : Component) := (velocity_jet hy i 1).1
  have huEq (i : Component) : u i = (jets i).value.toLp (velocity y i) :=
    Lp.ext ((hU i).trans (jets i).value.coeFn_toLp.symm)
  have hSpectrum (i : Component) : ⇑(angularFourierL2 (u i)) =ᵐ[volume]
      fun k => boundaryMomentumSpectrum y k i := by
    rw [huEq i]
    exact velocity_slotFourier hy i
  refine ⟨u, w, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hSpectrum, momentumSpectrum_screen (amplitude_of_smoothEnergy hy)]
      with k hk hScreen
    have he : (fun i => angularFourierL2 (u i) k) = boundaryMomentumSpectrum y k := funext hk
    rw [he]
    exact hScreen
  · intro i
    refine ⟨hU i, hBound (i, none), fun j => ⟨hW i j, hBound (i, some j), ?_⟩⟩
    have hwEq : w i j = ((jets i).diff j).value.toLp (partialD (velocity y i) j) :=
      Lp.ext ((hW i j).trans ((jets i).diff j).value.coeFn_toLp.symm)
    rw [hwEq, huEq i]
    unfold derivWeight
    simpa only [mul_comm Complex.I] using angularFourierL2_partialD (jets i) j

end QG.Scalar.Fields
