import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterInstalledOrder
import QG.Scalar.Integration.Splitting.RegisteredBoundedDyadic
import QG.Scalar.Integration.Placement.RegisteredOccupiedRegion

/-! Occupied support of bounded exponentials and fixation of the initial energy window. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering
open Canonical.RadialDelay (Windows energy)
open Scattering.RadialRegistration (base)
open BoundedInteraction.Group (exponentialGroup)
open private fitted_energy_eq_body from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFitted
open private exponentialGroup_stone_graph from QG.Scalar.Integration.Splitting.RegisteredBoundedDyadic
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local instance occupiedExponentialsRat {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

/-- The displacement of a bounded occupied exponential is sandwiched by its
occupied projection at every real time. -/
theorem occupiedProjection_sandwich_exp (c : Constants) (W : Windows) (Ec : ℝ)
    (K : Op completedHilbert) (hK : IsSelfAdjoint K)
    (hP : let P := occupiedProjection c W Ec; P * K * P = K) (t : ℝ) :
    let P := occupiedProjection c W Ec
    let U := (exponentialGroup K hK).U t
    ∀ v, U v - v = P (U (P v) - P v) := by
  intro P U v
  have hIdem : P * P = P := (occupiedProjection_project c W Ec).2
  change P * K * P = K at hP
  have hLeft : P * K = K := by
    calc
      P * K = P * (P * K * P) := congrArg (P * ·) hP.symm
      _ = K := by rw [← mul_assoc, ← mul_assoc, hIdem, hP]
  have hRight : K * P = K := by
    calc
      K * P = (P * K * P) * P := congrArg (· * P) hP.symm
      _ = K := by rw [mul_assoc (P * K), hIdem, hP]
  have hComm : Commute P K := hLeft.trans hRight.symm
  have hCommU (w : completedHilbert.E) : P (U w) = U (P w) :=
    DFunLike.congr_fun ((hComm.smul_right Complex.I).smul_right t).exp_right.eq w
  have hKernel : K (v - P v) = 0 := by
    have hKv : K (P v) = K v := DFunLike.congr_fun hRight v
    rw [map_sub, hKv, sub_self]
  obtain ⟨G, hG, hGraph⟩ := exponentialGroup_stone_graph K hK
  have hFix : U (v - P v) = v - P v :=
    (rareReturn_outer_stone_fixes_kernel hG ((hGraph _ _).mpr hKernel) t).1
  have hPv : P (P v) = P v := DFunLike.congr_fun hIdem v
  calc
    U v - v = (U v - U (P v)) - (v - P v) + (U (P v) - P v) := by abel
    _ = U (P v) - P v := by rw [← U.map_sub, hFix, sub_self, zero_add]
    _ = P (U (P v) - P v) := by rw [map_sub, hCommU, hPv]

/-- An occupied displacement fixes every vector in the strict initial energy
window below the carrier floor. -/
theorem occupiedProjection_fixes_initial (c : Constants) (W : Windows) {Ec B : ℝ}
    (hB : B < c.mass * Ec) (U : Unitary completedHilbert completedHilbert)
    (hSandwich : let P := occupiedProjection c W Ec
      ∀ v, U v - v = P (U (P v) - P v)) :
    ∀ v, U ((base c).F.energy.P (Iio B) v) = (base c).F.energy.P (Iio B) v := by
  have hFloor : ∀ u n, ∀ᵐ k ∂volume, ∀ σ,
      (base c).F.wave n (occupiedProjection c W Ec u) k σ ≠ 0 → Ec ≤ Body.energy c k := by
    intro u n
    filter_upwards [occupiedProjection_support c W Ec u n] with k hk σ hσ
    have hE : Ec ≤ energy c k := (hk σ hσ).1
    rwa [fitted_energy_eq_body] at hE
  intro v
  have hv : boundedEnergy (base c) B ((base c).F.energy.P (Iio B) v) :=
    outer_projection_of_subset (base c).F.energy measurableSet_Iio measurableSet_Iic
      Iio_subset_Iic_self v
  exact (rareReturn_outer_occupied_fixes_window (x := base c)
    (occupiedProjection_project c W Ec) U hB hFloor hSandwich hv).1

end QG.Scalar.Integration.RegisteredSplitting
