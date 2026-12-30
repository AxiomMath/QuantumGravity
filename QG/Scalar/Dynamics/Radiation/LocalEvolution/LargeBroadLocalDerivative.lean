import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalScale
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! The physical-time derivative and number domain of a local colour orbit. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private positivePower_of_upper_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

/-- A finite-count input has an order-four number graph after the signed
local flow. Its time derivative is read in the same laboratory frame. -/
theorem broad_local_derivative (F : QG.Scalar.Laboratory.NewtonLocalGroup c)
    {l t : ℝ} (hl : 0 < l) (ht : |t| ≤ 1) (v : EnergyCore)
    (hv : ∃ n, finiteCount (base c) n v.1) :
    let u := broadLocalFlow F l t v.1
    u ∈ ((base c).F.number.power 4).domain ∧
      ∃ v' z : completedHilbert.E, HasDerivAt (fun s => broadLocalFlow F l s v.1) v' t ∧
        Graph F.generator.operator (completedSectors.scaling l u) z ∧
        v' = (Complex.I * ((-1/c.hbar : ℝ) : ℂ)) • (completedSectors.scaling l).symm z := by
  intro u
  let S := completedSectors.scaling l
  let A := (completedSectors.fock c.hbar).number
  let κ : ℝ := -1/c.hbar
  let w := F.flow (κ*t) (S v.1)
  have hTransport : Transported A A S :=
    fun _ hs a => (QG.Scalar.Integration.fock_number_scaling (completedSectors.fock c.hbar) hl hs a).symm
  obtain ⟨n, hn⟩ := hv
  have hnScaled : finiteCount (base c) n (S v.1) := by
    change A.P (Iic (n : ℝ)) (S v.1) = S v.1
    rw [← hTransport _ measurableSet_Iic, show A.P (Iic (n : ℝ)) v.1 = v.1 from hn]
  have hPos : A.nonnegative := wickVertexDyadic_number_nonnegative completedSectors c.hbar
  have hSupport : ∀ᵐ e ∂A.law (S v.1), e ≤ (n : ℝ) := by
    have hLaw := projLaw A (measurableSet_Iic (a := (n : ℝ))) (S v.1)
    rw [show A.P (Iic (n : ℝ)) (S v.1) = S v.1 from hnScaled] at hLaw
    rw [hLaw]
    exact ae_restrict_mem measurableSet_Iic
  obtain ⟨y, hy, _⟩ := positivePower_of_upper_support A hPos
    (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg n) hSupport
  have hTime : |κ*t| ≤ c.hbar⁻¹ := by
    have hκ : |κ| = c.hbar⁻¹ := by simp [κ, abs_div, abs_of_pos c.quantum, one_div]
    rw [abs_mul, hκ]
    exact mul_le_of_le_one_right (inv_nonneg.mpr c.quantum.le) ht
  have hNumber : A.graphBound 8 w (F.K * ‖y‖) := F.number hTime hy
  obtain ⟨_, hDom, _⟩ := (transportBound (transportSymm hTransport) 8 w _).mp hNumber
  refine ⟨powerDomainAnti hPos (by norm_num : (4 : ℝ) ≤ 8) hDom.choose, ?_⟩
  let z := F.flow (κ*t) (F.row n (S v.1))
  obtain ⟨hGraph, hStone⟩ := stoneAlong F.stone (F.step n (S v.1) hnScaled).1 (κ*t)
  have hGraph' : Graph F.generator.operator (S u) z := by
    change Graph F.generator.operator (S (S.symm w)) z
    rwa [S.apply_symm_apply]
  have hRate : HasDerivAt (fun s : ℝ => κ*s) κ t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul κ
  let U := S.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
  have hDer := U.hasFDerivAt.comp_hasDerivAt t (hStone.scomp t hRate)
  refine ⟨(Complex.I * (κ : ℂ)) • S.symm z, z, ?_, hGraph', rfl⟩
  change HasDerivAt (fun s => S.symm (F.flow (κ*s) (S v.1))) (S.symm (κ • (Complex.I • z))) t
    at hDer
  change HasDerivAt (fun s => S.symm (F.flow (κ*s) (S v.1))) _ t
  simpa only [← Complex.coe_smul, smul_smul, map_smul, mul_comm (κ : ℂ) Complex.I] using hDer

end QG.Scalar.Dynamics.Radiation
