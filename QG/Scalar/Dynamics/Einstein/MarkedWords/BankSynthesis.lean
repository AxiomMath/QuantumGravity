import QG.Scalar.Dynamics.Einstein.MarkedWords.BankHead
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedMoment
import QG.Scalar.Dynamics.Einstein.Response.ResponseActiveAdmittedMiddle
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

/-! The admitted and unused depth-zero source terms have a common
dyadic budget. Nested spectral cutoffs suffice for both output graphs. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Witness Boson Recognition QG.Spectral
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Integration.RegisteredEmission (PhysicalTuples AllDepths)
open private radial from QG.Scalar.Integration.Emission.RegisteredEmissionGrowth
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private clipSpectrum clipSpectrum_nonnegative clipMomentGraph_iff
  from QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentWickKernel

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C₀ K : ℝ}

private theorem marked_energy_cut {x : Realized c} {S : PhysicalSources x}
    {E : FactorInputs S} (Y : QG.Scalar.Microscopic.OpeningOccupiedRestrictions.AdmittedEnclosure E)
    (hK : 17 ≤ K) (hDepths : AllDepths C₀ K N)
    (hTuples : PhysicalTuples x C₀ N Y.generators)
    (j : ℕ) (u : x.H.E) (side : Bool) :
    let v := E.source.level 0 (j, side) u
    x.F.energy.P (Iic (c.mass * K * r j ^ (46/15 : ℝ))) v = v := by
  have hm : 0 < c.mass := mass_pos
  have hr := r_one_le j
  have hk : 0 ≤ K := by linarith
  cases side
  · simp only [E.defectLevel]
    refine QG.Scalar.Integration.CutGrowth.widen measurableSet_Icc measurableSet_Iic
      (fun _ h => h.2.trans ?_) (radial S false j 0 u)
    rw [mul_comm 17 c.mass]
    have hPower : r j ≤ r j ^ (46/15 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr
        (by norm_num : (1 : ℝ) ≤ 46/15)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hK hm.le) hPower
      (zero_le_one.trans hr) (by positivity)
  · refine QG.Scalar.Integration.CutGrowth.widen measurableSet_Icc measurableSet_Iic
      (fun _ h => h.2.trans ?_) (hDepths Y hTuples 0 j u)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
      (by norm_num : (5/3 : ℝ) ≤ 46/15)) (by positivity)

private theorem capped_marked_sum {H : Hilbert} {q σ D R : ℝ}
    (F : Spectrum H) (hF : F.nonnegative) (hq : 0 ≤ q) (hσ : 0 ≤ σ)
    (he : σ * q = 23/15) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (v : ℕ → H.E) (hV : ∀ j, F.P (Iic (D * r j ^ σ)) (v j) = v j)
    (budget : ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖v j‖)^2 ≤ R^2) :
    ∃ u, HasSum v u ∧ F.graphBound q u (2 * (1 + D)^q * R) := by
  have hSquare := summable_of_sum_le (fun j => sq_nonneg (r j ^ (23/15 : ℝ) * ‖v j‖)) budget
  obtain ⟨u, hu, y, hy, hyn⟩ := response_capped_power_series F hF hσ hq (by rw [he]; norm_num)
    hD v hV (by rwa [he])
  have hPrice := Real.sqrt_le_sqrt
    (Real.tsum_le_of_sum_le (fun j => sq_nonneg (r j ^ (23/15 : ℝ) * ‖v j‖)) budget)
  rw [Real.sqrt_sq hR] at hPrice
  rw [he] at hyn
  exact ⟨u, hu, y, hy, hyn.trans (mul_le_mul_of_nonneg_left hPrice (by positivity))⟩

/-- The threshold precedes the choice of marked opening. In each dyad
both sides are read with the same spectral cutoff before summation. -/
theorem eventually_response_bank_series (c : Constants) (C₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {S : PhysicalSources (elementaryInputs c).witness} {E : FactorInputs S}
      (Y : QG.Scalar.Microscopic.OpeningOccupiedRestrictions.AdmittedEnclosure E),
      PhysicalTuples (elementaryInputs c).witness C₀ N Y.generators → ResponseBankSeries E := by
  obtain ⟨K, hK, hDepths⟩ := QG.Scalar.Integration.RegisteredEmission.eventually_admitted_band C₀
  filter_upwards [response_marked_moment_cut c C₀, hDepths] with N moment depths
  intro S E Y tuples
  obtain ⟨D, hD, hClip⟩ := moment Y tuples
  have hm : 0 < c.mass := mass_pos
  have hK₀ : 0 ≤ K := by linarith
  let F := (completedSectors.fock c.hbar).energy
  let G := clipSpectrum completedSectors
  have hF : F.nonnegative := (elementaryBoundary c).free.positive
  refine ⟨2 * (1 + c.mass*K)^(1/2 : ℝ) + 2 * (1 + D)^(1 : ℝ), by positivity, ?_⟩
  intro v R hR hParts budget
  have fixed (P : Op completedHilbert) (j : ℕ)
      (h : ∀ side, P (E.source.level 0 (j, side) (v j)) = E.source.level 0 (j, side) (v j)) :
      P (v j) = v j := by
    exact (congrArg P (hParts j).symm).trans ((map_add P _ _).trans
      ((congrArg₂ (· + ·) (h true) (h false)).trans (hParts j)))
  obtain ⟨u, hu, z, hz, hn⟩ := capped_marked_sum F hF
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 46/15) (by norm_num)
    (mul_nonneg hm.le hK₀) hR v
    (fun j => fixed _ j (marked_energy_cut Y hK depths tuples j (v j))) budget
  obtain ⟨w, hw, y, hy, hp⟩ := capped_marked_sum G (clipSpectrum_nonnegative completedSectors)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 23/15) (by norm_num)
    hD hR v (fun j => fixed _ j (hClip j (v j))) budget
  rw [hw.unique hu] at hy
  refine ⟨u, hu, z, y, hz, (clipMomentGraph_iff _ _ _).mpr hy, ?_⟩
  rw [add_mul]
  exact add_le_add hn hp

end QG.Scalar.Fields
