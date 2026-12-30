import QG.Scalar.Laboratory.NewtonTimeParity
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

/-! The trial momentum pulse has zero free flux, and the flux is stable under
the amplitude convergence of the moving-centre comparison. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open QG.ScalarModel
open QG.Scalar.Geometry (energyData_smul)
open private mate_energy_momentum from QG.Scalar.Laboratory.NewtonTimeParity
open private endpoint_energy_charge_tendsto from QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

theorem trialPlanckFlux_even {y : Amp} (heven : ∀ k, ScalarModel.sq y (-k) = ScalarModel.sq y k) :
    flux y = 0 := by
  let f (k : Space3) : Space3 := (ScalarModel.sq y k / ‖k‖) • k
  have hodd : (fun k => f (-k)) = fun k => -f k := by
    funext k
    simp only [f, heven, norm_neg, smul_neg]
  have h := integral_neg_eq_self f volume
  rw [hodd, integral_neg] at h
  change (∫ k, f k) = 0
  ext j
  have hj := congrArg (fun v : Space3 => v j) h
  simp only [PiLp.neg_apply] at hj
  simpa only [PiLp.zero_apply] using neg_eq_self.mp hj

/-- Reversal leaves the intensity of a pure momentum pulse even, so its
vector flux integrates to zero. -/
theorem trialPlanckFlux_momentum (c : Constants) (p : Test) (a : ℝ) :
    flux (energyData c (a • momentumPulse p)) = 0 := by
  let y := energyData c (a • momentumPulse p)
  have heven (k : Space3) : ScalarModel.sq y (-k) = ScalarModel.sq y k := by
    calc
      ScalarModel.sq y (-k) = ScalarModel.sq (realMate y) k := by
        simp [ScalarModel.sq, realMate]
      _ = ScalarModel.sq y k := by
        dsimp only [y]
        rw [mate_energy_momentum]
        simp [energyData_smul, neg_smul, ScalarModel.sq]
  exact trialPlanckFlux_even heven

/-- The flux component of the energy charge is continuous under convergence
in the amplitude Hilbert norm. -/
theorem trialPlanckFlux_tendsto {u : ℕ → Amp} {y : Amp} (hu : ∀ n, Amplitude (u n))
    (hy : Amplitude y) (h : Tendsto (fun n => normAmp (u n - y)) atTop (𝓝 0)) :
    Tendsto (fun n => flux (u n)) atTop (𝓝 (flux y)) := by
  have hCharge : Tendsto (fun n => ((normAmp (u n)) ^ 2, flux (u n))) atTop
      (𝓝 ((normAmp y) ^ 2, flux y)) := endpoint_energy_charge_tendsto hu hy h
  exact (continuous_snd.tendsto _).comp hCharge

end QG.Scalar.Scattering
