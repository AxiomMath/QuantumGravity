import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialReadSymmetry
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialSoftScale
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialSoftCut
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialSoftProfile
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeTruncation

/-! The difference of the two angular profiles on the first physical shell. -/

noncomputable section

open Filter Set
open scoped Topology Polynomial

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Geometry.Dirichlet (freeSpace freeSpace_realize)
open Canonical.CellRegion (Profiles scale bandScale)

private abbrev E := ↥freeSpace

open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private shell_energy from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

theorem broad_trial_soft_dilation (c : Constants) (F : Profiles) (j : ℕ) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) {f : Amp} (hy : X 2 (toEnergy c f)) :
    broadTrialSoftReads c F j (newtonPhaseDilation (div_pos hl hr) (trialStrongPoint hy)) =
      fun i => newtonReading f l r (newtonActivationLeg c F j r (fun _ => 0) i) := by
  have hZ : X 2 (toEnergy c (newtonShellLabel f l r)) := by
    rw [shell_energy c f hl hr]
    exact (dilatedEnergy_X_of_pos (div_pos hl hr) hy).1
  have hPoint : trialStrongPoint hZ =
      newtonPhaseDilation (div_pos hl hr) (trialStrongPoint hy) := by
    rw [newtonPhaseDilation_apply]
    exact Subtype.ext (congrArg (Canonical.BH.RegularFlow.coordinates 2) (shell_energy c f hl hr))
  funext i
  rw [← hPoint,broad_trial_reads_at c F j hZ,broad_trial_soft_scale c F j hl hr]

variable (c : Constants) (F : Profiles) (a : ℝ) {j : ℕ} (hj : 3 ≤ j)
    {b ℓ : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ) (p : ℝ[X])

/-- The loss in the shell lemma, before multiplying by the damping,
Planck conversion, bias and mass partition. -/
def broadTrialConeSymbol (z : E) : ℝ :=
  let r := broadTrialSoftReads c F j z
  broadTrialMask a r * broadTrialConeLoss (F.epsilon j) r *
    p.eval (newtonPhysicalEdge c a hj hb hbj hℓ z 1).1

theorem broad_trial_cone_cut {k : ℕ} (hk : 2 * bandScale j ^ 16 / c.length < (k:ℝ)) (z : E) :
    broadTrialConeSymbol c F a hj hb hbj hℓ p (newtonCut k z) =
      broadTrialConeSymbol c F a hj hb hbj hℓ p z := by
  have h := broad_trial_reads_cut c F j k (broad_trial_soft_cut c F hj hk) z
  have hEdge : newtonPhysicalEdge c a hj hb hbj hℓ (newtonCut k z) =
      newtonPhysicalEdge c a hj hb hbj hℓ z := by
    obtain ⟨y,hy,he⟩ := freeSpace_realize z.property
    rw [← (Subtype.ext he : trialStrongPoint hy = z),newtonCut_apply]
    exact newton_physical_edge_truncation c a hj hb hbj hℓ hk hy
  simp only [broadTrialConeSymbol,h,hEdge]

theorem broad_trial_cone_differentiable (ha : 0 < a)
    (h : Differentiable ℝ (fun z : E => p.eval (newtonPhysicalEdge c a hj hb hbj hℓ z 1).1)) :
    Differentiable ℝ (broadTrialConeSymbol c F a hj hb hbj hℓ p) := by
  obtain ⟨h₁,h₂⟩ := broad_trial_soft_profile (ε := F.epsilon j) ha
    (contDiff_pi.mp (broad_trial_read_symmetry c F j 1 0).1) (broad_trial_read_pos c F j)
  exact ((h₁.mul h₂).differentiable (by simp)).mul h

end QG.Scalar.Dynamics.Radiation
