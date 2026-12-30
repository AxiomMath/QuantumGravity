import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientSum
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelPair
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowSupport
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator
import QG.Canonical.CarrierLabels

/-! The moving near list produces the displacement velocity of the
fixed finite physical Hamiltonian. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (toEnergy_X_two)
open Geometry.Dirichlet (freeSpace)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

private theorem near_generator_of_slope {L : ℝ} (hL : 0 < L) {f g : Amp} {I J : Finset ℕ}
    {D : ℕ → Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f)) (hg : X 2 g)
    (hGrad : newtonPoint g =
      newtonGradient (newtonPhysicalEnergy d P hL I) (newtonPoint (toEnergy c f)))
    (hPair : ∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i))
    (hJI : J ⊆ I)
    (hJ : ∀ i, i ∈ J ↔ L*normAmp (toEnergy c f)^2/4 ≤ c.mass*a*scale i ∧
      c.mass*a*scale i ≤ 4*(L*normAmp (toEnergy c f)^2))
    (hD : ∀ i ∈ J, Amplitude (D i))
    (hSlope : ∀ i ∈ J, ∀ z : Label, let h := amplitude c.hbar z
      trialWeakPhasePair
        (newtonGradient (newtonPhysicalRow d P hL i) (newtonPoint (toEnergy c f)))
        (newtonPoint (toEnergy c h)) = -2 * (pairAmp (D i) h).im) :
    newtonSignedVelocity c f L J D =ᵐ[volume] L • toAmp c (vectorField g) := by
  let p := newtonPoint (toEnergy c f)
  let row := newtonPhysicalRow d P hL
  obtain ⟨hSum, hSumGrad⟩ := newton_gradient_sum fun i hi => hPair i hi p
  have hTotal : HasFDerivAt (newtonPhysicalEnergy d P hL I)
      (trialWeakPhasePair (p + newtonGradient (fun z => ∑ i ∈ I, row i z) p)) p := by
    rw [map_add]
    exact (strongFree_hasFDerivAt p).fun_add hSum
  have he : normAmp (toEnergy c f)^2 = strongFree p := by
    change _ = strongFree (newtonPoint (toEnergy c f))
    rw [newton_point_eq hy, strongFree_weakNorm, weakNorm_physical]
  have hSupport : (∑ i ∈ J, newtonGradient (row i) p) = ∑ i ∈ I, newtonGradient (row i) p := by
    refine Finset.sum_subset hJI fun i _ hiJ => ?_
    apply newton_gradient_eq
    rw [map_zero]
    exact (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq (newton_row_off_near d P hL hJ hiJ he)
  have hRep : newtonPoint g = p + ∑ i ∈ J, newtonGradient (row i) p := by
    change newtonPoint g = newtonGradient (newtonPhysicalEnergy d P hL I) p at hGrad
    rw [hGrad, newton_gradient_eq hTotal, hSumGrad, ← hSupport]
  apply newton_signed_generator c hf hy hg hD
  intro z h
  have hh : X 2 (toEnergy c h) := CarrierLabels.smoothLabels c z 2
  have hFreePair : trialWeakPhasePair p (newtonPoint (toEnergy c h)) =
      2 * (pairAmp (toEnergy c f) (toEnergy c h)).re := by
    change trialWeakPhasePair (newtonPoint (toEnergy c f)) (newtonPoint (toEnergy c h)) = _
    rw [newton_point_eq hy, newton_point_eq hh, trialWeakPhasePair_physical hy hh]
  rw [← trialWeakPhasePair_physical hg hh, ← newton_point_eq hg, ← newton_point_eq hh,
    hRep, map_add, add_apply, map_sum, sum_apply, hFreePair]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => hSlope i hi z)

/-- The signed labels of the near physical gradients generate the
Hamiltonian displacement of the full finite energy almost everywhere. -/
theorem newton_near_generator {L : ℝ} (hL : 0 < L) {f g : Amp} {I J : Finset ℕ}
    (hf : Amplitude f) (hy : X 2 (toEnergy c f)) (hg : X 2 g)
    (hGrad : newtonPoint g =
      newtonGradient (newtonPhysicalEnergy d P hL I) (newtonPoint (toEnergy c f)))
    (hPair : ∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow d P hL i))
    (hJI : J ⊆ I)
    (hJ : ∀ i, i ∈ J ↔ L*normAmp (toEnergy c f)^2/4 ≤ c.mass*a*scale i ∧
      c.mass*a*scale i ≤ 4*(L*normAmp (toEnergy c f)^2))
    {G : ℕ → Amp} (hG : ∀ i ∈ J, X 2 (G i))
    (hRows : ∀ i ∈ J, newtonPoint (G i) =
      newtonGradient (newtonPhysicalRow d P hL i) (newtonPoint (toEnergy c f))) :
    newtonSignedVelocity c f L J (fun i => newtonSignedLabel c (G i)) =ᵐ[volume]
      L • toAmp c (vectorField g) := by
  apply near_generator_of_slope d P hL hf hy hg hGrad hPair hJI hJ
  · intro i hi
    exact amplitude_smul _ (toEnergy_X_two c (hG i hi)).1
  · intro i hi z h
    have hh : X 2 (toEnergy c h) := CarrierLabels.smoothLabels c z 2
    rw [← hRows i hi, newton_point_eq (hG i hi), newton_point_eq hh,
      trialWeakPhasePair_physical (hG i hi) hh, newton_signed_label_pair]

end QG.Scalar.Laboratory
