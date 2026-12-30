import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonNearGenerator
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedFlow

/-! Read the Hamiltonian derivative on the actual moving list of near
dyads. Each operator row uses its own physical gradient representative. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Scattering
open Canonical.CellRegion (scale)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Geometry.Dirichlet (amplitude_norm_of_X freeSpace_realize x_sub)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ C : ℕ → ℝ} {C₀ : ℝ}
    (trial : ChosenTrial S.fit completedSectors b ℓ C₀)

/-- The signed equation on the original displacement domain, with a
fixed Hamiltonian list and a possibly changing list of incident rows. -/
theorem newton_physical_equation {L lo : ℝ} (hL : 0 < L) {I : Finset ℕ}
    (hI : NewtonDyadList (c.mass*S.blocks.a) lo (c.mass*S.blocks.a/4) L I)
    (pair : ∀ i ∈ I, NewtonKernelPair (newtonPhysicalRow S.design trial.stages hL i))
    {rate : ℕ → ℝ} {K t : ℝ} {f : ℝ → Amp} {g : Amp}
    (hf : Amplitude (f t)) (hy : X 2 (toEnergy c (f t)))
    (he : normAmp (toEnergy c (f t))^2 ∈ Icc lo (c.mass*S.blocks.a/4))
    (hg : X 2 g) (hgrad : newtonPoint g =
      newtonGradient (newtonPhysicalEnergy S.design trial.stages hL I)
        (newtonPoint (toEnergy c (f t))))
    (hd : ∀ v : Amp, v =ᵐ[volume] L • toAmp c (vectorField g) →
      HasDerivAt (fun s => ampLp (weightAmp (labelWeight 1) (L • f s)))
        (ampLp (weightAmp (labelWeight 1) v)) t)
    (rows : let m := normAmp (toEnergy c (f t))^2
      ∀ i : ℕ, L*m/4 ≤ c.mass*S.blocks.a*scale i → c.mass*S.blocks.a*scale i ≤ 4*(L*m) →
        ∀ {w : Amp} (hw : X 2 w),
          trialStrongPoint hw = newtonGradient (newtonPhysicalRow S.design trial.stages hL i)
            (trialStrongPoint hy) →
          NewtonSignedRow c completedSectors (trial.stages.rows S.design i) L
            (K * (1 + |rate (S.design.windows.stage (scale i))|))
            (newtonSignedValue S.design trial.stages (f t) L i) (f t) (newtonSignedLabel c w)) :
    NewtonSignedEquation S.design trial.stages completedSectors rate K L f t := by
  let m := normAmp (toEnergy c (f t))^2
  obtain ⟨J,_,hJ⟩ := newton_energy_near S.design trial.stages trial.bounds (L*m)
  have hJI : J ⊆ I := fun i hi => (hI i).mpr ⟨m,he,(hJ i).mp hi⟩
  let Y i := newtonGradient (newtonPhysicalRow S.design trial.stages hL i) (trialStrongPoint hy)
  choose G hG eq using fun i => freeSpace_realize (Y i).property
  have rep (i : ℕ) : trialStrongPoint (hG i) = Y i := Subtype.ext (eq i)
  have vel := newton_near_generator S.design trial.stages hL hf hy hg hgrad pair hJI hJ
    (G := G) (fun i _ => hG i) (fun i _ => by
      rw [newton_point_eq (hG i),newton_point_eq hy]
      exact rep i)
  refine ⟨J,fun i => newtonSignedLabel c (G i),hJ,hd _ vel,?_⟩
  intro _ i hi
  exact rows i ((hJ i).mp hi).1 ((hJ i).mp hi).2 (hG i) (rep i)

end QG.Scalar.Laboratory
