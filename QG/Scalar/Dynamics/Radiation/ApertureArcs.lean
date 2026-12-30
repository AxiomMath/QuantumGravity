import QG.Scalar.Dynamics.Radiation.ApertureData
import QG.Scalar.Dynamics.Radiation.ClosingListApertureValues
import QG.Scalar.Fields.Newton.Evolution.HighSolvedArc
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialArc

/-! The two signed intervals at the installed aperture. These are the
fields of Fields.HighSolvedArc and BroadTrialArc with the Hamiltonian
built from Aperture.Stages. Both arcs use the same signed value. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Dynamics.Radiation.Aperture

open ScalarModel Boson Recognition Scattering Fields QG.Scalar.Laboratory Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private abbrev E := ↥freeSpace

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : Trial S.fit completedSectors bits ℓ C₀)

/-- One and the same interaction is used for every order of the
spatial estimate, for the evolution and for the tangent. -/
def bank {L : ℝ} (hL : 0 < L) (B : Finset ℕ) (p : E) : ℝ :=
  ∑ i ∈ B, trialRow S.design trial.stages hL i p

/-- The extended solution y and its restriction z with frozen outer
dates. The equation is imposed on the entire signed interval, and
the clamped dates carry the continuous weighted labels for the
joint expansion. -/
structure SolvedArc {L : ℝ} (hL : 0 < L) (B : Finset ℕ) (x : Amp)
    (τ : ℝ) (y z : ℝ → Amp) (grad : Amp → Amp) : Prop where
  price : HighPhasePrice {p : E | ‖p‖ ≤ min 1 (newtonPhaseRadius c S.blocks.a)}
    (bank S trial hL B)
  invariant : ∀ b p, bank S trial hL B (newtonTranslate b p) = bank S trial hL B p
  value : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f),
    bank S trial hL B (trialStrongPoint hf) =
      ∑ i ∈ B, signedValue S.design trial.stages f L i
  initial : y 0 = toEnergy c x
  smooth : ∀ s, SmoothEnergy (y s)
  norms : ∀ m, ContinuousOn (fun s => xNorm m (y s)) (Icc (-(τ+1)) (τ+1))
  gradient : ∀ s, SmoothEnergy (grad (y s)) ∧
    newtonPoint (grad (y s)) = newtonPoint (y s) +
      newtonGradient (bank S trial hL B) (newtonPoint (y s))
  solution : solves 2 grad (toEnergy c x) y (τ+1)
  start : z 0 = toEnergy c x
  agree : ∀ s, |s| ≤ τ → z s = y s
  dates : ∀ s, ∃ q, |q| ≤ τ + 1 ∧ z s = y q
  labels : ∀ s, SmoothEnergy (z s) ∧ Amplitude (toAmp c (z s))
  weighted : ∀ s p, Amplitude (weightAmp (labelWeight p) (toAmp c (z s)))
  continuous : Continuous (fun s => ampLp (toAmp c (z s))) ∧
    ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (z s))))
  small : ∀ s, xNorm 2 (z s) < Real.sqrt (c.mass*S.blocks.a)/4
  collar : ∀ s, L*xNorm 0 (z s)^2 ∈ Icc
    (31/32*(L*xNorm 0 (toEnergy c x)^2)) (33/32*(L*xNorm 0 (toEnergy c x)^2))
  conserved : ∀ s, flux (z s) = flux (toEnergy c x) ∧
    xNorm 0 (z s)^2 + (∑ i ∈ B, signedValue S.design trial.stages (toAmp c (z s)) L i) =
      xNorm 0 (toEnergy c x)^2 +
        ∑ i ∈ B, signedValue S.design trial.stages (toAmp c (toEnergy c x)) L i
  equation : ∀ s, |s| ≤ τ → HighArcAt c L z
    (fun f => ∑ i ∈ B, signedValue S.design trial.stages f L i) s
    (newtonSignedLabel c (grad (z s) - z s))

/-- The signed classical arc uses one fixed incident bank. Dates outside
the segment allow the two-sided label derivatives at both endpoints. -/
structure Arc (L b : ℕ → ℝ) (x : ℕ → Amp)
    (B : ℕ → Finset ℕ) (y g : ℕ → ℝ → Amp) (t : ℝ) : Prop where
  entry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n)))
  path : ∀ᶠ n in atTop, ∀ s,
    SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
      L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
        (33/32*(L n*xNorm 0 (toEnergy c (x n))^2))
  continuous : ∀ᶠ n in atTop,
    Continuous (fun s => ampLp (toAmp c (y n s))) ∧
      ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s))))
  initial : ∀ᶠ n in atTop, y n 0 = toEnergy c (x n)
  equation : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighArcAt c (L n) (y n)
    (fun f => ∑ i ∈ B n, signedValue S.design trial.stages f (L n) i) q (g n q)

end QG.Scalar.Dynamics.Radiation.Aperture
