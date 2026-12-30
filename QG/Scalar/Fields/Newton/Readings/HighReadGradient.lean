import QG.Scalar.Fields.Newton.Readings.HighReadCurve
import QG.Scalar.Fields.Newton.Readings.NewtonReadLine
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadDifferentialAlgebra

/-! The gradient of the first reading layer along an actual centre curve. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local notation "EndJ(" c ")" =>
  Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy (Constants.hbar c) 1))

/-- The actual first reading layer is the Stone line of the weighted
continuous sum of the coordinate directions. -/
theorem HighReadCurve.gradient {c : Constants} {d : ℕ} {L r K : ℝ}
    {w : Fin d → Space3 → ℝ} {hw' : ∀ j, Measurable (newtonPulledWeight L r (w j))}
    {I : Set ℝ} {f : ℝ → Amp} {A : Fin d → EndJ(c)} {U : Fin d → ℝ → EndJ(c)}
    (h : HighReadCurve c L r w hw' I f K A U) {g : (Fin d → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hu : ∀ j, BroadSmoothCurve I
      (fun s => Complex.I • weightAmp (newtonPulledWeight L r (w j)) (f s))) :
    let x := fun s j => newtonReading (f s) L r (w j)
    let F := fun s => newtonReadLayer g (x s) (fun j => U j s) 1
    ∃ p : ℝ → Amp, BroadSmoothCurve I p ∧ ∀ s ∈ I, BroadLine c (p s) (F s) := by
  intro x F
  let u (j : Fin d) (s : ℝ) := Complex.I • weightAmp (newtonPulledWeight L r (w j)) (f s)
  let p (s : ℝ) := newtonReadDirection g (x s) (fun j => u j s)
  have hTerm (j : Fin d) :
      BroadSmoothCurve I (fun s => fderiv ℝ g (x s) (Pi.single j 1) • u j s) := by
    have hCoeff : Continuous (fun y => fderiv ℝ g y (Pi.single j 1)) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hu j).smul (hCoeff.comp_continuousOn h.centre)
  have hSum (J : Finset (Fin d)) :
      BroadSmoothCurve I (fun s => ∑ j ∈ J, fderiv ℝ g (x s) (Pi.single j 1) • u j s) := by
    induction J using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact (BroadDifferential.zero I).curve (fun _ => ⟨0, zero_amplitude⟩) continuousOn_const
    | insert j J hj ih =>
        simpa only [Finset.sum_insert hj] using (hTerm j).add ih
  have hp : BroadSmoothCurve I p := hSum Finset.univ
  refine ⟨p, hp, ?_⟩
  intro s hs
  obtain ⟨Y, hY⟩ := ordinaryStone_exists completedSectors (hp.valid s hs)
  choose X hX hGraph using fun j => (h.line j s hs).action
  exact ⟨hp.valid s hs, hp.weighted s hs, Y, hY,
    newton_read_line completedSectors g (x s) (fun j => u j s) (fun j => U j s) X hX
      hGraph (fun j => (hu j).valid s hs) Y hY⟩

end QG.Scalar.Fields
