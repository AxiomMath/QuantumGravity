import QG.Scalar.Laboratory.Newton.Flow.NewtonRowTranslation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum
import QG.Scalar.Fields.Newton.Readings.NewtonReadings

/-! Spatial invariance of the full signed dyad at finite scale. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (X_translate)
open private amplitude_translate pairAmp_translate_self translate_cis_norm
  from QG.Scalar.Geometry.Dirichlet.PositionOrbit
open private physical_edge_translate from QG.Scalar.Laboratory.Newton.Flow.NewtonRowTranslation
open private window_weight_pair from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem signed_reading_translate (v : Space3) (f : Amp) (L r : ℝ)
    (w : Space3 → ℝ) :
    newtonReading (DS.translate v f) L r w = newtonReading f L r w := by
  simp only [newtonReading, window_weight_pair, ScalarModel.sq, DS.translate,
    Pi.smul_apply, smul_eq_mul, norm_mul, translate_cis_norm, one_mul]

/-- The full signed row is invariant under spatial translation at every index
with stage width at least one. -/
theorem broad_signed_translate {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (v : Space3) {L : ℝ} (hL : 0 < L) (i : ℕ)
    (hWidth : 1 ≤ ℓ (d.windows.stage (scale i))) {f : Amp}
    (hy : X 2 (toEnergy c f)) (hf : Amplitude f) :
    newtonSignedValue d P (DS.translate v f) L i = newtonSignedValue d P f L i := by
  by_cases hi : m ≤ i
  · let j := d.windows.stage (scale i)
    have hj : P.first ≤ j := (P.onset i hi).choose
    have hr : 0 < scale i := by unfold scale; positivity
    have hEnergy : toEnergy c (DS.translate v f) = DS.translate v (toEnergy c f) := by
      funext k p
      simp only [toEnergy, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul,
        smul_eq_mul, mul_left_comm]
    have hy' : X 2 (toEnergy c (DS.translate v f)) := hEnergy ▸ X_translate hy v
    have hPoint : trialStrongPoint hy' = trialStrongPoint (X_translate hy v) :=
      Subtype.ext (congrArg (coordinates 2) hEnergy)
    have hNorm : normAmp (toEnergy c (DS.translate v f)) = normAmp (toEnergy c f) := by
      rw [hEnergy]
      unfold normAmp
      rw [pairAmp_translate_self]
    have hWick : newtonDyadWick d a (fun n => b n) ℓ (DS.translate v f) L i =
        newtonDyadWick d a (fun n => b n) ℓ f L i := by
      unfold newtonDyadWick
      have hShell {g : Amp} (hg : Amplitude g) (hX : X 2 (toEnergy c g)) :=
        newton_physical_shell c a (P.start.trans hj) (fun n => b n) ℓ
          (P.lower j hj) (P.upper j hj) hWidth hL hr hg hX
      rw [hShell (amplitude_translate hf v) hy', hShell hf hy, hPoint,
        newton_phase_dilation_translate _ hy v, physical_edge_translate,
        newtonPhaseDilation_apply]
    simp only [newtonSignedValue, newtonDyadValue, dite_eq_left hi, newtonGramTerm,
      newtonGramValue, hNorm, newtonActivationValue, newtonGramSoftValue,
      newtonOrderedCenter, signed_reading_translate, hWick]
  · simp only [newtonSignedValue, newtonDyadValue, dite_eq_right hi]

end QG.Scalar.Dynamics.Radiation
