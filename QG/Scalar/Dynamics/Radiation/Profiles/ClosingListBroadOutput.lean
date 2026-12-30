import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy

/-! The lab cap and exclusion bounds for inputs with polynomial norm cost. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Boson QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false

theorem BroadInputs.output {c : Constants} {L R D : ℕ → ℝ} {y : ℕ → Amp} {W : Windows}
    {v : ℕ → completedHilbert.E} (m : ℕ) (hL : Tendsto L atTop atTop)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W L y)
    (h : BroadInputs (base c) L R (fun n => L n^m*D n) v) (Ec : ℝ) :
    ∀ᶠ n in atTop,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let B := L n^(201/200 : ℝ)
      let d := L n^(-120 : ℝ)*D n
      (∃ z : completedHilbert.E, boundedEnergy (base c) B z ∧ ‖U (v n)-z‖ ≤ d) ∧
      ∀ {J : ℝ} (P : Op completedHilbert), NewtonColourMask c P →
        (∀ r v, ∀ᵐ k ∂volume, completedSectors.wave r (P v) k =
          ((newtonColourExclusion c W Ec J).value r k : ℂ) • completedSectors.wave r v k) →
        ‖P (U (v n))-U (v n)‖ ≤ d := by
  have hp : 0 < (m : ℝ)+120 := by positivity
  filter_upwards [hL.eventually_ge_atTop 1,
    h.cut completedSectors rfl hL hy.centre ((m : ℝ)+120) hp,
    h.carrier hL hy hI Ec hp] with n hLn hCut hCarrier
  intro U B d
  have hL₀ : 0 < L n := zero_lt_one.trans_le hLn
  have hRate : L n^(-((m : ℝ)+120))*(L n^m*D n) = d := by
    dsimp only [d]
    rw [← mul_assoc, ← Real.rpow_natCast (L n) m, ← Real.rpow_add hL₀,
      show -((m : ℝ)+120)+(m : ℝ) = -120 by ring]
  obtain ⟨z, hz, _, _, hEnergy⟩ := hCut
  refine ⟨⟨z, hEnergy, hRate ▸ hz⟩, ?_⟩
  intro J P hP wave
  rw [← hRate]
  exact hCarrier P hP wave

end QG.Scalar.Dynamics.Radiation
