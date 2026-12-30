import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCompressedSupport
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationBandedPower
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationHomogeneousFlow

/-! Uniform integer free-energy graph propagation of the actual registered
Einstein colour groups. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Scattering.RadialRegistration (base)

/-- Both signed Einstein colours on the actual registered window preserve
every positive integer homogeneous energy graph, uniformly over all colour
prefixes and auxiliary free-energy cutoffs. The threshold is a single
stage cost selected before the common window choice. -/
theorem einsteinColour_registered_homogeneous (c : Constants) :
    ∃ C : ℝ → ℝ, (∀ cap, 0 ≤ cap → 0 ≤ C cap) ∧
      ∀ (L : ℕ → ℝ) (hL : ∀ j, 0 < L j),
        ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
          ∀ (cap : ℝ), 0 ≤ cap → ∀ {W : Windows} {start : ℝ} {first : ℕ}
            (I : QG.Scalar.Integration.ScheduleInputs) (cost : ℕ → ℝ),
            WindowTests I (einsteinEnergyStageCost c r₀ cost) W first →
            ∀ (P : Calibration c W start cap first (einsteinTable c L hL))
              (i : ℕ) {p : ℕ}, 0 < p → ∀ (t : ℝ) {v w : (base c).H.E},
              let D := (base c).F.energy.mult (fun e => ((e^p : ℝ) : ℂ))
              Graph D v w → ∃ z, Graph D ((P.colour i).run t v) z ∧
                ‖z‖ ≤ Real.exp ((9 * C cap * 4^p) * |t|) * ‖w‖ := by
  obtain ⟨C, hC, h⟩ := einsteinGenerator_registeredForms c
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨r₀, hr₀, hReg⟩ := h L hL
  refine ⟨r₀, hr₀, fun cap hcap W start first I cost hW P i p hp t v w hw => ?_⟩
  let x := base c
  obtain ⟨hDiag, _, _⟩ := hReg cap hcap x W start first I cost hW P.late
  refine P.einsteinColour_homogeneousEnergyPower i hp
    (C := 9 * C cap * 4^p) (fun N m u => ?_) t hw
  intro x' E Q D A
  obtain ⟨hSelf, hFloor, hSep, hPrice⟩ := einsteinGenerator_registeredCompressed
    x W start cap first i m N L hL P.late (fun d hd => (einsteinEnergyStageCost_paid hW hd).2.2)
    (hC cap hcap) (hDiag i m N)
  exact responseCalibration_banded_integer_relative E N A hSelf hFloor
    (fun {U V} => hSep U V) (hC cap hcap) hPrice p u

end QG.Scalar.Scattering.ParticleCalibration
