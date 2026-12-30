import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCompressedForm
import QG.Scalar.Integration.Propagation.RegisteredWindowSelection

/-! Schedule the annular table threshold and the unit-transfer threshold
with the earlier tests of the common registered collision. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

def einsteinEnergyStageCost (c : Constants) (r₀ cost : ℕ → ℝ) (j : ℕ) : ℝ :=
  max (cost j) (max (r₀ j) (7 * c.hbar * width j))

/-- The same window test pays the original prescribed cost, the table's
stagewise gate threshold, and the width needed for energy transfer. -/
theorem einsteinEnergyStageCost_paid {c : Constants} {I : QG.Scalar.Integration.ScheduleInputs}
    {r₀ cost : ℕ → ℝ} {W : Windows} {first d : ℕ}
    (hW : WindowTests I (einsteinEnergyStageCost c r₀ cost) W first)
    (hd : first ≤ d) :
    let j := W.stage ((2 : ℝ)^d)
    cost j ≤ (2 : ℝ)^d ∧ r₀ j ≤ (2 : ℝ)^d ∧
      7 * c.hbar * width j ≤ (2 : ℝ)^d := by
  intro j
  have h := (hW ((2 : ℝ)^d) (pow_le_pow_right₀ (by norm_num) hd)).1
  simpa only [einsteinEnergyStageCost, max_le_iff] using h

/-- Before the common window selection, choose the annular price. On the
resulting registered window the actual finite-colour operators have both
the compressed homogeneous form and the unit-transfer block support. -/
theorem einsteinGenerator_registeredForms (c : Constants) :
    ∃ C : ℝ → ℝ, (∀ cap, 0 ≤ cap → 0 ≤ C cap) ∧
      ∀ (L : ℕ → ℝ) (hL : ∀ j, 0 < L j),
        ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
          ∀ (cap : ℝ), 0 ≤ cap → ∀ (x : Realized c) (W : Windows) (start : ℝ) (first : ℕ)
            (I : QG.Scalar.Integration.ScheduleInputs) (cost : ℕ → ℝ),
            WindowTests I (einsteinEnergyStageCost c r₀ cost) W first →
            (∀ d ≥ first, Late c W d) →
            let E := x.F.energy
            let T := generator (dyad x W start cap first (einsteinTable c L hL))
            (∀ (i m N : ℕ) (u : x.H.E),
              let Q := E.P (Ico 0 (N : ℝ))
              let D := E.bounded (responseCalibrationRowEnergySymbol N)
              let A := Q * T i m * Q
              ‖⟪u, (D * A - A * D) u⟫_ℂ‖ ≤ C cap * (⟪Q u,D (Q u)⟫_ℂ).re) ∧
            (∀ (i m : ℕ) {U V : Set ℝ}, MeasurableSet U → MeasurableSet V →
              (∀ a ∈ U, ∀ b ∈ V, 1 < |b-a|) → ∀ v w : x.H.E,
                ⟪E.P V w, T i m (E.P U v)⟫_ℂ = 0) ∧
            (∀ (i m : ℕ) (v : x.H.E), T i m (E.P (Iic 1) v) = 0) := by
  obtain ⟨C, hC, h⟩ := einsteinGenerator_compressedDiagonal c
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨r₀, hr₀, hForm⟩ := h L hL
  refine ⟨r₀, hr₀, fun cap hcap x W start first I cost hW hLate => ?_⟩
  exact ⟨hForm cap hcap x W start first
      (fun d hd => ⟨hLate d hd, (einsteinEnergyStageCost_paid hW hd).2.1⟩),
    fun i m _ _ hU hV hsep => einsteinGenerator_energy_separated x W start cap first i m
      L hL hLate (fun d hd => (einsteinEnergyStageCost_paid hW hd).2.2) hU hV hsep,
    fun i m => einsteinGenerator_low_energy_zero x W start cap first i m L hL hLate⟩

end QG.Scalar.Scattering.ParticleCalibration
