import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationEinstein
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationSchedule
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationTailStart

/-! The ordered calibration on the elementary boundary, fixed before the
two cut plans. Each Stone spectrum is chosen once for all tests and dates. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical RadialDelay Boson
open RadialRegistration

structure Calibration (c : Constants) (W : Windows) (start D : ℝ)
    (first : ℕ) (F : Table c) where
  late : ∀ d ≥ first, Late c W d
  cost : ∀ d ≥ first, price F (W.stage (2^d)) ≤ (2 : ℝ)^d
  colour : ∀ i : ℕ, Colour (dyad (base c) W start D first F) i

namespace Calibration

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    (P : Calibration c W start D first F)

def build (c : Constants) (W : Windows) (start D : ℝ) (first : ℕ) (F : Table c)
    (hl : ∀ d ≥ first, Late c W d)
    (hc : ∀ d ≥ first, price F (W.stage (2^d)) ≤ (2 : ℝ)^d) :
    Calibration c W start D first F :=
  ⟨hl, hc, fun i => Classical.choice
    (exists_colour (dyad_row (base c) W start D first F hl) i)⟩

include P in
theorem row (d : ℕ) : Row (base c) d (dyad (base c) W start D first F d) :=
  dyad_row (base c) W start D first F P.late d

theorem generator (i : ℕ) (b : ℝ) (hb : 0 ≤ b) (v : completedHilbert.E)
    (hv : boundedEnergy (base c) b v) :
    ∃ w, Graph (P.colour i).spectrum.operator v w ∧ ‖w‖ ≤ 4096 * (1 + b)^16 * ‖v‖ :=
  dyad_generator (base c) W start D first F (P.colour i) P.cost P.late b hb v hv

def particle : Witness.FactorMap (elementaryBoundary c) :=
  factor P.row
    (dyad_protected (base c) W start D first F P.late (protected_vacuum (base c) W start))
    (P.colour 0) (P.colour 1)

theorem particle_eq : P.particle.map =
    ((P.colour 0).run c.hbar⁻¹).trans ((P.colour 1).run c.hbar⁻¹) := rfl

theorem fixed {v : completedHilbert.E} (hv : Protected (base c) W start v) :
    P.particle.map v = v ∧ P.particle.map.symm v = v := by
  have h : P.particle.map v = v :=
    product_fixed P.row (P.colour 0) (P.colour 1)
      (dyad_protected (base c) W start D first F P.late hv)
  exact ⟨h, P.particle.map.symm_apply_eq.mpr h.symm⟩

theorem powers :
    DS.jointPowers (base c).F P.particle.map ∧ DS.jointPowers (base c).F P.particle.map.symm :=
  (product_graphs P.row (P.colour 0) (P.colour 1)).2.2

theorem defect : CellFrame.decaysOnFree (base c)
    (unitaryOp (H := (base c).H) P.particle.map - 1) :=
  product_decay (P.colour 0) (P.colour 1)

theorem precompact {ι : Type*} (Y : ι → Windows)
    (P : ∀ a, Calibration c (Y a) start D first F)
    (hh : ∀ a b, (Y a).high = (Y b).high)
    (hf : ∀ a b, (Y a).fastStart = (Y b).fastStart)
    (hs : ∀ a, ∀ r ≥ (2 : ℝ)^first, ((Y a).stage r : ℝ) ≤ 1 + Real.log (1+r)) :
    AnnularFrame.PrecompactUnitaryFamily
      (range (fun a => (P a).particle.map) ∪ range (fun a => (P a).particle.map.symm)) :=
  dyad_precompact (base c) Y start D first F (fun a => (P a).late) hh hf
    (finite_stages Y first hs) (fun a => (P a).colour 0) (fun a => (P a).colour 1)

end Calibration

end QG.Scalar.Scattering.ParticleCalibration
