import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount
import QG.Scalar.Scattering.SoftLimits.Packets.Profiles

/-! Global and band occupations in the two-colour particle calibration.
The global occupation, multiplied by the physical radius, decreases as
the radius grows at fixed Fock momentum. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Canonical.CellRegion

/-- The global normalizer times the trial radius, in lab momenta. -/
def load (c : Constants) (d : ℕ) {n : ℕ} (k : Shell n) : ℝ :=
  ∑ i, c.hbar * min ‖k i‖ ((2 : ℝ)^d)⁻¹

/-- A schedule-independent enclosure of the active global normalizer. -/
def window (c : Constants) (d n : ℕ) : Set (Shell n) :=
  {k | (2 : ℝ)^d ≤ 2^(Nat.sqrt d) * load c d k ∧
       load c d k ≤ 2^(Nat.sqrt d) * 2^d}

def exterior (f : Space3 → ℝ) (b : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | (∑ i, f (k i)) ≤ b}

theorem exterior_measurable {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ) (n : ℕ) :
    MeasurableSet (exterior f b n) :=
  measurableSet_le (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i))
    measurable_const

theorem exterior_perm (f : Space3 → ℝ) (b : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ σ ∈ exterior f b n ↔ k ∈ exterior f b n := by
  simp only [exterior, mem_ofPred_eq, Function.comp_apply, Equiv.sum_comp σ (fun i => f (k i))]

def exteriorCut {c : Constants} (x : Realized c) {f : Space3 → ℝ} (hf : Measurable f) (b : ℝ) :
    Op x.H :=
  shellSetProjection x (exterior f b) (exterior_measurable hf b) (exterior_perm f b)

def hardEnergy (c : Constants) (z : Space3) : ℝ := if 1 < ‖z‖ then c.hbar * ‖z‖ else 0

def softCount (D : ℕ) (z : Space3) : ℝ :=
  if ‖z‖ < ((2 : ℝ)^D)⁻¹ then 1 else 0

theorem hardEnergy_measurable (c : Constants) : Measurable (hardEnergy c) :=
  (measurable_const.mul measurable_id.norm).ite
    (measurableSet_lt measurable_const measurable_id.norm) measurable_const

theorem softCount_measurable (D : ℕ) : Measurable (softCount D) :=
  measurable_const.ite (measurableSet_lt measurable_id.norm measurable_const) measurable_const

end QG.Scalar.Scattering.ParticleCalibration
