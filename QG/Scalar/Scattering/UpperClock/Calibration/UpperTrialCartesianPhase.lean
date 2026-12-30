import QG.Scalar.Scattering.Reserves.ReserveSpatialFibre
import QG.Scalar.Scattering.LateTime.Groups.LogMassOscillation

/-! Free energy and signed phase of an arbitrary Cartesian trial row.
The last two active legs supply the oscillatory pair. -/

noncomputable section
open Set MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Recognition
open Canonical.CellFrame (atSpatial)
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

/-- At fixed physical spatial total the last two legs share the
remaining wave-vector total, after the other active legs are removed. -/
def trialPairTotal (c : Constants) (P : Space3) {n : ℕ} (q : Shell n) :=
  c.hbar⁻¹ • P - ∑ i, q i

theorem trialPairTotal_measurable (c : Constants) (n : ℕ) :
    Measurable (fun z : Space3 × Shell n => trialPairTotal c z.1 z.2) := by
  have hs : Measurable (fun z : Space3 × Shell n => ∑ i, z.2 i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd
  exact ((measurable_const_smul c.hbar⁻¹).comp measurable_fst).sub hs

/-- The physical energy on the spatial fibre is exactly ħ times the
wave-vector lengths of the free legs plus the pair energy. -/
theorem trialCartesianEnergy (c : Constants) (P : Space3) {n : ℕ}
    (q : Shell n) (k : Space3) :
    (freeTotal c.hbar (atSpatial c P (Fin.snoc q k))).1 =
      c.hbar * ((∑ i, ‖q i‖) + (‖k‖ + ‖trialPairTotal c P q - k‖)) := by
  rw [Boson.freeTotal_time, atSpatial_eq_snoc, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.sum_univ_castSucc, trialPairTotal]
  rw [← Finset.mul_sum, sub_add_eq_sub_sub]
  ring

/-- This is the phase used by the Fock free group, in the exact
Cartesian fibre coordinates with arbitrary other incoming legs. -/
theorem trialCartesianForward (c : Constants) (P : Space3) {n : ℕ}
    (q : Shell n) (k : Space3) (t : ℝ) :
    forward c.hbar t (freeTotal c.hbar (atSpatial c P (Fin.snoc q k))).1 =
      cis (-(t * ((∑ i, ‖q i‖) + (‖k‖ + ‖trialPairTotal c P q - k‖)))) := by
  rw [trialCartesianEnergy]
  have h (z : ℝ) : t * (c.hbar * z) / c.hbar = t*z := by
    field_simp [c.quantum.ne']
  simp only [forward, cis, h, Complex.ofReal_neg, mul_neg, neg_mul]

end QG.Scalar.Scattering
