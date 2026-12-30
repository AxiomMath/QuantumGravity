import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveRemoval
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveEnergy
import QG.Scalar.Scattering.UpperClock.Operators.UpperFreeNonatoms
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition

/-! The reserve price on the original capped Fock sectors. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.CellRegion Canonical.RadialDelay
open private event_union from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private trialOrderedTripleWeight from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveRemoval
open private trialSectorDensity_ae_perm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

/-- The strict and closed physical energy caps agree at every positive
energy. In particular this applies to both internal cuts of either copy. -/
theorem trialPhysicalEnergy_cap_eq {c : Constants} (x : Realized c)
    {L : ℝ} (hL : 0 < L) : x.F.energy.P (Iio L) = x.F.energy.P (Iic L) := by
  have hD : Disjoint (Iio L) {L} :=
    disjoint_left.mpr fun t ht hs => by
      change t < L at ht
      rw [mem_singleton_iff.mp hs] at ht
      exact (lt_irrefl L) ht
  have hU : Iio L ∪ {L} = Iic L := by
    ext t
    change (t < L ∨ t = L) ↔ t ≤ L
    exact le_iff_lt_or_eq.symm
  have h := event_union x.F.energy measurableSet_Iio (measurableSet_singleton L) hD
  simpa only [hU, freeEnergy_positive_point_projection c x hL, add_zero] using h

private theorem trialReserveCut_energy_sum {c : Constants} {n : ℕ}
    (r : ℝ) (k : Shell n) :
    (∑ i, legEnergy c (k i) / r) = (freeTotal c.hbar k).1 / (c.mass*r) := by
  rw [freeTotal_time]
  simp only [legEnergy, div_div, Finset.sum_div]

/-- The exact falling-factorial coefficient of a fixed ordered triple
on a physical energy-cut column is paid by the cube of the energy cap
in Planck units, with the extra factor from the reserve. -/
theorem trialCappedReserveRemoval {c : Constants} (x : Realized c) {j : ℕ} (hj : 3 ≤ j)
    {a r b : ℝ} (hr : 0 < r) (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18)
    {n : ℕ} (u : x.H.E) (s : Fin 3 ↪ Fin n) :
    let e := fun k => legEnergy c k / r
    let ν := fun k => trialReserveWeight j b (omega c r k)
    let v := x.F.energy.P (Iic (c.mass*(4*a*r))) u
    let ρ := trialSectorDensity (x.F.wave n v)
    (n.descFactorial 3 : ℝ≥0∞) *
        (∫⁻ k, ENNReal.ofReal (trialOrderedTripleWeight e ν s k) * ρ k) ≤
      ENNReal.ofReal ((4*a)^3 / b) * ∫⁻ k, ρ k := by
  intro e ν v ρ
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have he : Measurable e := (legEnergy_measurable c).div_const _
  have hν : Measurable ν := (trialReserveWeight_measurable j b).comp (by unfold omega; fun_prop)
  have hρ : AEMeasurable ρ volume :=
    Finset.aemeasurable_fun_sum _ fun i _ => ((x.F.valid n v).1 i).aestronglyMeasurable.enorm.pow_const 2
  have hCap : ∀ᵐ k ∂volume, ρ k ≠ 0 → (∑ i, e (k i)) ≤ 4*a := by
    have hw := fock_energy_bounded_wave x.F (indBB (s := Iic (c.mass*(4*a*r))) measurableSet_Iic) n u
    rw [boundedInd _ measurableSet_Iic] at hw
    filter_upwards [hw] with k hk hne
    change x.F.wave n v k = _ at hk
    have he' : (freeTotal c.hbar k).1 ∈ Iic (c.mass*(4*a*r)) := by
      by_contra h
      apply hne
      simp [ρ, trialSectorDensity, hk, ind, h]
    change (freeTotal c.hbar k).1 ≤ c.mass*(4*a*r) at he'
    rw [trialReserveCut_energy_sum r]
    apply (div_le_iff₀ (mul_pos hm hr)).mpr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using he'
  have h := trialOrderedReserveRemoval_lintegral_le e ν he hν
    (fun k => div_nonneg (div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hm.le) hr.le)
    (fun k => trialReserveWeight_bound hj hb hb' (omega c r k)) (inv_nonneg.mpr hb.le)
    hρ (trialSectorDensity_ae_perm (x.F.valid n v)) hCap s
  simpa only [div_eq_mul_inv, mul_comm b⁻¹] using h

end QG.Scalar.Scattering
