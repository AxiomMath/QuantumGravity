import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveCut

/-! The cap pays the three removed legs before any reserve multiplier
acts on the localized output. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.CellRegion Canonical.RadialDelay
open private trialReserveCut_energy_sum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveCut
open private trialOrderedTripleWeight from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveRemoval
open private trialSectorDensity_ae_perm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

/-- The exact falling-factorial coefficient of a fixed ordered triple
on a physical energy-cut column is paid by the cube of the energy cap
in Planck units. The output reserve is paid separately after localization. -/
theorem trialRawCappedRemoval {c : Constants} (x : Realized c)
    {a r : ℝ} (hr : 0 < r)
    {n : ℕ} (u : x.H.E) (s : Fin 3 ↪ Fin n) :
    let e := fun k => legEnergy c k / r
    let v := x.F.energy.P (Iic (c.mass*(4*a*r))) u
    let ρ := trialSectorDensity (x.F.wave n v)
    (n.descFactorial 3 : ℝ≥0∞) *
        (∫⁻ k, ENNReal.ofReal (trialOrderedTripleWeight e (fun _ => 1) s k) * ρ k) ≤
      ENNReal.ofReal ((4*a)^3) * ∫⁻ k, ρ k := by
  intro e v ρ
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have he : Measurable e := (legEnergy_measurable c).div_const _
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
  have h := trialOrderedReserveRemoval_lintegral_le e (fun _ => 1) he measurable_const
    (fun k => div_nonneg (div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) hm.le) hr.le)
    (fun _ => ⟨zero_le_one, le_rfl⟩) zero_le_one
    hρ (trialSectorDensity_ae_perm (x.F.valid n v)) hCap s
  simpa only [one_mul, mul_one] using h

end QG.Scalar.Scattering
