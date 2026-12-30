import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRawRemoval

/-! Units of the divided physical ladder and its energy cut. -/

noncomputable section
open MeasureTheory Set QG.Recognition
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.CellRegion Canonical.RadialDelay
open private trialOrderedTripleWeight from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveRemoval
open private trialSectorDensity_ae_perm from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount
open private factorial_ratio_desc from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialDividedLadders

/-- Pull both physical cuts back through the same Fock dilation. -/
theorem trialPhysicalTaylorWick_pulledCap {c : Constants} (x : Realized c)
    {a r : ℝ} (hr : 0 < r) (T : Op x.H) :
    let U := x.F.scaling r
    let P := x.F.energy.P (Iic (c.mass * (4*a*r)))
    let Q := x.F.energy.P (Iic (c.mass * (4*a*r^2)))
    P * carry U T * P = carry U (Q * T * Q) := by
  intro U P Q
  have h (v : x.H.E) : Q (U.symm v) = U.symm (P v) := by
    simpa only [U, P, Q, show r * (c.mass * (4*a*r)) = c.mass * (4*a*r^2) by ring]
      using trialFockScaling_energy x hr (c.mass * (4*a*r)) v
  ext v : 1
  apply U.symm.injective
  simp only [mul_apply_eq_comp, carryApply, LinearIsometryEquiv.symm_apply_apply]
  rw [← h, ← h, LinearIsometryEquiv.symm_apply_apply]

/-- For three incoming and three outgoing legs the divided ladder
coefficient is exactly the falling factorial divided by the sixth power
of the dilation scale. -/
theorem trialDividedLadderFactor_three (r : ℝ) (s : ℕ) :
    trialDividedLadderFactor r 3 3 s = ((s+3).descFactorial 3 : ℝ) / r^6 := by
  have hf : (0 : ℝ) ≤ (s+3).factorial := Nat.cast_nonneg _
  unfold trialDividedLadderFactor
  rw [← pow_two, Real.sqrt_sq hf, ← div_div, factorial_ratio_desc]

/-- The squared removal weights of the existing Taylor columns use
physical energies. After pulling back the cap and dividing by the six
ladder powers their budget is the cube of the physical shell cap. -/
theorem trialRawDividedPhysicalRemoval {c : Constants} (x : Realized c)
    {a r : ℝ} (hr : 0 < r) {n : ℕ} (u : x.H.E) (s : Fin 3 ↪ Fin n) :
    let e := fun k => c.hbar * ‖k‖ / r^2
    let v := x.F.energy.P (Iic (c.mass*(4*a*r^2))) u
    let ρ := trialSectorDensity (x.F.wave n v)
    (n.descFactorial 3 : ℝ≥0∞) *
        (∫⁻ k, ENNReal.ofReal (trialOrderedTripleWeight e (fun _ => 1) s k) * ρ k) ≤
      ENNReal.ofReal ((4*c.mass*a)^3) * ∫⁻ k, ρ k := by
  intro e v ρ
  have he : Measurable e := by dsimp [e]; fun_prop
  have hρ : AEMeasurable ρ volume :=
    Finset.aemeasurable_fun_sum _ fun i _ => ((x.F.valid n v).1 i).aestronglyMeasurable.enorm.pow_const 2
  have hCap : ∀ᵐ k ∂volume, ρ k ≠ 0 → (∑ i, e (k i)) ≤ 4*c.mass*a := by
    have hw := fock_energy_bounded_wave x.F (indBB (s := Iic (c.mass*(4*a*r^2))) measurableSet_Iic) n u
    rw [boundedInd _ measurableSet_Iic] at hw
    filter_upwards [hw] with k hk hne
    change x.F.wave n v k = _ at hk
    have he' : (freeTotal c.hbar k).1 ∈ Iic (c.mass*(4*a*r^2)) := by
      by_contra h
      exact hne (by simp [ρ, trialSectorDensity, hk, ind, h])
    change (freeTotal c.hbar k).1 ≤ c.mass*(4*a*r^2) at he'
    simp only [e, ← Finset.sum_div, ← freeTotal_time]
    exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr <| by
      convert he' using 1
      ring
  simpa only [one_mul] using trialOrderedReserveRemoval_lintegral_le e (fun _ => 1)
    he measurable_const
    (fun k => div_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) (sq_nonneg _))
    (fun _ => ⟨zero_le_one, le_rfl⟩) zero_le_one
    hρ (trialSectorDensity_ae_perm (x.F.valid n v)) hCap s

/-- The Planck-unit energy per divided leg is the literal physical leg
divided by the same mass unit. -/
theorem trialPhysicalDividedLeg_units (c : Constants) (r : ℝ) (k : Space3) :
    c.hbar * ‖k‖ / r^2 = c.mass * (legEnergy c k / r^2) := by
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  rw [legEnergy, ← mul_div_assoc, ← mul_div_assoc, mul_comm c.mass, mul_div_cancel_right₀ _ hm.ne']

end QG.Scalar.Scattering
