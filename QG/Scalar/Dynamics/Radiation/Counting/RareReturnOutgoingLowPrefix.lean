import QG.Scalar.Dynamics.Radiation.Counting.SharpMarkedPrefix
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

/-! Fixed low-energy intervals of the original placement prefix and outer factor. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Scattering QG.Spectral
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

variable {c : Constants} {x : Realized c}

private theorem outgoing_bounded_energy_support {d : ℝ} {v : x.H.E} (hv : boundedEnergy x d v)
    (n : ℕ) : ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 → (freeTotal c.hbar k).1 ≤ d := by
  have h := energy_wave (x := x) (measurableSet_Iic (a := d)) n v
  change x.F.energy.P (Iic d) v = v at hv
  rw [hv] at h
  filter_upwards [h] with k hk hne
  by_contra hAbove
  rw [ite_eq_right (show (freeTotal c.hbar k).1 ∉ Iic d from hAbove)] at hk
  exact hne hk

private theorem outgoing_energy_le_total {n : ℕ} (k : Shell n) (i : Fin n) :
    c.hbar*‖k i‖ ≤ (freeTotal c.hbar k).1 := by
  rw [freeTotal_time]
  exact Finset.single_le_sum (fun j _ => mul_nonneg c.quantum.le (norm_nonneg (k j)))
    (Finset.mem_univ i)

/-- The ultrasoft identity also fixes any strictly smaller constant
ordinary energy cap. Use the same physical envelope at body scale one. -/
theorem rareReturn_outgoing_outer_fixes_low_energy
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (O : Unitary x.H x.H)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) →
      O v = v)
    {d : ℝ} (hd : d < c.mass) (v : x.H.E) (hv : boundedEnergy x d v) : O v = v := by
  apply hOuter (a := 1) le_rfl v
  intro n
  have h := outgoing_bounded_energy_support hv n
  rw [hF] at h
  filter_upwards [h] with k hk hn
  have hTotal := hk hn
  refine ⟨by simpa only [mul_one] using hTotal.trans hd.le, fun i => ?_⟩
  have hLeg := ((outgoing_energy_le_total k i).trans hTotal).trans_lt hd
  rw [← mass_mul_frequency] at hLeg
  have hi : frequency c (k i) < 1 := by
    apply (mul_lt_mul_iff_right₀ (reached_prefix_mass_pos (c := c))).mp
    simpa only [mul_one] using hLeg
  simpa only [one_pow, inv_one] using hi

/-- A bounded energy interval below the square threshold works
simultaneously on all sectors, without a particle-count cutoff. -/
theorem rareReturn_outgoing_square_of_low_energy {r d : ℝ}
    (hd : d < c.mass*r) {v : x.H.E} (hv : boundedEnergy x d v) :
    QG.Scalar.Integration.SquareCap x r v := by
  intro n
  filter_upwards [outgoing_bounded_energy_support hv n] with k hk σ hσ
  have hE := (hk (fun h => hσ (congrFun h σ))).trans_lt hd
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hSum : ∑ i, frequency c (k i) < r := by
    apply (mul_lt_mul_iff_right₀ hMass).mp
    rw [Finset.mul_sum]
    simp only [mass_mul_frequency]
    rwa [freeTotal_time] at hE
  have hPos (i : Fin n) : 0 ≤ frequency c (k i) :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hPos i)).trans_lt
    (pow_lt_pow_left₀ hSum (Finset.sum_nonneg (fun i _ => hPos i)) (by decide))

/-- A common low interval for all five maps of the actual family. -/
theorem rareReturn_outgoing_selected_prefix_low_energy
    (F : FactorFamily (elementaryBoundary c)) {J₀ : ℝ} (hJ : 0 < J₀)
    (hFix : RareReturnPrefixSquareFixation F J₀) :
    ∃ d > (0 : ℝ), let X := (elementaryInputs c).witness
      ∀ v, boundedEnergy X d v →
        F.placement.map (F.binding.map (F.clockRotation.map.symm
          (F.occupied.map (F.emission.map v)))) = v := by
  have hPos := mul_pos (reached_prefix_mass_pos (c := c)) hJ
  exact ⟨_, half_pos hPos, fun v hv => hFix v
    (rareReturn_outgoing_square_of_low_energy (half_lt_self hPos) hv)⟩

end QG.Scalar.Dynamics.Radiation
