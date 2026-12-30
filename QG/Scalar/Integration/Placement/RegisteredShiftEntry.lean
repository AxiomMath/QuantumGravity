import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftTag

/-! The registered entry and tag supports lie on the shift low faces
with one threshold for all dyads. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Boson Fields
open QG.Scalar.Dynamics.Radiation (ShiftLowTest shift_entry_tag)
open private shift_tag_energy_le from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftTag
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

set_option autoImplicit false

/-- Keep the late dyadic width envelope and enlarge the energy
threshold to cover the finite initial segment. -/
theorem entryOrTagSupport_shiftLow (c : Constants) (C : ℝ) {t b : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hb' : b ≤ 1/20)
    {w : ℕ → ℝ} (hw : subpower atTop r w 0) :
    ∃ K₀ ≥ (100 : ℝ), ∃ f : ℝ → ℝ, subpower atTop id f 0 ∧
      ∀ K ≥ K₀, ∀ (patch : SpinShellObservable (ResponseRetainedRow → Prop))
        (j : ℕ) {n : ℕ} (k : Shell n) (σ : Spins n),
        EntryOrTagSupport c C t b (r j) (w j) k → ShiftLowTest c K f patch n k σ := by
  obtain ⟨K₁, hK₁, f, hf, hLate⟩ := shift_entry_tag c C ht hb hb' hw
  obtain ⟨first, hFirst⟩ := eventually_atTop.mp hLate
  let energyBound (j : ℕ) := (|C| + 4 + 2 * |w j|) * r j
  let earlyBound := ∑ j ∈ Finset.range first, energyBound j
  refine ⟨max 100 (max K₁ earlyBound), le_max_left .., f, hf, ?_⟩
  intro K hK patch j n k σ hk
  by_cases hj : first ≤ j
  · obtain ⟨hPos, hPrice, hLegs⟩ := hFirst j hj k hk
    have hKK : K₁ ≤ K := ((le_max_left K₁ earlyBound).trans (le_max_right 100 _)).trans hK
    have hK₁pos : 0 < K₁ := (by norm_num : (0 : ℝ) < 20).trans_le hK₁
    have hEnergy : 0 ≤ Body.energy c k :=
      Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)
    have hPrice' : (1 / K) * Body.energy c k / f (Body.energy c k) ≤ Guard.B c k :=
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hK₁pos hKK) hEnergy) hPos.le).trans hPrice
    exact Or.inr (Or.inr (Or.inl ⟨hPos, hPrice', hLegs⟩))
  · have hSize : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hBound : energyBound j ≤ earlyBound :=
      Finset.single_le_sum (f := energyBound) (fun i _ => by unfold energyBound r; positivity)
        (Finset.mem_range.mpr (lt_of_not_ge hj))
    have hEarly : earlyBound ≤ K :=
      ((le_max_right K₁ earlyBound).trans (le_max_right 100 _)).trans hK
    exact Or.inl ((shift_tag_energy_le hSize k hk).trans (hBound.trans hEarly))

end QG.Scalar.Integration.RegisteredPrincipalVacancies
