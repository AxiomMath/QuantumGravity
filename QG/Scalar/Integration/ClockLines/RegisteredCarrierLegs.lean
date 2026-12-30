import QG.Scalar.Integration.Placement.RegisteredClockBlocks
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureGapScale
import QG.Scalar.BlackHoles.Binding.MovingFibres.HardLargeWaves

/-! Volume I, `sp:I:clocks`. The retained exterior, four tags and hard particles are
counted after the chart projection. The ten- or eleven-particle defect also covers the
unused and conjugate patches. There is no restriction on the separable coefficient
multiplicity. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open QG.Scalar.Binding.HardLarge (frequency_nonneg)
open Canonical.Aperture (growth_pos)

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {j n : ℕ} {k : ScalarModel.Shell n}

/-- The two support alternatives of the physical clock isometry.
The residual four tags only enter through their total energy. -/
def CarrierLegs (c : Constants) (j : ℕ) {n : ℕ} (k : ScalarModel.Shell n) : Prop :=
  (∃ H O : Finset (Fin n), Disjoint H O ∧ (H.card = 8 ∨ H.card = 9) ∧
    (H ∪ O)ᶜ.card = 4 ∧
    (∑ i ∈ H, frequency c (k i)) ∈ Icc (r j / 4) (3 * r j) ∧
    (∀ i ∈ O, r j * frequency c (k i) ∈ plateau (r j) 16) ∧
    (∑ i ∈ O, frequency c (k i)) ≤ r j / 5 ∧
    (∑ i ∈ (H ∪ O)ᶜ, frequency c (k i)) ≤ r j / 100) ∨
  ((n = 10 ∨ n = 11) ∧ Body.energy c k ∈ Icc (r j) (3 * r j))

private theorem hard_share (H : Finset (Fin n))
    (h : H.card * ((1/20:ℝ) * Body.energy c k) < ∑ i ∈ H, frequency c (k i)) :
    ∃ i, 1/20 * Body.energy c k ≤ frequency c (k i) := by
  by_contra! hz
  have hs := Finset.sum_le_sum (s := H)
    (fun i _ => (hz i).le)
  exact h.not_ge (by simpa only [Finset.sum_const, nsmul_eq_mul] using hs)

/-- The exterior count prior to the polynomial relaxation. -/
private theorem exterior_count (O : Finset (Fin n))
    (h : ∀ i ∈ O, r j * frequency c (k i) ∈ plateau (r j) 16)
    (he : (∑ i ∈ O, frequency c (k i)) ≤ r j / 5) :
    (O.card : ℝ) ≤ growth (r j)^16 * (r j * (r j / 5)) := by
  have hr : 0 < r j := by unfold r; positivity
  have hg : 0 < growth (r j)^16 := pow_pos (growth_pos hr.le) _
  have leg (i : Fin n) (hi : i ∈ O) :
      (1 : ℝ) ≤ growth (r j)^16 * (r j * frequency c (k i)) := by
    have hl : (growth (r j)^16)⁻¹ ≤ r j * frequency c (k i) := by
      simpa only [zpow_neg, zpow_natCast, zpow_ofNat] using (h i hi).1
    exact (mul_inv_cancel₀ hg.ne').symm.le.trans (mul_le_mul_of_nonneg_left hl hg.le)
  calc
    _ = ∑ _i ∈ O, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ O, growth (r j)^16 * (r j * frequency c (k i)) := Finset.sum_le_sum leg
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr.le) hg.le

/-- One physical hard leg suffices for both exclusions. The lower
bound on its share follows from the total hard energy alone. -/
theorem CarrierLegs.bounds (h : CarrierLegs c j k) :
    (1/4 * r j ≤ Body.energy c k ∧ Body.energy c k ≤ 4 * r j) ∧
      8 ≤ n ∧ (n : ℝ) ≤ 13 + growth (r j)^16 * (r j * (r j / 5)) ∧
      ∃ i, 1/20 * Body.energy c k ≤ frequency c (k i) := by
  have hr : 0 < r j := by unfold r; positivity
  have hg : 0 < growth (r j)^16 := pow_pos (growth_pos hr.le) _
  rcases h with ⟨H, O, hd, hh, ht, ⟨hl, hu⟩, ho, he, hz⟩ | ⟨hn, hl, hu⟩
  · rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd] at ht
    have hsum : Body.energy c k =
        (∑ i ∈ H, frequency c (k i)) + (∑ i ∈ O, frequency c (k i)) +
          ∑ i ∈ (H ∪ O)ᶜ, frequency c (k i) := by
      rw [← Finset.sum_union hd, Finset.sum_add_sum_compl]
      rfl
    have hn (s : Finset (Fin n)) : 0 ≤ ∑ i ∈ s, frequency c (k i) :=
      Finset.sum_nonneg fun i _ => frequency_nonneg c (k i)
    refine ⟨⟨by linarith only [hl, hsum, hn O, hn (H ∪ O)ᶜ],
      by linarith only [hu, hsum, he, hz, hr]⟩, by omega, ?_, hard_share H ?_⟩
    · have hb : n ≤ 13 + O.card := by omega
      have hb' : (n : ℝ) ≤ 13 + (O.card : ℝ) := by exact_mod_cast hb
      exact hb'.trans (add_le_add_right (exterior_count O ho he) _)
    · rcases hh with hs | hs <;> rw [hs] <;> norm_num <;>
        linarith only [hsum, hl, hr, he, hz]
  · refine ⟨⟨by linarith, by linarith⟩, by omega, ?_, hard_share Finset.univ ?_⟩
    · have hb : (n : ℝ) ≤ 13 := by exact_mod_cast (show n ≤ 13 by omega)
      exact hb.trans (le_add_of_nonneg_right (by positivity))
    · rw [Finset.card_univ, Fintype.card_fin]
      change (n:ℝ) * (1/20 * Body.energy c k) < Body.energy c k
      rcases hn with hs | hs <;> subst n <;> norm_num <;> linarith only [hl, hr]

/-- The coefficient absorbs finitely many early radii. This version
does not constrain the floor of either registration. -/
theorem carrier_price :
    ∃ T ≥ (0:ℝ), ∀ j : ℕ, 13 + growth (r j)^16 * (r j * (r j / 5)) ≤ T * r j ^ 3 := by
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (ht.eventually (Barriers.aperture_growth_pow_small 16 (c := 1) (ε := 1)
      zero_lt_one zero_lt_one))
  obtain ⟨M, hM⟩ := ((finite_Iio a).image (fun j => growth (r j)^16)).bddAbove
  let K := max 1 M
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨13 + K / 5, by linarith, fun j => ?_⟩
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hi : growth (r j)^16 ≤ K * r j := by
    rcases lt_or_ge j a with hj | hj
    · have hb : growth (r j)^16 ≤ M := hM ⟨j, hj, rfl⟩
      exact (hb.trans (le_max_right _ _)).trans (le_mul_of_one_le_right (by linarith) hr)
    · have hb : growth (r j)^16 ≤ r j := by simpa only [one_mul, Real.rpow_one] using ha j hj
      exact hb.trans (le_mul_of_one_le_left (zero_le_one.trans hr) hK)
  have hr₀ := zero_le_one.trans hr
  calc
    _ ≤ 13 * r j ^ 3 + K * r j * (r j * (r j / 5)) :=
      add_le_add (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hr))
        (mul_le_mul_of_nonneg_right hi (by positivity))
    _ = _ := by ring

end QG.Scalar.Integration.RegisteredClockBlocks
