import QG.Scalar.Fields.Newton.Profiles.NewtonWindowBands
import QG.Scalar.Fields.Newton.Profiles.NewtonCarrierGap

/-! Joint exclusion of the radial window and the carrier from band and interval tests. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Canonical.RadialDelay

set_option autoImplicit false

/-- The four additive bands and the finite interval tests leave only sectors
of occupation at least five outside both the radial window and the carrier. -/
theorem newton_carrier_support (c : Constants) (W : Windows) (start : ℝ) {b C : ℝ}
    (hb : 0 < b) (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ)
    (T : Finset (Set ℝ))
    (hT : ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi - lo ≤ δ → ∃ s ∈ T, Icc lo hi ⊆ s) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Fin 3 → Set ℝ),
      (∀ i, ∀ u ∈ I i, b ≤ u) →
      (∀ i j, i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, b ≤ |u - v|) →
      ∀ (a : Option (Fin 3) → ℝ), 2*b ≤ a none → a none + b ≤ C →
      (∀ i, 2*b ≤ a (some i)) → ∀ {m : ℕ} {k : Shell m},
      (∀ i, (∑ j, newtonWindowWeight c I i (L • k j)) ∈
        Icc (L^2 * (a i - b)) (L^2 * (a i + b))) →
      (∀ s ∈ T, (∑ j, s.indicator id (legEnergy c (L • k j))) ≤ b*L^2/8) →
      k ∉ windowSet c W m ∧ ¬Canonical.CellRegion.carrier c W start k ∧ 5 ≤ m := by
  classical
  filter_upwards [newton_window_bands c W hb hC, newton_carrier_gap c W start hb hδ,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (5 / b)] with L hWindow hCarrier hL hLarge
  intro I hLower hSeparate a haLo haHi haCount m k hBands hTests
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hScale (p : Space3) : legEnergy c (L • p) = L * legEnergy c p := by
    simp only [legEnergy, norm_smul, Real.norm_of_nonneg hLpos.le]
    ring
  have hEnergy : energy c k = ∑ j, legEnergy c (k j) := by
    simp only [energy, Boson.freeTotal_time, legEnergy, Finset.sum_div]
  have hSum : (∑ j, newtonWindowWeight c I none (L • k j)) = L * energy c k := by
    simp only [newtonWindowWeight, hScale, hEnergy, Finset.mul_sum]
  have hEnergyLow : b * L ≤ energy c k := by
    have hBand := hBands none
    rw [hSum] at hBand
    apply le_of_mul_le_mul_left _ hLpos
    calc
      L * (b * L) = L^2 * b := by ring
      _ ≤ L^2 * (a none - b) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
      _ ≤ L * energy c k := hBand.1
  have hOccupation : b * L^2 ≤ (m : ℝ) := by
    calc
      _ = L^2 * b := mul_comm _ _
      _ ≤ L^2 * (a (some 0) - b) :=
        mul_le_mul_of_nonneg_left (by linarith [haCount 0]) (sq_nonneg L)
      _ ≤ ∑ j, newtonWindowWeight c I (some 0) (L • k j) := (hBands (some 0)).1
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        by_cases hj : legEnergy c (L • k j) ∈ I 0 <;> simp [newtonWindowWeight, hj]
      _ = _ := by simp
  have hFive : (5 : ℝ) ≤ b * L^2 := by
    calc
      _ ≤ L * b := (div_le_iff₀ hb).mp hLarge
      _ = (b * L) * 1 := by ring
      _ ≤ (b * L) * L := mul_le_mul_of_nonneg_left hL (mul_nonneg hb.le hLpos.le)
      _ = _ := by ring
  refine ⟨hWindow I hLower hSeparate a haLo haHi haCount hBands,
    hCarrier T hT hEnergyLow hTests, ?_⟩
  exact_mod_cast hFive.trans hOccupation

end QG.Scalar.Fields
