import QG.Scalar.Fields.Newton.Profiles.NewtonWindowGap

/-! Additive energy and band counts exclude the radial comparison window. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Canonical.RadialDelay

/-- The energy observable and the three leg counts for the selected bands. -/
def newtonWindowWeight (c : Constants) (I : Fin 3 → Set ℝ) :
    Option (Fin 3) → Space3 → ℝ
  | none => legEnergy c
  | some i => fun k => (I i).indicator (fun _ => (1 : ℝ)) (legEnergy c k)

/-- The energy band fixes the total scale, while the three occupation bands
force a leg in each of the separated intervals. -/
theorem newton_window_bands (c : Constants) (W : Windows) {b C : ℝ}
    (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Fin 3 → Set ℝ),
      (∀ i, ∀ u ∈ I i, b ≤ u) →
      (∀ i j, i ≠ j → ∀ u ∈ I i, ∀ v ∈ I j, b ≤ |u - v|) →
      ∀ (a : Option (Fin 3) → ℝ), 2*b ≤ a none → a none + b ≤ C →
      (∀ i, 2*b ≤ a (some i)) → ∀ {m : ℕ} {k : Shell m},
      (∀ i, (∑ j, newtonWindowWeight c I i (L • k j)) ∈
        Icc (L^2 * (a i - b)) (L^2 * (a i + b))) →
      k ∉ windowSet c W m := by
  classical
  filter_upwards [newton_window_gap c W hb hC, eventually_gt_atTop (0 : ℝ)] with L hGap hL
  intro I hLower hSeparate a haLo haHi haCount m k hBands
  have hScale (p : Space3) : legEnergy c (L • p) = L * legEnergy c p := by
    simp only [legEnergy, norm_smul, Real.norm_of_nonneg hL.le]
    ring
  have hEnergy : energy c k = ∑ j, legEnergy c (k j) := by
    simp only [energy, Boson.freeTotal_time, legEnergy, Finset.sum_div]
  have hSum : (∑ j, newtonWindowWeight c I none (L • k j)) = L * energy c k := by
    simp only [newtonWindowWeight, hScale, hEnergy, Finset.mul_sum]
  have hEnergyBand := hBands none
  rw [hSum] at hEnergyBand
  have hLow : b * L ≤ energy c k := by
    apply le_of_mul_le_mul_left _ hL
    calc
      L * (b * L) = L^2 * b := by ring
      _ ≤ L^2 * (a none - b) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
      _ ≤ _ := hEnergyBand.1
  have hHigh : energy c k ≤ C * L := by
    apply le_of_mul_le_mul_left _ hL
    calc
      L * energy c k ≤ L^2 * (a none + b) := hEnergyBand.2
      _ ≤ L^2 * C := mul_le_mul_of_nonneg_left haHi (sq_nonneg L)
      _ = L * (C * L) := by ring
  have hCounts (i : Fin 3) : b * L^2 ≤ ∑ j, newtonWindowWeight c I (some i) (L • k j) := by
    calc
      _ = L^2 * b := mul_comm _ _
      _ ≤ L^2 * (a (some i) - b) :=
        mul_le_mul_of_nonneg_left (by linarith [haCount i]) (sq_nonneg L)
      _ ≤ _ := (hBands (some i)).1
  have hOccupation : b * L^2 ≤ (m : ℝ) := by
    refine (hCounts 0).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
        by_cases hj : legEnergy c (L • k j) ∈ I 0 <;> simp [newtonWindowWeight, hj]
      _ = _ := by simp
  have hSelect (i : Fin 3) : ∃ j : Fin m, legEnergy c (L • k j) ∈ I i := by
    have hPositive := (mul_pos hb (pow_pos hL 2)).trans_le (hCounts i)
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPositive.ne'
    refine ⟨j, ?_⟩
    by_contra hNot
    exact hj (by simp [newtonWindowWeight, hNot])
  choose j hj using hSelect
  apply hGap hLow hHigh hOccupation j
  · intro i
    simpa only [hScale] using hLower i _ (hj i)
  · intro i l hil
    simpa only [hScale] using hSeparate i l hil _ (hj i) _ (hj l)

end QG.Scalar.Fields
