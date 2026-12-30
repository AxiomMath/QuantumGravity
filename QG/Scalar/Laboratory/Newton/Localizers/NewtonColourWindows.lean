import QG.Scalar.Integration.Splitting.RegisteredConversionAngle

/-! The finite restoration partition on the Newton colour energy interval. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH
open QG.Scalar.Integration.RegisteredConversionWindow
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection

set_option autoImplicit false

/-- The comparable dyads support both registered windows and retain the
actual schedule's square partition throughout the restoration interval. -/
theorem newton_colour_windows (c : Constants) (s : Schedule) (first : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∃ I : Finset ℕ, I.card ≤ 7 ∧
      (∀ j, j ∈ I ↔ d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) ∧
      (∀ j ∈ I, first ≤ j) ∧
      ∀ e ∈ Icc (d/2) (2*d), (∑ j ∈ I, narrow c s j e * narrow c s j e) = 1 ∧
        ∀ j ∉ I, narrow c s j e = 0 ∧ wide c j e = 0 := by
  let m (j : ℕ) := c.mass * r j
  have hm : StrictMono m := fun _ _ h => mul_lt_mul_of_pos_left (radialDyad_strictMono h) (mass_pos c)
  filter_upwards [eventually_ge_atTop (8 * m first), eventually_ge_atTop (4 * m s.floor)]
    with d hFirst hFloor
  obtain ⟨n, hn⟩ : ∃ n, 8*d / c.mass < r n :=
    pow_unbounded_of_one_lt _ (by norm_num : (1 : ℝ) < 2)
  have hCeil : 8*d < m n := by
    simpa only [m, mul_comm (r n) c.mass] using (div_lt_iff₀ (mass_pos c)).mp hn
  let I := (Finset.range n).filter (fun j => d/8 ≤ m j ∧ m j ≤ 8*d)
  have hI (j : ℕ) : j ∈ I ↔ d/8 ≤ m j ∧ m j ≤ 8*d := by
    simp only [I, Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hj => ⟨?_, hj⟩⟩
    exact hm.lt_iff_lt.mp (hj.2.trans_lt hCeil)
  have hCard : I.card ≤ 7 := by
    by_cases hNonempty : I.Nonempty
    · let k := I.min' hNonempty
      have hk := ((hI k).mp (I.min'_mem hNonempty)).1
      have hScale : m (k + 6) = 64 * m k := by
        have hPow : (2 : ℝ)^6 = 64 := by norm_num
        simp only [m, r, pow_add, hPow]
        ring
      have hSub : I ⊆ Finset.Icc k (k + 6) := by
        intro j hj
        have hUpper := ((hI j).mp hj).2
        refine Finset.mem_Icc.mpr ⟨I.min'_le j hj, hm.le_iff_le.mp ?_⟩
        rw [hScale]
        linarith only [hk, hUpper]
      exact (Finset.card_le_card hSub).trans (by rw [Nat.card_Icc]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hNonempty, Finset.card_empty]
      decide
  refine ⟨I, hCard, hI, ?_, ?_⟩
  · intro j hj
    exact hm.le_iff_le.mp (by linarith only [hFirst, ((hI j).mp hj).1])
  · intro e he
    have hZero (j : ℕ) (hj : j ∉ I) : narrow c s j e = 0 ∧ wide c j e = 0 := by
      have hWide : wide c j e = 0 := by
        apply wide_zero_outside
        intro hSupport
        have hjPos : 0 < m j := mul_pos (mass_pos c) (radialDyad_pos j)
        have hLo := (lt_div_iff₀ hjPos).mp hSupport.1
        have hHi := (div_lt_iff₀ hjPos).mp hSupport.2
        exact hj ((hI j).mpr ⟨by linarith only [he.1, hHi], by linarith only [he.2, hLo]⟩)
      refine ⟨?_, hWide⟩
      by_contra hn
      exact zero_ne_one (hWide.symm.trans (wide_of_narrow hn))
    have hStart : 2 * r s.floor ≤ e / c.mass := by
      apply (le_div_iff₀ (mass_pos c)).mpr
      change 2 * r s.floor * c.mass ≤ e
      rw [mul_assoc, mul_comm (r s.floor) c.mass]
      change 2 * m s.floor ≤ e
      linarith only [hFloor, he.1]
    have heNonneg : 0 ≤ e / c.mass :=
      (mul_nonneg (by norm_num) (radialDyad_pos s.floor).le).trans hStart
    have hSum := (s.inactive.2.2.2.2 _ heNonneg).tsum_eq
    rw [s.inactive.2.2.2.1 _ hStart, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      tsum_eq_sum (s := I)] at hSum
    · refine ⟨?_, hZero⟩
      have hCast := congrArg (fun t : ℝ => (t : ℂ)) hSum
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one, pow_two, narrow]
        using hCast
    · intro j hj
      have hχ : s.χ j (e / c.mass) = 0 := Complex.ofReal_eq_zero.mp (hZero j hj).1
      rw [hχ, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end QG.Scalar.Laboratory
