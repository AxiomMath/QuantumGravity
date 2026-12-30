import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureTiming

/-! The aperture rate controls any travel witness on the full radiating
time interval. Its first possible exit contradicts the mean value bound. -/

noncomputable section

open Set
open QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel massRange)
open QG.Scalar.Barriers

namespace QG.Scalar.Records

/-- The aperture rate bounds imply the open density bounds for the
original travelling ODE on every covered mass, for any solution witness. -/
theorem apertureTravel_density_mem_of_rate_ready {F : Barrier} {E : Family F}
    {s : Schedule} (b : Travel E s) {j : ℕ} (hj : s.floor ≤ j) {e : ℝ} (he : e ∈ massRange j)
    (hr : statRate (E.design e) ∈ Ioo (0 : ℝ) 0.0001)
    (ha : discrepancy (E.design e) (0.0001 * statRate (E.design e))) :
    ∀ t ∈ Icc (0 : ℝ) 200, b.density e t ∈ Ioo (0.97 : ℝ) 1.01 := by
  obtain ⟨hStart, hODE⟩ := b.evolution j hj e he
  let J := Icc (0 : ℝ) 200
  let U := Ioo (0.97 : ℝ) 1.01
  let bad : Set J := (fun t : J => b.density e t.1) ⁻¹' Uᶜ
  have hCont : ContinuousOn (b.density e) J :=
    fun t ht => (hODE t ht).continuousAt.continuousWithinAt
  have hClosed : IsClosed bad := isOpen_Ioo.isClosed_compl.preimage hCont.domRestrict
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let dates : Set ℝ := Subtype.val '' bad
  have hCompact : IsCompact dates := hClosed.isCompact.image continuous_subtype_val
  intro t ht
  by_contra hBad
  obtain ⟨v, hv⟩ := hCompact.exists_isLeast ⟨t, ⟨⟨t, ht⟩, hBad, rfl⟩⟩
  obtain ⟨a, haBad, rfl⟩ := hv.1
  have haPos : 0 < a.1 := by
    refine lt_of_le_of_ne a.2.1 (fun h => haBad ?_)
    change b.density e a.1 ∈ U
    rw [← h, hStart]
    norm_num [U]
  have hDates : Icc (0 : ℝ) a.1 ⊆ J := fun _ h => ⟨h.1, h.2.trans a.2.2⟩
  obtain ⟨u, hu, hSlope⟩ :=
    exists_hasDerivAt_eq_slope (b.density e) (fun u => -accepted (E.design e) (b.density e u))
      haPos (hCont.mono hDates) (fun u hu => hODE u (hDates (Ioo_subset_Icc_self hu)))
  have huGood : b.density e u ∈ U := by
    by_contra huBad
    exact (not_le_of_gt hu.2) (hv.2 ⟨⟨u, hDates (Ioo_subset_Icc_self hu)⟩, huBad, rfl⟩)
  obtain ⟨hRatePos, hRateHi⟩ := aperture_rate_bounds (E.design e) hr ha (Ioo_subset_Icc_self huGood)
  rw [hStart, sub_zero] at hSlope
  have hDiff : b.density e a.1 - 1 = -accepted (E.design e) (b.density e u) * a.1 :=
    ((eq_div_iff haPos.ne').mp hSlope).symm
  have hLower := mul_lt_mul_of_pos_right (neg_lt_neg hRateHi) haPos
  have hUpper := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRatePos.le) haPos.le
  apply haBad
  change 0.97 < b.density e a.1 ∧ b.density e a.1 < 1.01
  exact ⟨by linarith only [hDiff, hLower, a.2.2], by linarith only [hDiff, hUpper]⟩

end QG.Scalar.Records
