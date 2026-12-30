import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingLevel

/-! Cross-level restored orthogonality of either literal marker branch. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalInstalledParityFilling

open BodyPlacement (Supported nearestScale markerBand)
open PhysicalFillingGeometry (scale markerWindow_subset)
open PhysicalFillingLevelReads (Input energyScale energyScale_pos)
open PhysicalFillingLevelGram (mainMarker Reads)
open PhysicalDoubleMarkerMount (Room FillingRead column_support)
open PhysicalSecondaryMarker (Triple)
open PhysicalLocalizedFillingPrice (windowWidth)
open QG.Scalar.Binding.GlobalRowSpans (energyWindow)
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget priceChart_ratio_limits)
open private band_empty band_full band_statistics from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads
open private target_eq_rescaled eventually_marker_index from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingLevelReads
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower
open private spacing_le_level_gap from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {m τ rate count ext : ℝ} {bound : ℕ → ℝ}

/-- Adding the secondary preserves the measured filling energy and the primary
marker read, with at most seven additional units of total energy. -/
theorem double_raw_reads (A : Input x p m τ rate count ext bound)
    (R : Room A) (S : Triple x (nearestScale m) τ)
    (ha : 1 ≤ scale A.q) (u : A.shell.coefficients) :
    Supported x (PhysicalDoubleMarkerMount.column A R S u) (fun _ k _ =>
      (∀ i, frequency c (k i) ∈ Body.filling (scale A.q) ∪ markerBand (scale A.q)) ∧
      (∃ i, frequency c (k i) ∈ mainMarker A.q) ∧
      |Body.bandSum c k (Body.filling (scale A.q)) - priceTarget p true m| < windowWidth m τ ∧
      0 ≤ Body.energy c k - Body.bandSum c k (Body.filling (scale A.q)) ∧
      Body.energy c k - Body.bandSum c k (Body.filling (scale A.q)) ≤ 7) := by
  intro n
  refine (column_support A R S u n).mono fun k hk σ hn => ?_
  obtain ⟨inner, primary, e, hInner, hP⟩ := (hk σ hn).1
  obtain ⟨filling, secondary, e', hF, hS⟩ := hInner
  let E := (Equiv.sumCongr e' (Equiv.refl (Fin primary))).trans e
  let f : Shell filling := fun j => k (E (.inl (.inl j)))
  let s : Shell secondary := fun j => k (E (.inl (.inr j)))
  let t : Shell primary := fun j => k (E (.inr j))
  change FillingRead c p m τ A.shell.degree filling f at hF
  have hFill (j : Fin filling) : frequency c (f j) ∈ Body.filling (scale A.q) :=
    A.scale_eq.symm ▸ hF.2.1 j
  have hSecondary (j : Fin secondary) : frequency c (s j) ∈ markerBand (scale A.q) :=
    Or.inr (by rw [A.scale_eq]; exact (hS.2.1 j).1)
  have hPrim (j : Fin primary) : frequency c (t j) ∈ markerBand (scale A.q) :=
    markerWindow_subset _ ((hP.2.1 j).1)
  have hDis : Disjoint (Body.filling (scale A.q)) (markerBand (scale A.q)) :=
    Set.disjoint_left.mpr fun h hh hf => (A.bands.separates h hf).not_ge hh.1
  have hFB := band_full (c := c) (k := f) hFill
  have hSB := band_empty (c := c) (I := Body.filling (scale A.q))
    (k := s) (fun j => Set.disjoint_right.mp hDis (hSecondary j))
  have hPB := band_empty (c := c) (I := Body.filling (scale A.q))
    (k := t) (fun j => Set.disjoint_right.mp hDis (hPrim j))
  have hBand := (band_statistics (c := c) (k := k) E (Body.filling (scale A.q))).2.1
  change _ = Body.bandSum c f _ + Body.bandSum c s _ + Body.bandSum c t _ at hBand
  rw [hFB.2.1, hSB.2.1, hPB.2.1, add_zero, add_zero] at hBand
  have hTotal : Body.energy c k - Body.bandSum c k (Body.filling (scale A.q)) =
      Body.energy c s + Body.energy c t := by
    rw [hBand]
    unfold Body.energy
    nth_rw 1 [← E.sum_comp]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨(i | i) | i, rfl⟩ := E.surjective j
    · exact Or.inl (hFill i)
    · exact Or.inr (hSecondary i)
    · exact Or.inr (hPrim i)
  · let j : Fin primary := ⟨0, by rw [hP.1]; decide⟩
    exact ⟨E (.inr j), true, (hP.2.1 j).1⟩
  · rw [hBand]
    exact hF.2.2.1
  · rw [hTotal]
    unfold Body.energy frequency
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => mul_nonneg (PhysicalMaskedFillingCutGraph.length_pos x).le (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (PhysicalMaskedFillingCutGraph.length_pos x).le (norm_nonneg _))
  · rw [hTotal]
    have hPower₁ : (scale A.q)^(-3/5:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have hPower₂ : (scale A.q)^(-2/5:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
    have hES : Body.energy c s ≤ 3 * ((scale A.q)^(-3/5:ℝ) + (scale A.q)^(-3/5:ℝ)/30) := by
      rw [A.scale_eq]
      have hs := hS.1
      unfold Body.energy
      calc
        _ ≤ ∑ i : Fin secondary, ((nearestScale m)^(-3/5:ℝ) + (nearestScale m)^(-3/5:ℝ)/30) := by
          apply Finset.sum_le_sum
          intro i _
          have hh := (hS.2.1 i).1
          change |frequency c (s i) - (nearestScale m)^(-3/5:ℝ)| ≤
            (nearestScale m)^(-3/5:ℝ)/30 at hh
          linarith [(abs_le.mp hh).2]
        _ = _ := by simp [hs]; ring
    have hET : Body.energy c t ≤ 3*(scale A.q)^(-2/5:ℝ) := by
      unfold Body.energy
      calc
        _ ≤ ∑ i : Fin primary, (scale A.q)^(-2/5:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact (A.bands.separates _ (hPrim i)).le
        _ = _ := by simp [hP.1]
    linarith

private theorem eventually_ordinary_window_seven (p : Body.Calibration b) {τ : ℝ} (hτ : τ ≤ 1/8) :
    ∀ᶠ m : ℝ in atTop, ∀ q : ℕ, scale q = nearestScale m → ∀ E D : ℝ,
      |E - priceTarget p true m| ≤ windowWidth m τ → 0 ≤ D-E →
      D-E ≤ 7 → D ∈ energyWindow (energyScale p) q := by
  have hScale := (priceChart_ratio_limits p true).1
  have hEnergy : Tendsto (fun m => energyScale p * (nearestScale m)^(5/3:ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/3)).comp hScale).const_mul_atTop (energyScale_pos p)
  have hRatio : Tendsto (fun m => m / nearestScale m) atTop (𝓝 1) :=
    by simpa only [inv_div, inv_one] using nearestScale_div_tendsto.inv₀ (by norm_num : (1:ℝ) ≠ 0)
  have hPower : Tendsto (fun m => (m / nearestScale m)^(8/3:ℝ)) atTop (𝓝 1) :=
    by simpa only [Real.one_rpow] using hRatio.rpow_const (p := (8/3:ℝ)) (Or.inr (by norm_num))
  filter_upwards [hScale.eventually_ge_atTop 1, hEnergy.eventually_ge_atTop 16,
    hPower.eventually_const_lt (by norm_num : (1/2:ℝ) < 1),
    hPower.eventually_lt_const (by norm_num : (1:ℝ) < 3/2), eventually_ge_atTop (1:ℝ)]
    with m hA hEn hLo hHi hm q hq E D hE hDE hUpper
  let L := energyScale p * (nearestScale m)^(5/3:ℝ)
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 16).trans hEn
  have hE₁ := mul_le_mul_of_nonneg_left hLo.le hL
  have hE₂ := mul_le_mul_of_nonneg_left hHi.le hL
  rw [← target_eq_rescaled (zero_le_one.trans hm) (zero_lt_one.trans_le hA)] at hE₁ hE₂
  have hWidth : windowWidth m τ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith [hτ])
  obtain ⟨hEL, hEU⟩ := abs_le.mp (hE.trans hWidth)
  change energyScale p * (scale q)^(5/3:ℝ) / 4 ≤ D ∧ D ≤ 2 * energyScale p * (scale q)^(5/3:ℝ)
  rw [hq, mul_assoc (2:ℝ)]
  change L/4 ≤ D ∧ D ≤ 2*L
  exact ⟨by linarith, by linarith⟩

open PhysicalFillingOpening (HighLevel)

private theorem eventually_double_reads_of_massRange (p : Body.Calibration b)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2048) :
    ∀ᶠ j : ℕ in atTop, ∀ l : IdleLaw.Setting, l.1 = j →
      l.2.1 ∈ Aperture.massRange j → ∀ i : HighLevel l,
      ∀ {rate count ext : ℝ} {bound : ℕ → ℝ}
        (A : Input x p (mass l i.1) τ rate count ext bound)
        (R : Room A) (S : Triple x (nearestScale (mass l i.1)) τ), 1024 ≤ A.q ∧
      ∀ u : A.shell.coefficients, Supported x (PhysicalDoubleMarkerMount.column A R S u)
        (fun _ k _ => Reads (c := c) p k A.q (mass l i.1) (spacing l) (energyScale p)) := by
  have hτ₈ : τ ≤ 1/8 := hτ'.trans (by norm_num)
  have hFloor := (eventually_marker_index p).and (eventually_ordinary_window_seven p hτ₈)
  obtain ⟨m₀, h₀⟩ := eventually_atTop.mp hFloor
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).comp hr
  filter_upwards [PhysicalFillingLevelWindow.eventually_levelCut_of_massRange p (C := 1) (by norm_num) hτ',
    ht.eventually_ge_atTop m₀] with j hCut hLarge l hl hRange i rate count ext bound A R S
  have hTh : threshold l = r j^(9/10:ℝ) := by rw [threshold, hl]
  have hMass : r j^(9/10:ℝ) ≤ mass l i.1 := by rw [← hTh]; exact i.2.le
  obtain ⟨hIndex, hEnergy⟩ := h₀ (mass l i.1) (hLarge.trans hMass)
  have hq := hIndex A.q A.scale_eq
  have ha : 1 ≤ scale A.q := one_le_pow₀ (by exact_mod_cast (show 1 ≤ A.q by omega))
  refine ⟨hq, fun u n => (double_raw_reads A R S ha u n).mono ?_⟩
  intro k hk σ hnz
  obtain ⟨hLegs, hMark, hPrice, hLow, hHigh⟩ := hk σ hnz
  have hm : 1 ≤ mass l i.1 := by
    have hR₁ : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
    exact (Real.one_le_rpow hR₁ (by norm_num : (0:ℝ) ≤ 9/10)).trans hMass
  have hPrice' : |Body.bandSum c k (Body.filling (scale A.q)) - priceTarget p true (mass l i.1)| ≤
      1 * (mass l i.1)^(-1+2*τ) := by
    rw [one_mul]
    exact hPrice.le.trans (Real.rpow_le_rpow_of_exponent_le hm (by linarith [hτ]))
  have hPriceNonneg : 0 ≤ Body.bandSum c k (Body.filling (scale A.q)) := by
    unfold Body.bandSum frequency
    exact Finset.sum_nonneg fun a _ => by
      split <;> first
      | exact mul_nonneg (PhysicalMaskedFillingCutGraph.length_pos x).le (norm_nonneg _)
      | norm_num
  exact ⟨hLegs, hMark, hCut l hl hRange i.2.le hPriceNonneg A.scale_eq hPrice',
    hEnergy A.q A.scale_eq _ _ hPrice.le hLow hHigh⟩

/-- Exact cross-level Gram on the actual columns at the original live aperture,
for all four one- and two-marker branch combinations. -/
theorem eventually_cross_restore (p : Body.Calibration b) (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2048) :
    ∀ᶠ j : ℕ in atTop, ∀ l : IdleLaw.Setting, l.1 = j →
      l.2.1 ∈ Aperture.massRange j → ∀ i i' : HighLevel l, i ≠ i' →
      ∀ {rate count ext : ℝ} {bound : ℕ → ℝ} {d d' : ℕ}
        (V : MountedLevel (x := x) p (mass l i.1) τ rate count ext bound d)
        (V' : MountedLevel (x := x) p (mass l i'.1) τ rate count ext bound d')
        (k : Fin d) (k' : Fin d') (X Y : Space3),
      ⟪restore x 0 X (V.vector k), restore x 0 Y (V'.vector k')⟫_ℂ = 0 := by
  filter_upwards [PhysicalFillingLevelReads.eventually_reads_of_massRange (x := x) p hτ hτ',
    eventually_double_reads_of_massRange (x := x) p hτ hτ'] with j hOdd hEven l hl hRange
  obtain ⟨hSp, hOdd⟩ := hOdd l hl hRange
  intro i i' hne rate count ext bound d d' V V' k k' X Y
  have reads {i : HighLevel l} {d : ℕ}
      (W : MountedLevel (x := x) p (mass l i.1) τ rate count ext bound d) (a : Fin d) :
      1024 ≤ W.compressed.input.q ∧ Supported x (W.vector a)
        (fun _ k _ => Reads (c := c) p k W.compressed.input.q (mass l i.1)
          (spacing l) (energyScale p)) := by
    by_cases h : W.even = true
    · rw [W.even_column h]
      obtain ⟨hq, hRead⟩ := hEven l hl hRange i W.compressed.input W.room W.secondary
      exact ⟨hq, hRead _⟩
    · rw [W.odd_column (Bool.eq_false_of_not_eq_true h)]
      obtain ⟨hq, hRead⟩ := hOdd i.1 i.2 W.compressed.input
      exact ⟨hq, fun n => (hRead (W.compressed.coefficients (ket a)) n).mono
        fun _ hk σ hnz => (hk σ hnz).2⟩
  obtain ⟨hq, hRead⟩ := reads V k
  obtain ⟨hq', hRead'⟩ := reads V' k'
  exact PhysicalFillingLevelGram.restore_inner_eq_zero p hq hq' hSp
    (spacing_le_level_gap hSp.le (fun h => hne (Subtype.ext h))) (energyScale_pos p) hRead hRead' X Y

end QG.Scalar.Microscopic.PhysicalInstalledParityFilling
