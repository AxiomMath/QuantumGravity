import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

/-! Measurable momentum-band cuts preserve the screen and white reality
condition. Their weight agrees with cutting the ambient weighted vector. -/

noncomputable section

open Set Submodule Filter MeasureTheory Function
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private whiteVal whiteVal_zero whiteVal_add whiteVal_smul whiteWeighted_mem
  from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

private theorem whiteCut_real (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) (u : realFrameSpace) :
    RealSection (s.indicator (frameRep u)) := by
  have hu := frameRep_real u
  refine ⟨⟨fun a => ((hu.1.1 a).indicator hs.nullMeasurableSet).ae_eq (ae_of_all _ fun p => ?_), ?_⟩, ?_⟩
  · by_cases hp : p ∈ s <;> simp [hp]
  · filter_upwards [hu.1.2] with p hp
    by_cases hm : p ∈ s
    · simpa only [Set.indicator_of_mem hm] using hp
    · rw [Set.indicator_of_notMem hm]
      exact screen_zero p
  · filter_upwards [hu.2] with p hp
    by_cases hm : p ∈ s
    · rw [Set.indicator_of_mem hm]
      funext a
      change conj (s.indicator (frameRep u) (-p) a) = _
      rw [Set.indicator_of_mem ((he p).2 hm)]
      exact congrFun hp a
    · rw [Set.indicator_of_notMem hm]
      funext a
      change conj (s.indicator (frameRep u) (-p) a) = 0
      rw [Set.indicator_of_notMem (fun h => hm ((he p).1 h))]
      exact map_zero _

private def whiteCut (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) (u : realFrameSpace) : realFrameSpace :=
  realFrameOfAmp _ (whiteCut_real s hs he u)

private theorem whiteCut_val (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) (u : realFrameSpace) :
    whiteVal (whiteCut s hs he u) =ᵐ[volume] s.indicator (whiteVal u) := by
  filter_upwards [realFrameOfAmp_rep _ (whiteCut_real s hs he u)] with p hp
  by_cases hm : p ∈ s
  · rw [Set.indicator_of_mem hm] at hp ⊢
    exact PiLp.ext (congrFun hp)
  · rw [Set.indicator_of_notMem hm] at hp ⊢
    exact PiLp.ext (congrFun hp)

private theorem whiteCut_supported (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) (u : realFrameSpace) :
    WhiteSupported s (whiteCut s hs he u) := by
  filter_upwards [whiteCut_val s hs he u] with p hp hm
  rw [hp, Set.indicator_of_notMem hm]

private theorem whiteCut_pair {s : Set Space3} (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) {u : realFrameSpace} (hu : WhiteSupported s u)
    (v : realFrameSpace) : ⟪u, whiteCut s hs he v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp only [realFrame_inner_rep]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu, realFrameOfAmp_rep _ (whiteCut_real s hs he v)] with p hp hcut
  change frameRep (whiteCut s hs he v : RealFrameAmbient) p = _ at hcut
  by_cases hm : p ∈ s
  · rw [hcut, Set.indicator_of_mem hm]
  · simp only [frameRep, hp hm, PiLp.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

private def whiteSupport_linear (s : Set Space3) : Submodule ℝ realFrameSpace where
  carrier := {u | WhiteSupported s u}
  zero_mem' := by
    filter_upwards [whiteVal_zero] with _ hp _
    exact hp
  add_mem' {u v} hu hv := by
    filter_upwards [hu, hv, whiteVal_add u v] with p h1 h2 h3 hp
    rw [h3, h1 hp, h2 hp, add_zero]
  smul_mem' a u hu := by
    filter_upwards [hu, whiteVal_smul a u] with p h1 h2 hp
    rw [h2, h1 hp, smul_zero]

private theorem whiteCut_eq_self {s : Set Space3} (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) {u : realFrameSpace} (hu : WhiteSupported s u) :
    whiteCut s hs he u = u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hu, whiteCut_val s hs he u] with p hp hcut
  change whiteVal (whiteCut s hs he u) p = whiteVal u p
  by_cases hm : p ∈ s
  · rw [hcut, Set.indicator_of_mem hm]
  · rw [hcut, Set.indicator_of_notMem hm, hp hm]

private def whiteCutCLM (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) : realFrameSpace →L[ℝ] realFrameSpace := by
  let L : realFrameSpace →ₗ[ℝ] realFrameSpace :=
    { toFun := whiteCut s hs he
      map_add' := fun u v => Subtype.ext (Lp.ext (by
        filter_upwards [whiteCut_val s hs he (u + v), whiteCut_val s hs he u, whiteCut_val s hs he v,
          whiteVal_add u v, whiteVal_add (whiteCut s hs he u) (whiteCut s hs he v)] with p h1 h2 h3 h4 h5
        change whiteVal (whiteCut s hs he (u + v)) p =
          whiteVal (whiteCut s hs he u + whiteCut s hs he v) p
        by_cases hp : p ∈ s
        · rw [h1, h5, h2, h3, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
            Set.indicator_of_mem hp, h4]
        · rw [h1, h5, h2, h3, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
            Set.indicator_of_notMem hp, add_zero]))
      map_smul' := fun a u => Subtype.ext (Lp.ext (by
        filter_upwards [whiteCut_val s hs he (a • u), whiteCut_val s hs he u,
          whiteVal_smul a u, whiteVal_smul a (whiteCut s hs he u)] with p h1 h2 h3 h4
        change whiteVal (whiteCut s hs he (a • u)) p = whiteVal (a • whiteCut s hs he u) p
        by_cases hp : p ∈ s
        · rw [h1, h4, h2, Set.indicator_of_mem hp, Set.indicator_of_mem hp, h3]
        · rw [h1, h4, h2, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, smul_zero])) }
  refine L.mkContinuous 1 fun u => ?_
  change ‖(whiteCut s hs he u : RealFrameAmbient)‖ ≤ (1 : ℝ) * ‖(u : RealFrameAmbient)‖
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [whiteCut_val s hs he u] with p hp
  change ‖whiteVal (whiteCut s hs he u) p‖ ≤ ‖whiteVal u p‖
  by_cases hm : p ∈ s
  · rw [hp, Set.indicator_of_mem hm]
  · simpa only [hp, Set.indicator_of_notMem hm, norm_zero] using norm_nonneg (whiteVal u p)

private theorem whiteSupport_closed (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) :
    IsClosed (whiteSupport_linear s : Set realFrameSpace) := by
  have heq : (whiteSupport_linear s : Set realFrameSpace) = {u | whiteCutCLM s hs he u = u} := by
    ext u
    change WhiteSupported s u ↔ whiteCut s hs he u = u
    exact ⟨whiteCut_eq_self hs he, fun h => h ▸ whiteCut_supported s hs he u⟩
  rw [heq]
  exact isClosed_eq (whiteCutCLM s hs he).continuous continuous_id

private theorem whiteCut_weighted_mem (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) (w : Space3 → ℝ) (u : whiteWeightedDomain w) :
    whiteCut s hs he u.val ∈ whiteWeightedDomain w := by
  refine ((whiteWeighted_mem w u).indicator hs.nullMeasurableSet).ae_eq ?_
  filter_upwards [whiteCut_val s hs he u.val] with p hp
  by_cases hm : p ∈ s
  · simp only [hp, Set.indicator_of_mem hm]
  · simp only [hp, Set.indicator_of_notMem hm, smul_zero]

private theorem whiteCut_weighted_val (s : Set Space3) (hs : MeasurableSet s)
    (he : ∀ p : Space3, -p ∈ s ↔ p ∈ s) (w : Space3 → ℝ) (u : whiteWeightedDomain w) :
    ⇑(whiteWeightedMap w ⟨whiteCut s hs he u.val, whiteCut_weighted_mem s hs he w u⟩)
      =ᵐ[volume] s.indicator (⇑(whiteWeightedMap w u)) := by
  filter_upwards [whiteWeightedMap_ae w ⟨whiteCut s hs he u.val, whiteCut_weighted_mem s hs he w u⟩,
    whiteWeightedMap_ae w u, whiteCut_val s hs he u.val] with p hp hq hr
  by_cases hm : p ∈ s
  · simp only [hp, hr, Set.indicator_of_mem hm, hq]
  · simp only [hp, hr, Set.indicator_of_notMem hm, smul_zero]

private theorem whiteDyadic_even (j : ℤ) (p : Space3) :
    -p ∈ whiteDyadicBand j ↔ p ∈ whiteDyadicBand j := by
  simp [whiteDyadicBand, norm_neg]

private theorem whiteDyadic_disjoint : Pairwise (Disjoint on whiteDyadicBand) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show i + 1 ≤ j by omega)).trans hq.1)) hp.2
  · exact (not_lt_of_ge ((zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show j + 1 ≤ i by omega)).trans hp.1)) hq.2

end QG.Scalar.Laboratory
