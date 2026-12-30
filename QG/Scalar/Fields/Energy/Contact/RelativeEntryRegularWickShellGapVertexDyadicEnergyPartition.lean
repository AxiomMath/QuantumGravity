import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicBandedSum

/-! Exact spectral bins on the active energy window. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition
open private boundedAdd from QG.Spectral.Continuous

/-- A transfer-width bin restricted to the exact occupied energy window. -/
def wickVertexDyadic_energyBin (w e D : ℝ) (j : ℕ) : Set ℝ :=
  Icc e D ∩ Ico (w * j) (w * ((j : ℝ) + 1))

theorem wickVertexDyadic_energyBin_measurable (w e D : ℝ) (j : ℕ) :
    MeasurableSet (wickVertexDyadic_energyBin w e D j) :=
  measurableSet_Icc.inter measurableSet_Ico

theorem wickVertexDyadic_energyBin_mem_iff {w e D x : ℝ} (hw : 0 < w) (hx : x ∈ Icc e D)
    (he : 0 ≤ e) (j : ℕ) :
    x ∈ wickVertexDyadic_energyBin w e D j ↔ ⌊x/w⌋₊ = j := by
  have hPos : 0 ≤ x/w := div_nonneg (he.trans hx.1) hw.le
  rw [Nat.floor_eq_iff hPos]
  unfold wickVertexDyadic_energyBin
  simp only [mem_inter_iff, hx, true_and, mem_Ico]
  rw [le_div_iff₀ hw, div_lt_iff₀ hw, mul_comm (j : ℝ) w, mul_comm ((j : ℝ)+1) w]

theorem wickVertexDyadic_energyBin_separated {w e D : ℝ} (hw : 0 < w)
    {i j : ℕ} (h : ¬(i ≤ j+1 ∧ j ≤ i+1)) :
    ∀ x ∈ wickVertexDyadic_energyBin w e D i,
      ∀ y ∈ wickVertexDyadic_energyBin w e D j, w ≤ |x-y| := by
  intro x hx y hy
  have hx' := hx.2
  have hy' := hy.2
  rcases not_and_or.mp h with hi | hj
  · have hb : (j : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (show j+2 ≤ i by omega)
    have hm := mul_le_mul_of_nonneg_left hb hw.le
    exact (show w ≤ x-y by linarith [hx'.1, hy'.2]).trans (le_abs_self _)
  · have hb : (i : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast (show i+2 ≤ j by omega)
    have hm := mul_le_mul_of_nonneg_left hb hw.le
    exact (show w ≤ -(x-y) by linarith [hy'.1, hx'.2]).trans (neg_le_abs _)

theorem wickVertexDyadic_energyBin_degree (s : Finset ℕ) (j : ℕ) :
    (s.filter fun i => i ≤ j+1 ∧ j ≤ i+1).card ≤ 3 := by
  have hSub : s.filter (fun i => i ≤ j+1 ∧ j ≤ i+1) ⊆
      ({j-1,j,j+1} : Finset ℕ) := by
    intro i hi
    have hij := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hSub).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))

private theorem wickVertexDyadic_bounded_finsetSum {H : Hilbert} (E : Spectrum H)
    {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i, IsBoundedBorel (f i)) :
    IsBoundedBorel (∑ i ∈ s, f i) ∧
    ∀ v, E.bounded (∑ i ∈ s, f i) v = ∑ i ∈ s, E.bounded (f i) v := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : IsBoundedBorel (0 : ℝ → ℂ) := bbConst 0
    refine ⟨by simpa only [Finset.sum_empty] using hz, ?_⟩
    intro v
    simp only [Finset.sum_empty]
    have hZero : E.bounded (0 : ℝ → ℂ) = 0 :=
      norm_le_zero_iff.mp (boundedNorm E hz le_rfl (fun x => by simp))
    exact DFunLike.congr_fun hZero v
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨bbAdd (hf i) ih.1, fun v => ?_⟩
    rw [boundedAdd E (hf i) ih.1, ih.2]

/-- The exact finite energy partition resolves the sharp clip and supplies its
square norm, without a spectrum discretization or a replacement of the clip. -/
theorem wickVertexDyadic_energyBin_resolution {H : Hilbert} (E : Spectrum H)
    {w e D : ℝ} (hw : 0 < w) (he : 0 ≤ e) {M : ℕ} (hM : D < w*M)
    (v : H.E) :
    (∑ j ∈ Finset.range M, E.P (wickVertexDyadic_energyBin w e D j) v) = E.P (Icc e D) v ∧
    (∑ j ∈ Finset.range M, ‖E.P (wickVertexDyadic_energyBin w e D j) v‖^2) =
      ‖E.P (Icc e D) v‖^2 := by
  let U (j : ℕ) := wickVertexDyadic_energyBin w e D j
  have hU (j : ℕ) : MeasurableSet (U j) := wickVertexDyadic_energyBin_measurable _ _ _ j
  have hSym : (∑ j ∈ Finset.range M, ind (U j)) = ind (Icc e D) := by
    ext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ Icc e D
    · let j := ⌊x/w⌋₊
      have hFloor := Nat.floor_le (div_nonneg (he.trans hx.1) hw.le)
      have hjM : j ∈ Finset.range M := Finset.mem_range.mpr (Nat.cast_lt.mp
        (hFloor.trans_lt ((div_lt_iff₀ hw).mpr (by linarith [hx.2]))))
      rw [Finset.sum_eq_single_of_mem j hjM]
      · have hj : x ∈ U j := (wickVertexDyadic_energyBin_mem_iff hw hx he j).mpr rfl
        exact (indicator_of_mem hj _).trans (indicator_of_mem hx _).symm
      · intro k _ hk
        have hn : x ∉ U k := fun hk' => hk ((wickVertexDyadic_energyBin_mem_iff hw hx he k).mp hk').symm
        exact indicator_of_notMem hn _
    · rw [show ind (Icc e D) x = 0 from indicator_of_notMem hx _]
      exact Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hj : x ∈ U j => hx hj.1) _
  have hP : (∑ j ∈ Finset.range M, E.P (U j) v) = E.P (Icc e D) v := by
    simp_rw [← boundedInd E (hU _)]
    rw [← (wickVertexDyadic_bounded_finsetSum E (Finset.range M) (fun j => ind (U j))
      (fun j => indBB (hU j))).2 v, hSym, boundedInd E measurableSet_Icc]
  refine ⟨hP, Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_sum]
  change (∑ j ∈ Finset.range M, ((‖E.P (U j) v‖^2 : ℝ) : ℂ)) =
    ((‖E.P (Icc e D) v‖^2 : ℝ) : ℂ)
  calc
    _ = ∑ j ∈ Finset.range M, ⟪v, E.P (U j) v⟫_ℂ := Finset.sum_congr rfl fun j _ =>
      ((fromSpectral E).toEvents.expect (hU j) v).symm
    _ = _ := by
      rw [← inner_sum, hP]
      exact (fromSpectral E).toEvents.expect measurableSet_Icc v

end QG.Scalar.Fields
