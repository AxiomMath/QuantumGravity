import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPackets

/-! Finite radial receipt grids with positive support gaps and vanishing plateau loss. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Binding

/-- The offset gives every stage the strict relative width bound needed by a receipt span. -/
def receiptGridScale (n : ℕ) : ℕ := n + 100

def receiptGridCount (n : ℕ) : ℕ := receiptGridScale n ^ 3

def receiptGridStart (n : ℕ) : ℝ := (receiptGridScale n : ℝ)⁻¹

def receiptGridPitch (n : ℕ) : ℝ := ((receiptGridScale n : ℝ) ^ 2)⁻¹

def receiptGridTransition (n : ℕ) : ℝ := receiptGridPitch n / (receiptGridScale n : ℝ) ^ 2

def receiptGridPeriod (n : ℕ) : ℝ := receiptGridPitch n - 2 * receiptGridTransition n

def receiptGridPoint (n j : ℕ) : ℝ := receiptGridStart n + (j : ℝ) * receiptGridPitch n

private theorem receiptGridScale_ge (n : ℕ) : (100 : ℝ) ≤ receiptGridScale n := by
  exact_mod_cast (show 100 ≤ receiptGridScale n by simp [receiptGridScale])

private theorem receiptGridScale_pos (n : ℕ) : 0 < (receiptGridScale n : ℝ) :=
  (by norm_num : (0 : ℝ) < 100).trans_le (receiptGridScale_ge n)

theorem receiptGridCount_pos (n : ℕ) : 0 < receiptGridCount n := by
  unfold receiptGridCount receiptGridScale
  positivity

theorem receiptGridStart_pos (n : ℕ) : 0 < receiptGridStart n :=
  inv_pos.mpr (receiptGridScale_pos n)

theorem receiptGridPitch_pos (n : ℕ) : 0 < receiptGridPitch n :=
  inv_pos.mpr (pow_pos (receiptGridScale_pos n) _)

theorem receiptGridTransition_pos (n : ℕ) : 0 < receiptGridTransition n :=
  div_pos (receiptGridPitch_pos n) (pow_pos (receiptGridScale_pos n) _)

private theorem receiptGridTransition_three_lt (n : ℕ) :
    3 * receiptGridTransition n < receiptGridPitch n := by
  have hm := receiptGridScale_ge n
  have hm₂ : (3 : ℝ) < (receiptGridScale n : ℝ) ^ 2 := by nlinarith
  rw [receiptGridTransition, ← mul_div_assoc, div_lt_iff₀ (pow_pos (receiptGridScale_pos n) _)]
  rw [mul_comm 3]
  exact mul_lt_mul_of_pos_left hm₂ (receiptGridPitch_pos n)

theorem receiptGridTransition_lt_period (n : ℕ) : receiptGridTransition n < receiptGridPeriod n := by
  unfold receiptGridPeriod
  linarith [receiptGridTransition_three_lt n]

theorem receiptGridPeriod_pos (n : ℕ) : 0 < receiptGridPeriod n :=
  (receiptGridTransition_pos n).trans (receiptGridTransition_lt_period n)

theorem receiptGridPoint_mono (n : ℕ) : Monotone (receiptGridPoint n) := by
  intro i j hij
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (receiptGridPitch_pos n).le)

@[simp] theorem receiptGridPoint_zero (n : ℕ) : receiptGridPoint n 0 = receiptGridStart n := by
  simp [receiptGridPoint]

theorem receiptGridPoint_succ (n j : ℕ) :
    receiptGridPoint n (j + 1) = receiptGridPoint n j + receiptGridPitch n := by
  simp only [receiptGridPoint, Nat.cast_add, Nat.cast_one]
  ring

theorem receiptGridPoint_last (n : ℕ) :
    receiptGridPoint n (receiptGridCount n) = receiptGridStart n + (receiptGridScale n : ℝ) := by
  simp only [receiptGridPoint, receiptGridCount, Nat.cast_pow, receiptGridPitch]
  field_simp [(receiptGridScale_pos n).ne']

private theorem receiptGridPoint_ge_start (n j : ℕ) : receiptGridStart n ≤ receiptGridPoint n j := by
  simpa only [receiptGridPoint_zero] using receiptGridPoint_mono n (Nat.zero_le j)

private theorem receiptGridPoint_pos (n j : ℕ) : 0 < receiptGridPoint n j :=
  (receiptGridStart_pos n).trans_le (receiptGridPoint_ge_start n j)

/-- The open canonical band closes to the support of its actual smooth packet. -/
def receiptGridBand (n : ℕ) (i : Fin (receiptGridCount n)) : Null.Band where
  center := receiptGridPoint n i + (receiptGridPeriod n + receiptGridTransition n) / 2
  width := (receiptGridPeriod n + receiptGridTransition n) / 2
  inside := ⟨by positivity [receiptGridPeriod_pos n, receiptGridTransition_pos n],
    lt_add_of_pos_left _ (receiptGridPoint_pos n i)⟩

@[simp] theorem receiptGridBand_A (n : ℕ) (i : Fin (receiptGridCount n)) :
    (receiptGridBand n i).A = receiptGridPoint n i := by
  simp [receiptGridBand, Null.Band.A]

@[simp] theorem receiptGridBand_B (n : ℕ) (i : Fin (receiptGridCount n)) :
    (receiptGridBand n i).B = receiptGridPoint n i + receiptGridPeriod n + receiptGridTransition n := by
  simp only [receiptGridBand, Null.Band.B]
  ring

theorem receiptGridBand_width (n : ℕ) (i : Fin (receiptGridCount n)) :
    (receiptGridBand n i).B - (receiptGridBand n i).A = receiptGridPitch n - receiptGridTransition n := by
  simp only [receiptGridBand_B, receiptGridBand_A, receiptGridPeriod]
  ring

/-- All tiles of a stage share the same packet period and translate spacing. -/
def receiptGridPackets (n : ℕ) (i : Fin (receiptGridCount n)) : BH.BandPackets :=
  receiptBandPackets (receiptGridPoint_pos n i) (receiptGridTransition_pos n)
    (receiptGridTransition_lt_period n).le

@[simp] theorem receiptGridPackets_sep (n : ℕ) (i : Fin (receiptGridCount n)) :
    (receiptGridPackets n i).sep = 2 * Real.pi / receiptGridPeriod n := rfl

theorem receiptGridPackets_tsupport (n : ℕ) (i : Fin (receiptGridCount n)) :
    tsupport (receiptGridPackets n i).g = Icc (receiptGridBand n i).A (receiptGridBand n i).B := by
  rw [receiptGridPackets, receiptBandPackets_tsupport, receiptGridBand_A, receiptGridBand_B]

theorem receiptGridPackets_tsupport_eq_closure (n : ℕ) (i : Fin (receiptGridCount n)) :
    tsupport (receiptGridPackets n i).g = closure (receiptGridBand n i).range := by
  rw [receiptGridPackets_tsupport, Null.Band.range, closure_Ioo]
  have h := (receiptGridBand n i).inside.1
  unfold Null.Band.A Null.Band.B
  linarith

theorem receiptGridPackets_support_endpoints (n : ℕ) (i : Fin (receiptGridCount n)) :
    sInf (tsupport (receiptGridPackets n i).g) = (receiptGridBand n i).A ∧
      sSup (tsupport (receiptGridPackets n i).g) = (receiptGridBand n i).B := by
  rw [receiptGridPackets, receiptGridBand_A, receiptGridBand_B]
  exact receiptBandPackets_support_endpoints _ _ _

theorem receiptGrid_adjacent_gap (n i : ℕ) :
    receiptGridPoint n (i + 1) - (receiptGridPoint n i + receiptGridPeriod n + receiptGridTransition n) =
      receiptGridTransition n := by
  rw [receiptGridPoint_succ, receiptGridPeriod]
  ring

theorem receiptGrid_support_gap (n : ℕ) {i j : Fin (receiptGridCount n)} (hij : i < j) :
    (receiptGridBand n i).B + receiptGridTransition n ≤ (receiptGridBand n j).A := by
  have h := receiptGridPoint_mono n (Nat.succ_le_of_lt (show (i : ℕ) < j from hij))
  rw [receiptGridBand_A, receiptGridBand_B]
  linarith [receiptGrid_adjacent_gap n i]

theorem receiptGrid_supports_disjoint (n : ℕ) :
    Pairwise fun i j : Fin (receiptGridCount n) =>
      Disjoint (tsupport (receiptGridPackets n i).g) (tsupport (receiptGridPackets n j).g) := by
  have hleft (i j : Fin (receiptGridCount n)) (hij : i < j) :
      Disjoint (tsupport (receiptGridPackets n i).g) (tsupport (receiptGridPackets n j).g) := by
    rw [receiptGridPackets_tsupport, receiptGridPackets_tsupport]
    have h := receiptGrid_support_gap n hij
    have he := receiptGridTransition_pos n
    exact Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.2, hy.1]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hleft i j hij
  · exact (hleft j i hji).symm

/-- Full widths have an inverse-stage bound relative to their positive starts. -/
theorem receiptGrid_relative_width (n : ℕ) (i : Fin (receiptGridCount n)) :
    ((receiptGridBand n i).B - (receiptGridBand n i).A) / (receiptGridBand n i).A ≤
      receiptGridStart n := by
  rw [receiptGridBand_width, receiptGridBand_A]
  apply (div_le_iff₀ (receiptGridPoint_pos n i)).2
  have hcap : receiptGridPitch n = receiptGridStart n ^ 2 := by
    rw [receiptGridPitch, receiptGridStart, inv_pow]
  calc
    _ ≤ receiptGridPitch n := sub_le_self _ (receiptGridTransition_pos n).le
    _ ≤ _ := by
      rw [hcap, pow_two]
      exact mul_le_mul_of_nonneg_left (receiptGridPoint_ge_start n i) (receiptGridStart_pos n).le

theorem receiptGrid_width_lt_charge (n : ℕ) (i : Fin (receiptGridCount n)) :
    (receiptGridBand n i).B - (receiptGridBand n i).A < (receiptGridBand n i).A / 50 := by
  have hr := receiptGrid_relative_width n i
  have ha : 0 < (receiptGridBand n i).A := by rw [receiptGridBand_A]; exact receiptGridPoint_pos n i
  have hs : receiptGridStart n < 1 / 50 := by
    exact ((inv_le_inv₀ (receiptGridScale_pos n) (by norm_num : (0 : ℝ) < 100)).2
      (receiptGridScale_ge n)).trans_lt (by norm_num)
  have h := (div_lt_iff₀ ha).1 (hr.trans_lt hs)
  linarith

/-- The closed plateau lies strictly inside the open radial band. -/
def receiptGridPlateau (n : ℕ) (i : Fin (receiptGridCount n)) : Set ℝ :=
  Icc (receiptGridPoint n i + receiptGridTransition n) (receiptGridPoint n i + receiptGridPeriod n)

def receiptGridPlateaux (n : ℕ) : Set ℝ := ⋃ i : Fin (receiptGridCount n), receiptGridPlateau n i

theorem receiptGridPlateau_subset_band (n : ℕ) (i : Fin (receiptGridCount n)) :
    receiptGridPlateau n i ⊆ (receiptGridBand n i).range := by
  intro k hk
  change _ < k ∧ k < _
  rw [receiptGridBand_A, receiptGridBand_B]
  exact ⟨lt_of_lt_of_le (lt_add_of_pos_right _ (receiptGridTransition_pos n)) hk.1,
    lt_of_le_of_lt hk.2 (lt_add_of_pos_right _ (receiptGridTransition_pos n))⟩

theorem receiptGridPlateaux_subset_bands (n : ℕ) :
    receiptGridPlateaux n ⊆ ⋃ i : Fin (receiptGridCount n), (receiptGridBand n i).range := by
  exact iUnion_mono (receiptGridPlateau_subset_band n)

theorem receiptGridPackets_weight (n : ℕ) (i : Fin (receiptGridCount n)) :
    2 * Real.pi / (receiptGridPackets n i).sep = receiptGridPeriod n := by
  rw [receiptGridPackets_sep]
  field_simp [Real.pi_ne_zero, (receiptGridPeriod_pos n).ne']

theorem receiptGridPackets_density_le (n : ℕ) (i : Fin (receiptGridCount n)) (k : ℝ) :
    (receiptGridPackets n i).g k ^ 2 * (2 * Real.pi / (receiptGridPackets n i).sep) ≤ 1 := by
  rw [receiptGridPackets_weight]
  exact receiptPacketProfile_density_le (receiptGridPeriod_pos n) k

theorem receiptGridPackets_density_plateau (n : ℕ) (i : Fin (receiptGridCount n)) {k : ℝ}
    (hk : k ∈ receiptGridPlateau n i) :
    (receiptGridPackets n i).g k ^ 2 * (2 * Real.pi / (receiptGridPackets n i).sep) = 1 := by
  rw [receiptGridPackets_weight]
  change receiptPacketProfile (receiptGridPoint n i) (receiptGridPeriod n) (receiptGridTransition n) k ^ 2 *
    receiptGridPeriod n = 1
  have hd := receiptGridPeriod_pos n
  rw [receiptPacketProfile_plateau (receiptGridTransition_pos n) hk, inv_pow, Real.sq_sqrt hd.le,
    inv_mul_cancel₀ hd.ne']

private theorem receiptGrid_cell_cover (n N : ℕ) {k : ℝ}
    (hk : k ∈ Ico (receiptGridPoint n 0) (receiptGridPoint n N)) :
    ∃ j : Fin N, k ∈ Ico (receiptGridPoint n j) (receiptGridPoint n ((j : ℕ) + 1)) := by
  induction N with
  | zero => exact (not_lt_of_ge hk.1 hk.2).elim
  | succ N ih =>
    by_cases h : k < receiptGridPoint n N
    · obtain ⟨j, hj⟩ := ih ⟨hk.1, h⟩
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last N, le_of_not_gt h, hk.2⟩

private def receiptGridMargins (n : ℕ) (i : Fin (receiptGridCount n)) : Set ℝ :=
  Icc (receiptGridPoint n i) (receiptGridPoint n i + receiptGridTransition n) ∪
    Icc (receiptGridPoint n i + receiptGridPeriod n) (receiptGridPoint n ((i : ℕ) + 1))

private theorem receiptGridMargins_compact (n : ℕ) (i : Fin (receiptGridCount n)) :
    IsCompact (receiptGridMargins n i) := isCompact_Icc.union isCompact_Icc

private theorem receiptGridMargins_length (n : ℕ) (i : Fin (receiptGridCount n)) :
    volume.real (receiptGridMargins n i) ≤ 3 * receiptGridTransition n := by
  let a := receiptGridPoint n i
  refine (measureReal_union_le (Icc a (a + receiptGridTransition n))
    (Icc (a + receiptGridPeriod n) (receiptGridPoint n ((i : ℕ) + 1)))).trans ?_
  rw [Real.volume_real_Icc, Real.volume_real_Icc, receiptGridPoint_succ]
  change max (a + receiptGridTransition n - a) 0 +
    max (a + receiptGridPitch n - (a + receiptGridPeriod n)) 0 ≤ _
  rw [show a + receiptGridTransition n - a = receiptGridTransition n by ring,
    show a + receiptGridPitch n - (a + receiptGridPeriod n) = 2 * receiptGridTransition n by
      rw [receiptGridPeriod]; ring,
    max_eq_left (receiptGridTransition_pos n).le, max_eq_left (by positivity [receiptGridTransition_pos n])]
  linarith

private theorem receiptGrid_missed_subset_margins (n : ℕ) {u v : ℝ}
    (hu : receiptGridPoint n 0 ≤ u) (hv : v < receiptGridPoint n (receiptGridCount n)) :
    Icc u v \ receiptGridPlateaux n ⊆ ⋃ i : Fin (receiptGridCount n), receiptGridMargins n i := by
  intro k hk
  obtain ⟨i, hi⟩ := receiptGrid_cell_cover n (receiptGridCount n)
    ⟨hu.trans hk.1.1, hk.1.2.trans_lt hv⟩
  have hm : k ∉ receiptGridPlateau n i := fun h => hk.2 (mem_iUnion.mpr ⟨i, h⟩)
  refine mem_iUnion.mpr ⟨i, ?_⟩
  by_cases hl : k ≤ receiptGridPoint n i + receiptGridTransition n
  · exact Or.inl ⟨hi.1, hl⟩
  · have hr : receiptGridPoint n i + receiptGridPeriod n ≤ k := by
      by_contra! h
      exact hm ⟨(le_of_not_ge hl), h.le⟩
    exact Or.inr ⟨hr, hi.2.le⟩

private theorem receiptGrid_total_transition (n : ℕ) :
    (receiptGridCount n : ℝ) * receiptGridTransition n = receiptGridStart n := by
  simp only [receiptGridCount, Nat.cast_pow, receiptGridTransition, receiptGridPitch, receiptGridStart]
  field_simp [(receiptGridScale_pos n).ne']

/-- Any compact interval inside the stage misses at most three times the stage start. -/
theorem receiptGrid_missed_plateaux (n : ℕ) {u v : ℝ}
    (hu : receiptGridPoint n 0 ≤ u) (hv : v < receiptGridPoint n (receiptGridCount n)) :
    volume.real (Icc u v \ receiptGridPlateaux n) ≤ 3 * receiptGridStart n := by
  have hs : IsCompact (⋃ i : Fin (receiptGridCount n), receiptGridMargins n i) :=
    isCompact_iUnion (receiptGridMargins_compact n)
  calc
    _ ≤ volume.real (⋃ i : Fin (receiptGridCount n), receiptGridMargins n i) :=
      measureReal_mono (receiptGrid_missed_subset_margins n hu hv) hs.measure_lt_top.ne
    _ ≤ ∑ i : Fin (receiptGridCount n), volume.real (receiptGridMargins n i) :=
      measureReal_iUnion_fintype_le (receiptGridMargins n)
    _ ≤ ∑ _ : Fin (receiptGridCount n), 3 * receiptGridTransition n :=
      Finset.sum_le_sum fun i _ => receiptGridMargins_length n i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, receiptGrid_total_transition]

/-- Quantitative exhaustion on the fixed positive compact window `[1/b,b]`. -/
theorem receiptGrid_missed_window (n : ℕ) {b : ℝ} (hb : 1 < b)
    (hstage : b ≤ (receiptGridScale n : ℝ)) :
    volume.real (Icc (1 / b) b \ receiptGridPlateaux n) ≤ 3 * receiptGridStart n := by
  apply receiptGrid_missed_plateaux
  · rw [receiptGridPoint_zero, receiptGridStart, one_div]
    exact (inv_le_inv₀ (receiptGridScale_pos n) (by linarith)).2 hstage
  · rw [receiptGridPoint_last]
    exact hstage.trans_lt (lt_add_of_pos_left _ (receiptGridStart_pos n))

private theorem receiptGridScale_tendsto_atTop :
    Tendsto (fun n => (receiptGridScale n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 100)

theorem receiptGridStart_tendsto_zero : Tendsto receiptGridStart atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp receiptGridScale_tendsto_atTop

theorem receiptGrid_relative_width_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i : Fin (receiptGridCount n),
      ((receiptGridBand n i).B - (receiptGridBand n i).A) / (receiptGridBand n i).A < δ :=
  (receiptGridStart_tendsto_zero.eventually_lt_const hδ).mono fun n hn i =>
    (receiptGrid_relative_width n i).trans_lt hn

theorem receiptGrid_width_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i : Fin (receiptGridCount n), (receiptGridBand n i).width < δ := by
  have hp : Tendsto receiptGridPitch atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((receiptGridScale n : ℝ) ^ 2)⁻¹) atTop (𝓝 0)
    simpa only [receiptGridStart, inv_pow, zero_pow (by decide : 2 ≠ 0)] using
      receiptGridStart_tendsto_zero.pow 2
  filter_upwards [hp.eventually_lt_const hδ] with n hn i
  have hpositive := receiptGridPitch_pos n
  have he := receiptGridTransition_pos n
  change (receiptGridPitch n - 2 * receiptGridTransition n + receiptGridTransition n) / 2 < δ
  linarith

theorem receiptGrid_missed_window_tendsto_zero {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n => volume.real (Icc (1 / b) b \ receiptGridPlateaux n)) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun n => 3 * receiptGridStart n)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ?_
  · filter_upwards [receiptGridScale_tendsto_atTop.eventually (eventually_ge_atTop b)] with n hn
    exact receiptGrid_missed_window n hb hn
  · simpa only [mul_zero] using receiptGridStart_tendsto_zero.const_mul 3

end QG.Scalar.Binding
