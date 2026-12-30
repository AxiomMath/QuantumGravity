import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingThreshold
import QG.Canonical.BlackHoles.ClockChart

/-! Cross-level orthogonality on the original opening via disjoint calibrated
charge reads. The auxiliary sector count separates different fourth powers. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFillingOpening

open PhysicalFillingGeometry PhysicalLargeFilling PhysicalFillingThreshold
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget_charge)

variable {c : Constants} {x : Realized c} {b : Radius} (p : Body.Calibration b)

private def levelCut (q : ℕ) (m Δ : ℝ) : Set ℝ :=
  {e | |Body.charge p true (scale q * e) - m| < Δ/3}

private theorem levelCut_open (q : ℕ) (m Δ : ℝ) : IsOpen (levelCut p q m Δ) := by
  have hc : Continuous (fun e : ℝ => Body.charge p true (scale q * e)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
      (fun _ => Or.inr (by norm_num)))
  exact isOpen_Iio.preimage (hc.sub continuous_const).abs

private theorem levelCut_disjoint {q : ℕ} {m m' Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : Δ ≤ |m - m'|) : Disjoint (levelCut p q m Δ) (levelCut p q m' Δ) := by
  rw [Set.disjoint_left]
  intro E h h'
  change |Body.charge p true (scale q * E) - m| < Δ/3 at h
  change |Body.charge p true (scale q * E) - m'| < Δ/3 at h'
  have he : m - m' = -(Body.charge p true (scale q * E) - m) +
      (Body.charge p true (scale q * E) - m') := by ring
  have ht : |m-m'| ≤ |Body.charge p true (scale q * E) - m| +
      |Body.charge p true (scale q * E) - m'| := by
    rw [he]
    simpa only [abs_neg] using abs_add_le (-(Body.charge p true (scale q * E) - m))
      (Body.charge p true (scale q * E) - m')
  linarith only [ht, h, h', hΔ, hgap]

/-- A single family on all supplied discrete levels, with exact complex
orthogonality across levels and within each level. -/
theorem family_on_mesh (x : Realized c) {ι : Type*} (m : ι → ℝ) (N : ι → ℕ)
    {τ C Δ : ℝ} (hC : 0 < C) (hΔ : 0 < Δ) (hm : ∀ i, 0 < m i)
    (hgap : ∀ i j, i ≠ j → Δ ≤ |m i - m j|)
    (hR : ∀ i, ∃ q : ℕ, Room p (m i) C q) :
    ∃ v : (i : ι) → Fin (N i) → x.H.E,
      (∀ i j, BodyPlacement.Filling x p (m i) τ C (v i j)) ∧
      (∀ i (j k : Fin (N i)), ⟪v i j, v i k⟫_ℂ = if j = k then 1 else 0) ∧
      ∀ i i', i ≠ i' → ∀ j j', ⟪v i j, v i' j'⟫_ℂ = 0 := by
  choose q R using hR
  let U (i : ι) := admissible p (q i) (m i) (width (m i) τ C) ∩ levelCut p (q i) (m i) Δ
  have hUo i : IsOpen (U i) :=
    (admissible_open p (q i) (m i) _).inter (levelCut_open p (q i) (m i) Δ)
  have hUne i : (U i).Nonempty := by
    refine ⟨target p (m i), ⟨(R i).targetInside, ?_⟩, ?_⟩
    · have hw : 0 < width (m i) τ C := half_pos (mul_pos hC (Real.rpow_pos_of_pos (hm i) _))
      simpa only [sub_self, abs_zero] using hw
    · have hA : 0 < scale (q i) := pow_pos (Nat.cast_pos.mpr (R i).bands.pos) _
      change |Body.charge p true (scale (q i) * target p (m i)) - m i| < Δ/3
      have hPrice := priceTarget_charge p true (hm i) ((R i).scale_eq ▸ hA)
      change Body.charge p true (BodyPlacement.nearestScale (m i) * target p (m i)) = m i at hPrice
      rw [(R i).scale_eq, hPrice, sub_self, abs_zero]
      exact div_pos hΔ (by norm_num)
  have hF i := family_in_open x p (R i) (hm i) hC (N := N i) (hUo i) (hUne i) inter_subset_left
  choose V v hV _ hGram using hF
  refine ⟨v, fun i j => (hV i j).2.2.2.filled, hGram, ?_⟩
  intro i i' hne j j'
  apply Column.inner_eq_zero x p (hV i j).2.2.2 (hV i' j').2.2.2
  by_cases hs : q i = q i'
  · apply Or.inr
    have hdisj := levelCut_disjoint p (q := q i) hΔ (hgap i i' hne)
    apply hdisj.mono ((hV i j).2.2.1.trans inter_subset_right)
    simpa only [hs] using ((hV i' j').2.2.1.trans (inter_subset_right :
      U i' ⊆ levelCut p (q i') (m i') Δ))
  · exact Or.inl hs

private theorem spacing_le_level_gap {s : QG.ScalarModel.BH.IdleLaw.Setting} {i j : ℕ}
    (hspacing : 0 ≤ spacing s) (hne : i ≠ j) :
    spacing s ≤ |IdleLaw.mass s i - IdleLaw.mass s j| := by
  simp only [IdleLaw.mass, ← sub_mul, abs_mul, abs_of_nonneg hspacing]
  have hunit : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt h)
      rw [abs_of_nonneg (by linarith)]
      linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hunit hspacing

variable {w : Field x} {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : QG.Canonical.BH.System w f J F}

abbrev HighLevel (s : QG.ScalarModel.BH.IdleLaw.Setting) :=
  {i : ℕ // threshold s < IdleLaw.mass s i}

structure GramColumns (H : Hilbert) (ι : Type*) (rank : ι → ℕ) (test : ι → H.E → Prop) where
  column : (i : ι) → Fin (rank i) → H.E
  filling : ∀ i j, test i (column i j)
  same : ∀ (i : ι) (j k : Fin (rank i)), ⟪column i j, column i k⟫_ℂ =
    if j = k then 1 else 0
  distinct : ∀ (i i' : ι), i ≠ i' → ∀ j j', ⟪column i j, column i' j'⟫_ℂ = 0

abbrev FillingAxes {s : QG.ScalarModel.BH.IdleLaw.Setting}
    (P : QG.Canonical.BH.IdleLaw.Opening B s) (τ C : ℝ) :=
  GramColumns x.H (HighLevel s) (fun i => dimension P.d i.1)
    (fun i => BodyPlacement.Filling x p (IdleLaw.mass s i.1) τ C)

/-- The original opening has one orthonormal filling family above its
threshold once that threshold exceeds a uniform physical mass floor. -/
theorem opening_families {C : ℝ} (hC : 11 ≤ C) :
    ∃ M > (0 : ℝ), ∀ {s : QG.ScalarModel.BH.IdleLaw.Setting}
      (P : QG.Canonical.BH.IdleLaw.Opening B s) (τ : ℝ), 0 < spacing s → M ≤ threshold s →
      Nonempty (FillingAxes p P τ C) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_room p hC)
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro s P τ hsp hHigh
  let price (i : HighLevel s) := IdleLaw.mass s i.1
  let rank (i : HighLevel s) := dimension P.d i.1
  have hprice (i : HighLevel s) : 0 < price i :=
    (zero_lt_one.trans_le (le_max_right _ _)).trans (hHigh.trans_lt i.2)
  have hgap (i i' : HighLevel s) (hi : i ≠ i') : spacing s ≤ |price i - price i'| :=
    spacing_le_level_gap hsp.le (fun h => hi (Subtype.ext h))
  have hroom (i : HighLevel s) : ∃ q : ℕ, Room p (price i) C q :=
    hM (price i) ((le_max_left _ _).trans (hHigh.trans i.2.le))
  obtain ⟨v, hv, hs, hd⟩ := family_on_mesh p x price rank (τ := τ)
    (by linarith : 0 < C) hsp hprice hgap hroom
  exact ⟨⟨v, hv, hs, hd⟩⟩

end QG.Scalar.Microscopic.PhysicalFillingOpening
