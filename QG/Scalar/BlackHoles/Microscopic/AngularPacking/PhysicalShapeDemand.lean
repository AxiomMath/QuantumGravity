import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialSpectrum
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedRadialBins
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonDyadColours
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeGrid

/-! The finite demand for live and spent polygon shape packets on one dyad. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 reserve)
open QG.Canonical.BH.IdleLaw (Live)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalShapeDemand

open private settingRadix activeKey_setting_addresses_lt eventually_setting_step
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode

private theorem dyad_pos (j : ℕ) : 0 < r j := by unfold r; positivity
private theorem dyad_one_le (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num)

/-- The restricted column count is the dimension of the span of the
original keys cut to the bin in complex Lebesgue L². -/
theorem binColumns_size_le {s : IdleLaw.Setting} (h : PackedRadialBins.Margin s) {n : ℕ}
    (key : Fin n → Wave) (hkey : ∀ i, MemLp (key i) 2 volume) (j : Fin (PackedRadialBins.bins s)) :
    (PackedRadialBins.binColumns h key hkey j).size ≤ n := by
  change Module.finrank ℂ (PackedRadialBins.restrictedSpan (PackedRadialBins.interval s j)
    measurableSet_Ico key hkey) ≤ n
  exact (finrank_range_le_card (R := ℂ) (fun i =>
    PackedRadialBins.restrictedKey (PackedRadialBins.interval s j) measurableSet_Ico
      (key i) (hkey i))).trans_eq (Fintype.card_fin n)

/-- The dependent index of the actual canonical restricted radial basis. -/
abbrev BinLabel {s : IdleLaw.Setting} (h : PackedRadialBins.Margin s) (K : PackedRadialKeys s) :=
  Σ j : Fin (PackedRadialBins.bins s), Fin
    (PackedRadialBins.binColumns h (fun i => (K.vector i : Wave)) (fun i => Lp.memLp (K.vector i)) j).size

/-- Sum the dimensions of all restricted bins, without assuming they
have equal rank. -/
theorem binLabel_card_le {s : IdleLaw.Setting} (h : PackedRadialBins.Margin s) (K : PackedRadialKeys s) :
    Fintype.card (BinLabel h K) ≤ PackedRadialBins.bins s * K.n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (PackedRadialBins.bins s), K.n :=
      Finset.sum_le_sum fun j _ => binColumns_size_le h _ _ j
    _ = _ := by simp

private theorem bins_le {s : IdleLaw.Setting} (h : PackedRadialBins.Margin s)
    (hreserve : reserve s ≤ 6 * r s.1) :
    (PackedRadialBins.bins s : ℝ) ≤ 18 * r s.1 ^ (3 / 2 : ℝ) := by
  have hδ : 0 < PackedRadialBins.resolution s := Real.rpow_pos_of_pos (dyad_pos s.1) _
  have hsmall := PackedRadialBins.small h
  have h := mul_le_mul_of_nonneg_left hsmall.1.1 (Nat.cast_nonneg (PackedRadialBins.bins s))
  rw [hsmall.2] at h
  have hbin : (PackedRadialBins.bins s : ℝ) ≤ 3 * reserve s / PackedRadialBins.resolution s := by
    apply (le_div_iff₀ hδ).mpr
    linarith only [h, show (PackedRadialBins.bins s : ℝ) * (PackedRadialBins.resolution s / 2) =
      PackedRadialBins.bins s * PackedRadialBins.resolution s / 2 by ring]
  calc
    _ ≤ (18 * r s.1) / PackedRadialBins.resolution s :=
      hbin.trans (div_le_div_of_nonneg_right (by linarith only [hreserve]) hδ.le)
    _ = _ := by
      have hpow : r s.1 * r s.1 ^ (1 / 2 : ℝ) = r s.1 ^ (3 / 2 : ℝ) := by
        calc
          _ = r s.1 ^ (1 : ℝ) * r s.1 ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add (dyad_pos s.1)]; norm_num
      rw [PackedRadialBins.resolution, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
        Real.rpow_neg (dyad_pos s.1).le (1 / 2), div_inv_eq_mul, mul_assoc, hpow]

/-- The actual sum of canonical radial column dimensions on a setting
with the dyadic reserve bound. -/
theorem binLabel_card_le_dyad {s : IdleLaw.Setting} (h : PackedRadialBins.Margin s)
    (K : PackedRadialKeys s) (hreserve : reserve s ≤ 6 * r s.1) :
    (Fintype.card (BinLabel h K) : ℝ) ≤ 324 * r s.1 ^ (13 / 2 : ℝ) := by
  have hrank : (K.n : ℝ) ≤ 18 * r s.1 ^ 5 := by
    calc
      _ ≤ 3 * r s.1 ^ 4 * reserve s / Real.pi := K.rank
      _ ≤ 3 * r s.1 ^ 4 * reserve s :=
        div_le_self (by positivity [PackedRadialBins.reserve_pos h]) (by linarith [Real.pi_gt_three])
      _ ≤ 18 * r s.1 ^ 5 := calc
        _ ≤ 3 * r s.1 ^ 4 * (6 * r s.1) := mul_le_mul_of_nonneg_left hreserve (by positivity)
        _ = _ := by ring
  calc
    _ ≤ (PackedRadialBins.bins s : ℝ) * K.n := by exact_mod_cast binLabel_card_le h K
    _ ≤ (18 * r s.1 ^ (3 / 2 : ℝ)) * (18 * r s.1 ^ 5) :=
      mul_le_mul (bins_le h hreserve) hrank (Nat.cast_nonneg _) (by positivity [dyad_pos s.1])
    _ = _ := by
      rw [← Real.rpow_natCast (r s.1) 5, mul_mul_mul_comm, ← Real.rpow_add (dyad_pos s.1)]
      norm_num

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The actual live keys of the clock system on exactly one dyad. -/
abbrev LiveKey (B : QG.Canonical.BH.System w f J F) (j : ℕ) := {l : Live B // l.val.1 = j}

/-- Use the original mixed-radix code, with the sharper radix-square bound
that follows from the checked two address estimates. -/
def liveKeyEmbedding {j : ℕ} (hζ : 0 < B.clock.s.ζ j) (hstep : (1 / 2 : ℝ) ≤ B.clock.s.ζ j * r j) :
    LiveKey B j ↪ Fin (settingRadix j ^ 2) where
  toFun l := ⟨partnerSettingCode B.clock.s l.val.val, by
    have hζ' : 0 < B.clock.s.ζ l.val.val.1 := l.property.symm ▸ hζ
    have hstep' : (1 / 2 : ℝ) ≤ B.clock.s.ζ l.val.val.1 * r l.val.val.1 := l.property.symm ▸ hstep
    obtain ⟨hn, hm⟩ := activeKey_setting_addresses_lt l.val.property hζ' hstep'
    have hcode : partnerSettingCode B.clock.s l.val.val < settingRadix l.val.val.1 ^ 2 := by
      unfold partnerSettingCode
      refine (Nat.add_lt_add_left hm _).trans_le ?_
      rw [← Nat.succ_mul, pow_two]
      exact Nat.mul_le_mul_right _ hn
    exact hcode.trans_le (le_of_eq (congrArg (fun k => settingRadix k ^ 2) l.property))⟩
  inj' := by
    intro l l' h
    apply Subtype.ext
    apply Subtype.ext
    refine partnerSettingCode_injective l.val.property l'.val.property
      (l.property.trans l'.property.symm) (l.property.symm ▸ hζ) (l.property.symm ▸ hstep) ?_
    exact Fin.val_eq_of_eq h

/-- The actual live-key set on a sufficiently fine mesh has cardinality
at most `16 * r j ^ 2`, uniformly in the system. -/
theorem liveKey_card_le {j : ℕ} [Fintype (LiveKey B j)]
    (hζ : 0 < B.clock.s.ζ j) (hstep : (1 / 2 : ℝ) ≤ B.clock.s.ζ j * r j) :
    (Fintype.card (LiveKey B j) : ℝ) ≤ 16 * r j ^ 2 := by
  have hradix : (settingRadix j : ℝ) ≤ 4 * r j := by
    rw [settingRadix, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ 3 * r j by positivity [dyad_pos j]), dyad_one_le j]
  have he := Fintype.card_le_of_embedding (liveKeyEmbedding hζ hstep)
  rw [Fintype.card_fin] at he
  calc
    _ ≤ (settingRadix j : ℝ) ^ 2 := by exact_mod_cast he
    _ ≤ (4 * r j) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hradix _
    _ = _ := by ring

/-- Spent dates run through `r j ^ 3` inclusively, with the canonical
`none` label for the vacancy. -/
abbrev Date (j : ℕ) := Option (Fin (⌊r j ^ 3⌋₊ + 1))

def dateValue {j : ℕ} (a : Date j) : Option ℕ := a.map Fin.val

theorem dateValue_some {j n : ℕ} (hn : (n : ℝ) ≤ r j ^ 3) :
    ∃ a : Date j, dateValue a = some n :=
  ⟨some ⟨n, Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity [dyad_pos j])).mpr hn)⟩, rfl⟩

theorem date_card_le (j : ℕ) : (Fintype.card (Date j) : ℝ) ≤ 3 * r j ^ 3 := by
  simp only [Date, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hfloor := Nat.floor_le (show 0 ≤ r j ^ 3 by positivity [dyad_pos j])
  have hpow : 1 ≤ r j ^ 3 := one_le_pow₀ (dyad_one_le j)
  linarith only [hfloor, hpow]

/-- All copies, both signed characters, the two live and three spent
axes, and the dependent radial indices for the entire dyad. -/
abbrev Label {j : ℕ} (copies : ℕ) (h : ∀ l : LiveKey B j, PackedRadialBins.Margin l.val.val)
    (K : ∀ l : LiveKey B j, PackedRadialKeys l.val.val) :=
  Fin copies × QG.Canonical.PartnerFrame.Signs ×
    (Σ l : LiveKey B j, (Fin 2 × BinLabel (h l) (K l)) ⊕ (Fin 3 × Date j))

/-- The actual finite shape demand grows as `r j ^ (17 / 2)` under the
sharper mixed-radix estimate. -/
theorem label_card_le {j : ℕ} [Fintype (LiveKey B j)] (copies : ℕ)
    (h : ∀ l : LiveKey B j, PackedRadialBins.Margin l.val.val)
    (K : ∀ l : LiveKey B j, PackedRadialKeys l.val.val)
    (hζ : 0 < B.clock.s.ζ j) (hstep : (1 / 2 : ℝ) ≤ B.clock.s.ζ j * r j)
    (hreserve : ∀ l : LiveKey B j, reserve l.val.val ≤ 6 * r j) :
    (Fintype.card (Label copies h K) : ℝ) ≤ 42048 * copies * r j ^ (17 / 2 : ℝ) := by
  have hdate : (Fintype.card (Date j) : ℝ) ≤ 3 * r j ^ (13 / 2 : ℝ) := by
    refine (date_card_le j).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast (r j) 3]
    exact Real.rpow_le_rpow_of_exponent_le (dyad_one_le j) (by norm_num)
  have hloc (l : LiveKey B j) :
      (Fintype.card ((Fin 2 × BinLabel (h l) (K l)) ⊕ (Fin 3 × Date j)) : ℝ) ≤
        657 * r j ^ (13 / 2 : ℝ) := by
    have hl := l.property
    have hBin := binLabel_card_le_dyad (h l) (K l) (hl.symm ▸ hreserve l)
    rw [hl] at hBin
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [hBin, hdate]
  let D (l : LiveKey B j) := (Fin 2 × BinLabel (h l) (K l)) ⊕ (Fin 3 × Date j)
  have hsum : (Fintype.card (Σ l, D l) : ℝ) ≤
      (Fintype.card (LiveKey B j) : ℝ) * (657 * r j ^ (13 / 2 : ℝ)) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : LiveKey B j, (657 * r j ^ (13 / 2 : ℝ)) := Finset.sum_le_sum fun l _ => hloc l
      _ = _ := by simp
  have hcount := hsum.trans (mul_le_mul_of_nonneg_right (liveKey_card_le (B := B) hζ hstep)
    (by positivity [dyad_pos j] : 0 ≤ 657 * r j ^ (13 / 2 : ℝ)))
  have hsigns : Fintype.card QG.Canonical.PartnerFrame.Signs = 4 := by decide
  change (Fintype.card (Fin copies × QG.Canonical.PartnerFrame.Signs × (Σ l, D l)) : ℝ) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, hsigns, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (copies : ℝ) * (4 * ((16 * r j ^ 2) * (657 * r j ^ (13 / 2 : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount (by norm_num)) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (r j) 2, Nat.cast_ofNat,
        show (16 * r j ^ (2 : ℝ)) * (657 * r j ^ (13 / 2 : ℝ)) =
          16 * 657 * (r j ^ (2 : ℝ) * r j ^ (13 / 2 : ℝ)) by ring,
        ← Real.rpow_add (dyad_pos j)]
      norm_num
      ring

/-- The literal cardinal inequality needed by the shape grid, with a
finite instance for the actual live-key subtype on each late dyad. -/
theorem eventually_label_card_le (hS : mesh B.clock.s) (copies : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∃ inst : Fintype (LiveKey B j),
      letI := inst
      ∀ (h : ∀ l : LiveKey B j, PackedRadialBins.Margin l.val.val)
        (K : ∀ l : LiveKey B j, PackedRadialKeys l.val.val),
        (Fintype.card (Label copies h K) : ℝ) ≤ 42048 * copies * r j ^ (21 / 2 : ℝ) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_setting_step B.clock.s hS,
    PhysicalPolygonDyadColours.eventually_live_reserve (B := B),
    hr.eventually_ge_atTop (Real.exp 1)] with j hstep hR hlog
  have hζ : 0 < B.clock.s.ζ j := (hS.2.2 j).1
  let e := liveKeyEmbedding (B := B) hζ hstep
  let _ : Fintype (LiveKey B j) := Fintype.ofInjective e e.injective
  refine ⟨inferInstance, fun h K => ?_⟩
  have hroot : 1 ≤ Real.sqrt (Real.log (r j)) := by
    have hlog' := (Real.log_le_log (Real.exp_pos 1) hlog)
    rw [Real.log_exp] at hlog'
    simpa using Real.sqrt_le_sqrt hlog'
  have hscale : PhysicalPolygonDyadColours.dyadScale j ≤ r j :=
    div_le_self (dyad_pos j).le hroot
  refine (label_card_le copies h K hζ hstep (fun l => (hR l.val l.property).2.trans ?_)).trans ?_
  · exact mul_le_mul_of_nonneg_left hscale (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (dyad_one_le j) (by norm_num)) (by positivity)

/-- The finite label package feeds the common-radius grid on the supplied
open patch, with the actual bin indices left unchanged. -/
theorem eventually_exists_grid (hS : mesh B.clock.s) (copies : ℕ) {U : Set Shape41}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ᶠ j : ℕ in atTop,
      ∀ (h : ∀ l : LiveKey B j, PackedRadialBins.Margin l.val.val)
        (K : ∀ l : LiveKey B j, PackedRadialKeys l.val.val),
        Nonempty (PhysicalShapeGrid.Grid U (δ₀ * r j ^ (-1 / 2 : ℝ)) (Label copies h K)) := by
  obtain ⟨δ₀, hδ, hgrid⟩ := PhysicalShapeGrid.eventually_exists hU hne
  refine ⟨δ₀, hδ, ?_⟩
  filter_upwards [eventually_label_card_le hS copies, hgrid (42048 * copies)] with j hcount hG h K
  obtain ⟨inst, hc⟩ := hcount
  let _ : Fintype (LiveKey B j) := inst
  exact hG _ (hc h K)

end QG.Scalar.Microscopic.PhysicalShapeDemand
