import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDemand

/-! Count the full shape labels on one pre-fit dyad. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open ScalarModel ScalarModel.BH
open ScalarModel.BH.IdleLaw (reserve)
open QG.Scalar.Microscopic (PackedRadialKeys)
open QG.Scalar.Microscopic.PhysicalShapeDemand (BinLabel Date binLabel_card_le_dyad date_card_le)

set_option autoImplicit false

abbrev Key (active : ScalarModel.BH.IdleLaw.Setting → Prop) (j : ℕ) :=
  {l : {t // active t} // l.val.1 = j}

/-- The original copy, sign, live-bin and spent-date labels for every key of the dyad. -/
abbrev Label {active : ScalarModel.BH.IdleLaw.Setting → Prop} {j : ℕ} (copies : ℕ)
    (h : ∀ l : Key active j, QG.Scalar.Microscopic.PackedRadialBins.Margin l.val.val)
    (K : ∀ l : Key active j, PackedRadialKeys l.val.val) :=
  Fin copies × Canonical.PartnerFrame.Signs ×
    (Σ l : Key active j, (Fin 2 × BinLabel (h l) (K l)) ⊕ (Fin 3 × Date j))

/-- Bound the full label count from the pre-fit cardinality and reserve estimates. -/
theorem label_card_le {active : ScalarModel.BH.IdleLaw.Setting → Prop} {j : ℕ}
    [Fintype (Key active j)] (copies : ℕ)
    (h : ∀ l : Key active j, QG.Scalar.Microscopic.PackedRadialBins.Margin l.val.val)
    (K : ∀ l : Key active j, PackedRadialKeys l.val.val)
    (hc : (Fintype.card (Key active j) : ℝ) ≤ 16 * r j ^ 2)
    (hr : ∀ l : Key active j, reserve l.val.val ≤ 6 * r j) :
    (Fintype.card (Label copies h K) : ℝ) ≤ 42048 * copies * r j ^ (21 / 2 : ℝ) := by
  have hR : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hRpos := zero_lt_one.trans_le hR
  have hdate : (Fintype.card (Date j) : ℝ) ≤ 3 * r j ^ (13 / 2 : ℝ) := by
    refine (date_card_le j).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast (r j) 3]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  let D (l : Key active j) := (Fin 2 × BinLabel (h l) (K l)) ⊕ (Fin 3 × Date j)
  have hkey (l : Key active j) : (Fintype.card (D l) : ℝ) ≤ 657 * r j ^ (13 / 2 : ℝ) := by
    have hl := l.property
    have hBin := binLabel_card_le_dyad (h l) (K l) (hl.symm ▸ hr l)
    rw [hl] at hBin
    simp only [D, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    linarith only [hBin, hdate]
  have hsum : (Fintype.card (Σ l, D l) : ℝ) ≤
      (Fintype.card (Key active j) : ℝ) * (657 * r j ^ (13 / 2 : ℝ)) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : Key active j, (657 * r j ^ (13 / 2 : ℝ)) := Finset.sum_le_sum fun l _ => hkey l
      _ = _ := by simp
  have hcount := hsum.trans (mul_le_mul_of_nonneg_right hc
    (by positivity [hRpos] : 0 ≤ 657 * r j ^ (13 / 2 : ℝ)))
  have hsigns : Fintype.card Canonical.PartnerFrame.Signs = 4 := by decide
  change (Fintype.card (Fin copies × Canonical.PartnerFrame.Signs × (Σ l, D l)) : ℝ) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod, hsigns, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (copies : ℝ) * (4 * ((16 * r j ^ 2) * (657 * r j ^ (13 / 2 : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount (by norm_num)) (by positivity)
    _ = 42048 * copies * r j ^ (17 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (r j) 2, Nat.cast_ofNat,
        show (16 * r j ^ (2 : ℝ)) * (657 * r j ^ (13 / 2 : ℝ)) =
          16 * 657 * (r j ^ (2 : ℝ) * r j ^ (13 / 2 : ℝ)) by ring,
        ← Real.rpow_add hRpos]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) (by positivity)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
