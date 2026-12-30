import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellCover
import Mathlib.Data.Int.Interval

/-! Bounds on physical shell widths and the size of the active cube list. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel

open private wickVertexRing_norm from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauBand
open private wickVertexCubeFamily_cell_subset
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexCubeOccupation

/-- A ring meeting the shell has a lower and upper radius in unit
frequency variables. -/
theorem wickVertexDyadic_cell_widths {N : ℕ} (hN : 0 < N)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 < ℓ) (v : WickVertexShellCell N)
    (h : ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ) :
    1/(24*ℓ) ≤ s * (2 : ℝ)^v.1 ∧ s * (2 : ℝ)^v.1 ≤ 1 := by
  obtain ⟨k, hk, hkShell⟩ := h
  have hRing := wickVertexRing_norm (by positivity : 0 ≤ (2 : ℝ)^v.1)
    (wickVertexCubeFamily_cell_subset hN v.1 v.2 hk)
  change ‖k‖ ∈ Icc (1 / (4*s*ℓ)) s⁻¹ at hkShell
  constructor
  · have hLow := mul_le_mul_of_nonneg_left (hkShell.1.trans hRing.2) hs.le
    have hScale : s * (1 / (4*s*ℓ)) = 6 * (1/(24*ℓ)) := by
      field_simp [hs.ne', hℓ.ne']
      ring
    rw [hScale] at hLow
    linarith
  · simpa only [mul_inv_cancel₀ hs.ne'] using
      mul_le_mul_of_nonneg_left (hRing.1.trans hkShell.2) hs.le

/-- The number of physical cells that meet the shell is bounded by a
fixed multiple of the stage length. The bound is independent of the
absolute shell scale. -/
theorem wickVertexDyadic_cover_card {N : ℕ} (hN : 0 < N)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 < ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ v ∈ I, ∃ k ∈ v.region, k ∈ wickVertexPhysicalShell s ℓ) :
    (I.card : ℝ) ≤ (24*ℓ+2) * Fintype.card {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N} := by
  let a : ℕ := ⌈24*ℓ⌉₊
  obtain ⟨z₀, hz₀⟩ := exists_mem_Ico_zpow (inv_pos.mpr hs) (by norm_num : (1:ℝ) < 2)
  have h₂ : 24*ℓ < (2 : ℝ)^a := (Nat.le_ceil _).trans_lt (by exact_mod_cast (show a < (2 : ℕ)^a from Nat.lt_two_pow_self))
  have hzTop : s * (2 : ℝ)^z₀ ≤ 1 := by
    simpa only [mul_inv_cancel₀ hs.ne'] using mul_le_mul_of_nonneg_left hz₀.1 hs.le
  let K := Finset.Icc (z₀ - (a : ℤ)) z₀
  have hSub : I ⊆ K.product Finset.univ := by
    intro v hv
    obtain ⟨hLow, hTop⟩ := wickVertexDyadic_cell_widths hN hs hℓ v (hI v hv)
    have hTop' : (2 : ℝ)^v.1 ≤ s⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hs, mul_comm]
      exact hTop
    have hzU : v.1 ≤ z₀ := by
      by_contra! hc
      exact (not_lt_of_ge ((zpow_le_zpow_right₀ (by norm_num) (by omega :
        z₀ + 1 ≤ v.1)).trans hTop')) hz₀.2
    have hzL : z₀ - (a : ℤ) ≤ v.1 := by
      by_contra! hc
      have hp := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc.le) hs.le
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, ← mul_div_assoc] at hp
      have hh := hp.trans (div_le_div_of_nonneg_right hzTop (by positivity))
      have hlt : (1 : ℝ)/(2 : ℝ)^a < 1/(24*ℓ) :=
        one_div_lt_one_div_of_lt (by positivity) h₂
      exact (not_lt_of_ge hLow) (hh.trans_lt hlt)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hzL, hzU⟩, Finset.mem_univ _⟩
  have hK : K.card = a + 1 := by
    unfold K
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ((K.product Finset.univ : Finset (WickVertexShellCell N)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSub
    _ ≤ _ := by
      have hc : (K.product Finset.univ : Finset (WickVertexShellCell N)).card =
          K.card * Fintype.card {i : Axis → ℤ // i ∈ wickVertexRingCubeKeys N} :=
        (Finset.card_product K _).trans (congrArg (K.card * ·) Finset.card_univ)
      rw [hc, hK, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hA := Nat.ceil_lt_add_one (show 0 ≤ 24*ℓ by positivity)
      change (a : ℝ) + 1 ≤ 24 * ℓ + 2
      linarith

end QG.Scalar.Fields
