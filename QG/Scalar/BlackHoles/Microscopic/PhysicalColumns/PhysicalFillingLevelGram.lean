import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSameArmGram
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.GlobalRowSpans

/-! Orthogonality of the actual fixed-level Bose filling codes, using
their marker and energy reads on all ordinary Fock sectors. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Canonical
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFillingLevelGram

open BindingRanges (scale)
open QG.ScalarModel.BH.IdleLaw (restore)
open QG.Scalar.Binding
open GlobalRowSpans (energyWindow energyWindow_disjoint)
open PhysicalOrderedSameArmGram (restore_supported)
open private levelCut levelCut_disjoint from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOpening

variable {c : Constants} {x : Realized c} {b : Radius} (p : Body.Calibration b)

abbrev mainMarker (q : ℕ) : Set ℝ := {h | ∃ copy : Bool, Body.marker (scale q) copy h ≠ 0}

/-- The same physical tuple carries the original main marker, the
hard-price filling energy and its ordinary full-shell enclosure. -/
structure Reads {n : ℕ} (k : Shell n) (q : ℕ) (m Δ C : ℝ) : Prop where
  legs : ∀ i, frequency c (k i) ∈ Body.filling (scale q) ∪ BodyPlacement.markerBand (scale q)
  marked : ∃ i, frequency c (k i) ∈ mainMarker q
  fillingEnergy : Body.bandSum c k (Body.filling (scale q)) ∈ levelCut p q m Δ
  wholeEnergy : Body.energy c k ∈ energyWindow C q

private theorem fractional_relative_error {t : ℝ} (ht : 0 ≤ t) :
    |t ^ (3 / 8 : ℝ) - 1| ≤ |t - 1| := by
  rcases le_total 1 t with h | h
  · have h₁ : 1 ≤ t ^ (3 / 8 : ℝ) := Real.one_le_rpow h (by norm_num)
    have h₂ : t ^ (3 / 8 : ℝ) ≤ t := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le h (by norm_num : (3 / 8 : ℝ) ≤ 1)
    rwa [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h), sub_le_sub_iff_right]
  · have h₁ : t ^ (3 / 8 : ℝ) ≤ 1 :=
      by simpa only [Real.one_rpow] using
        Real.rpow_le_rpow ht h (by norm_num : (0 : ℝ) ≤ 3 / 8)
    have h₂ : t ≤ t ^ (3 / 8 : ℝ) := by
      rcases ht.eq_or_lt with rfl | hpos
      · norm_num
      · simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hpos h (by norm_num : (3 / 8 : ℝ) ≤ 1)
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₂]

/-- Convert the exact energy tolerance to the canonical hard price
without a derivative singularity at energy zero. -/
theorem charge_error {a E E₀ m : ℝ} (ha : 0 < a) (hE : 0 ≤ E) (hE₀ : 0 < E₀)
    (hm : 0 < m) (hPrice : Body.charge p true (a * E₀) = m) :
    |Body.charge p true (a * E) - m| ≤ m * |E - E₀| / E₀ := by
  have hscale : a * E = (a * E₀) * (E / E₀) := by field_simp
  have hcenter : Body.charge p true (a * E) = m * (E / E₀) ^ (3 / 8 : ℝ) := by
    rw [hscale, Body.charge, Real.mul_rpow (by positivity) (div_nonneg hE hE₀.le), ← mul_assoc]
    rw [← Body.charge, hPrice]
  rw [hcenter, ← mul_sub_one, abs_mul, abs_of_pos hm]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  convert fractional_relative_error (div_nonneg hE hE₀.le) using 1
  rw [show E / E₀ - 1 = (E - E₀) / E₀ by field_simp, abs_div, abs_of_pos hE₀]

theorem reads_apart {n : ℕ} {k : Shell n} {q q' : ℕ} {m m' Δ C : ℝ}
    (hq : 1024 ≤ q) (hq' : 1024 ≤ q') (hΔ : 0 < Δ) (hgap : Δ ≤ |m - m'|)
    (hC : 0 < C) (h : Reads (c := c) p k q m Δ C) (h' : Reads (c := c) p k q' m' Δ C) :
    False := by
  by_cases he : q = q'
  · subst q'
    exact Set.disjoint_left.mp (levelCut_disjoint p hΔ hgap) h.fillingEnergy h'.fillingEnergy
  by_cases hnear : q ≤ 2 * q' ∧ q' ≤ 2 * q
  · obtain ⟨i, copy, hmark⟩ := h.marked
    have hnot := MarkerRows.marker_not_residual hq hq' hnear.1 hnear.2 hmark
    rcases h'.legs i with hf | hm
    · exact hnot (Or.inr (Or.inl hf))
    · rcases hm with ⟨copy', hmark'⟩ | hs
      · exact MarkerRows.marker_apart (by omega) (by omega) hnear.1 hnear.2
          (fun hh => he (congrArg Prod.fst hh)) hmark hmark'
      · exact hnot (Or.inr (Or.inr (Or.inr hs)))
  · by_cases hl : q ≤ 2 * q'
    · exact Set.disjoint_left.mp (energyWindow_disjoint hC (by omega) (by omega))
        h.wholeEnergy h'.wholeEnergy
    · exact Set.disjoint_left.mp (energyWindow_disjoint hC (by omega) (by omega))
        h'.wholeEnergy h.wholeEnergy

/-- The different levels remain orthogonal after independent common
translations. This uses the actual shell reads and allows the rounded
occupation number of the Bose design at each level. -/
theorem restore_inner_eq_zero {v w : x.H.E} {q q' : ℕ} {m m' Δ C : ℝ}
    (hq : 1024 ≤ q) (hq' : 1024 ≤ q') (hΔ : 0 < Δ) (hgap : Δ ≤ |m - m'|) (hC : 0 < C)
    (h : BodyPlacement.Supported x v (fun _ k _ => Reads (c := c) p k q m Δ C))
    (h' : BodyPlacement.Supported x w (fun _ k _ => Reads (c := c) p k q' m' Δ C))
    (X Y : Space3) :
    ⟪restore x 0 X v, restore x 0 Y w⟫_ℂ = 0 := by
  apply (x.F.inner _ _).unique
  apply hasSum_zero.congr_fun
  intro n
  unfold sectorInner
  apply integral_eq_zero_of_ae
  filter_upwards [restore_supported X h n, restore_supported Y h' n] with k hk hk'
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hv : x.F.wave n (restore x 0 X v) k σ = 0
  · simp [hv]
  by_cases hw : x.F.wave n (restore x 0 Y w) k σ = 0
  · simp [hw]
  exact (reads_apart p hq hq' hΔ hgap hC (hk σ hv) (hk' σ hw)).elim

end QG.Scalar.Microscopic.PhysicalFillingLevelGram
