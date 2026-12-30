import QG.Scalar.BlackHoles.Records.Memory.Peak
import QG.Scalar.BlackHoles.Barriers.Apertures.Rates

/-! The canonical Page curve and the deterministic part of the sampled maximum. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.RecordTape
open ScalarModel.BH (Barrier alpha sigmaRate)
open ScalarModel.BH.Page (Readout fraction peak peakRead)
open Canonical.BH Canonical.BH.Page
open QG.Scalar.Barriers (alpha_pos sigmaRate_pos)

variable {J : ℝ} (a : Pair J) (F : Barrier) (i : Bool)

theorem profile_curve_continuous : Continuous (curve a F i) := by
  have hz : Continuous (z a F i) := by
    unfold z
    apply (Real.continuous_rpow_const (by norm_num)).comp
    fun_prop
  unfold curve QG.Canonical.BH.Page.h QG.Canonical.BH.Page.capacity
  fun_prop

/-- The crossing and its interior date follow from the actual barrier rates. -/
theorem canonical_page_crossing :
    pageDate a F i ∈ Set.Ioo (0 : ℝ) (extinction a F i) ∧
      h a F i (pageDate a F i) = capacity a F i (pageDate a F i) :=
  ⟨pageDate_mem_Ioo a F i (alpha_pos F) (sigmaRate_pos F),
    pageDate_crossing a F i (alpha_pos F) (sigmaRate_pos F)⟩

private theorem z_sq_antitone_page : Antitone fun y => z a F i y ^ 2 := by
  have hα := alpha_pos F
  intro s t hst
  change z a F i t ^ 2 ≤ z a F i s ^ 2
  apply pow_le_pow_left₀ (Real.rpow_nonneg (le_max_right _ _) _) _ 2
  apply Real.rpow_le_rpow (le_max_right _ _) _ (by norm_num)
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hst (by positivity)) _) le_rfl

private theorem z_sq_lt_page {s t : ℝ} (hst : s < t) (hs : s < extinction a F i) :
    z a F i t ^ 2 < z a F i s ^ 2 := by
  have hα : 0 < 3 * alpha F := mul_pos (by norm_num) (alpha_pos F)
  have hm : 0 < (mf a i) ^ 3 - 3 * alpha F * s := by
    rw [extinction, lt_div_iff₀ hα] at hs
    linarith
  apply pow_lt_pow_left₀ _ (Real.rpow_nonneg (le_max_right _ _) _) (by decide : (2 : ℕ) ≠ 0)
  unfold z
  rw [max_eq_left hm.le]
  exact Real.rpow_lt_rpow (le_max_right _ _)
    (max_lt (sub_lt_sub_left (mul_lt_mul_of_pos_left hst hα) _) hm) (by norm_num)

private theorem canonical_h_mono : Monotone (h a F i) := by
  have hα := alpha_pos F
  have hσ := sigmaRate_pos F
  intro s t hst
  unfold h
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (z_sq_antitone_page a F i hst) _)
    (by positivity)

private theorem canonical_capacity_anti : Antitone (capacity a F i) := by
  intro s t hst
  unfold capacity
  exact mul_le_mul_of_nonneg_left (z_sq_antitone_page a F i hst) (by positivity)

/-- The increasing branch is the emitted entropy and the decreasing branch is the capacity. -/
theorem canonical_page_branches :
    (∀ y ≤ pageDate a F i, curve a F i y = h a F i y) ∧
      (∀ y ≥ pageDate a F i, curve a F i y = capacity a F i y) := by
  have he := (canonical_page_crossing a F i).2
  constructor
  · intro y hy
    exact min_eq_left ((canonical_h_mono a F i hy).trans (he.le.trans (canonical_capacity_anti a F i hy)))
  · intro y hy
    exact min_eq_right ((canonical_capacity_anti a F i hy).trans (he.ge.trans (canonical_h_mono a F i hy)))

theorem canonical_page_strict_increase : StrictMonoOn (curve a F i) (Set.Iic (pageDate a F i)) := by
  have hα := alpha_pos F
  have hσ := sigmaRate_pos F
  intro s hs t ht hst
  rw [(canonical_page_branches a F i).1 _ hs, (canonical_page_branches a F i).1 _ ht, h, h]
  have hs' := (lt_of_lt_of_le hst ht).trans (canonical_page_crossing a F i).1.2
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (z_sq_lt_page a F i hst hs') _)
    (by positivity)

/-- A date before extinction has strictly greater capacity than any later
date, including one in the clamped tail. -/
theorem canonical_page_strict_decrease {s t : ℝ} (hs : pageDate a F i ≤ s)
    (hst : s < t) (hsExt : s < extinction a F i) : curve a F i t < curve a F i s := by
  rw [(canonical_page_branches a F i).2 _ (hs.trans hst.le), (canonical_page_branches a F i).2 _ hs,
    capacity, capacity]
  exact mul_lt_mul_of_pos_left (z_sq_lt_page a F i hst hsExt) (by positivity)

theorem canonical_page_clamped {y : ℝ} (hy : extinction a F i ≤ y) : curve a F i y = 0 := by
  have hp := (canonical_page_crossing a F i).1.2
  have hα : 0 < 3 * alpha F := mul_pos (by norm_num) (alpha_pos F)
  have hm : (mf a i) ^ 3 ≤ 3 * alpha F * y := by
    rw [extinction, div_le_iff₀ hα] at hy
    simpa only [mul_comm y] using hy
  rw [(canonical_page_branches a F i).2 _ (hp.le.trans hy), capacity, z,
    max_eq_right (sub_nonpos.mpr hm), Real.zero_rpow (by norm_num), zero_pow (by decide), mul_zero]

/-- The explicit two-sided gap controls all dates outside the tolerance, including the clamped tail. -/
theorem canonical_page_localization_gap {r : ℝ} (hr : 0 < r) :
    let p := pageDate a F i
    let gap := min (curve a F i p - curve a F i (p - r)) (curve a F i p - curve a F i (p + r))
    0 < gap ∧ ∀ y, r ≤ |y - p| → curve a F i y ≤ curve a F i p - gap := by
  let p := pageDate a F i
  let g₁ := curve a F i p - curve a F i (p - r)
  let g₂ := curve a F i p - curve a F i (p + r)
  have hp₁ : p - r < p := sub_lt_self _ hr
  have hp₂ : p < p + r := lt_add_of_pos_right _ hr
  have hp : p ∈ Set.Iic (pageDate a F i) := Set.mem_Iic.mpr (show p ≤ pageDate a F i from le_rfl)
  have h₁ := canonical_page_strict_increase a F i hp₁.le hp hp₁
  have h₂ := canonical_page_strict_decrease a F i le_rfl hp₂ (canonical_page_crossing a F i).1.2
  refine ⟨lt_min (sub_pos.mpr h₁) (sub_pos.mpr h₂), ?_⟩
  intro y hy
  change curve a F i y ≤ curve a F i p - min g₁ g₂
  rcases le_abs.mp hy with hy | hy
  · have hy' : p + r ≤ y := by linarith
    calc
      curve a F i y ≤ curve a F i (p + r) := by
        rw [(canonical_page_branches a F i).2 _ (hp₂.le.trans hy'), (canonical_page_branches a F i).2 _ hp₂.le]
        exact canonical_capacity_anti a F i hy'
      _ = curve a F i p - g₂ := by dsimp only [g₂]; ring
      _ ≤ _ := sub_le_sub_left (min_le_right _ _) _
  · have hy' : y ≤ p - r := by linarith
    calc
      curve a F i y ≤ curve a F i (p - r) := by
        rw [(canonical_page_branches a F i).1 _ (hy'.trans hp₁.le), (canonical_page_branches a F i).1 _ hp₁.le]
        exact canonical_h_mono a F i hy'
      _ = curve a F i p - g₁ := by dsimp only [g₁]; ring
      _ ≤ _ := sub_le_sub_left (min_le_left _ _) _

/-- Close the deterministic part of the actual `maximum` contract using the
same state from `allCuts` and the physical readout estimate in the localized window. -/
theorem canonical_page_maximum_from_allCuts {tol : ℝ} (htol : 0 < tol) :
    ∃ gap > 0, ∀ {P : Tape} (Y : Readout P) {R cutError ξ : ℝ},
      0 < R → cutError ≤ extinction a F i - pageDate a F i →
      2 * cutError + ξ / R < gap →
      allCuts a F i Y R cutError →
      (∀ y ∈ Set.Icc (0 : ℝ) Y.last, |y - pageDate a F i| < tol →
        peakRead (Y.bit y) (fraction F) tol) →
      maximum a F i Y R tol ξ := by
  obtain ⟨gap, hgap, hloc⟩ := peak_localized a F i (alpha_pos F) (sigmaRate_pos F) htol
  refine ⟨gap, hgap, ?_⟩
  intro P Y R cutError ξ hR hdate hbudget hcuts hread
  have hlast : pageDate a F i ≤ Y.last := by
    have h := (abs_le.mp hcuts.1).1
    linarith
  have hbudget' : 2 * cutError + (ξ * R) / R ^ 2 < gap := by
    have hscale : (ξ * R) / R ^ 2 = ξ / R := by field_simp
    rw [hscale]
    exact hbudget
  refine ⟨(canonical_page_crossing a F i).2, fun ρ => ?_⟩
  obtain ⟨τ, hτ, hcuts⟩ := hcuts.2 ρ
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) Y.last) :
      ∃ s, Y.d.size τ (P.through t) s ∧ |s / R ^ 2 - curve a F i t| ≤ cutError := by
    obtain ⟨s, _, hs, _, hclose, _⟩ := hcuts t ht
    exact ⟨s, hs, hclose⟩
  refine ⟨τ, hτ, peak_exists Y.d τ Y.last Y.latest.1.le (fun t ht => (hs t ht).imp fun _ h => h.1), ?_⟩
  intro y hy
  have hy' := hloc Y.d τ hlast hR hbudget' hs hy
  exact ⟨hy'.le, hread y hy.2.1 hy'⟩

end QG.Scalar.Records
