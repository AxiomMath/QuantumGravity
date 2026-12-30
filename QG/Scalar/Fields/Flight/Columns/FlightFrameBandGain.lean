import QG.Scalar.Fields.Flight.Columns.FlightFrameExterior
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandMultiplier

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem FlightFrameBandMultiplier.gain {A a : Space3 → ℂ} {n : ℕ}
    (hA : FlightFrameBandMultiplier A a n) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 2 ≤ l → ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      ∀ {u : Space3 → ℂ}, Measurable u →
      let v := fun k => (flightFrameOffset l p k)^(m+2*n) • u k
      let w := fun k => (flightFrameOffset l p k)^m • (A k * u k)
      let e := fun k => (A k - ((l:ℂ)⁻¹)^(2*n) * a ((l^2)⁻¹ • k)) * u k
      MemLp v 2 volume →
        MemLp w 2 volume ∧ lpNorm w 2 volume ≤ C * lpNorm v 2 volume * (l⁻¹)^(2*n) ∧
        MemLp e 2 volume ∧ lpNorm e 2 volume ≤ C * lpNorm v 2 volume * (l⁻¹)^(m+2*n) := by
  obtain ⟨hA, ⟨B, hB⟩, ha, hCompact, hAgreement⟩ := hA
  obtain ⟨D, hD⟩ := ha.continuous.bounded_above_of_compact_support hCompact
  have hB₀ : 0 ≤ B := (norm_nonneg (A 0)).trans (hB 0)
  have hD₀ : 0 ≤ D := (norm_nonneg (a 0)).trans (hD 0)
  have hBD : 0 ≤ B + D := add_nonneg hB₀ hD₀
  let Cw := (B+D) * 4^(2*n) + D
  let Ce := (B+D) * 4^(m+2*n)
  let C := max 1 (max Cw Ce)
  have hCw : Cw ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCe : Ce ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro l hl p hp hp' u hu v w e h
  have hl₁ : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  let β := (l⁻¹)^(2*n)
  have hβ : 0 ≤ β := pow_nonneg (inv_nonneg.mpr hl₀.le) _
  have hβ₁ : β ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hl₀.le) (inv_le_one_of_one_le₀ hl₁)
  let g (k : Space3) := ((l:ℂ)⁻¹)^(2*n) * a ((l^2)⁻¹ • k)
  have hg : Measurable g := measurable_const.mul
    (ha.continuous.measurable.comp ((continuous_id.const_smul (l^2)⁻¹).measurable))
  have hG (k : Space3) : ‖g k‖ ≤ β * D := by
    dsimp only [g, β]
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl₀.le]
    exact mul_le_mul_of_nonneg_left (hD _) (pow_nonneg (inv_nonneg.mpr hl₀.le) _)
  let b (k : Space3) := A k - g k
  have hb : Measurable b := hA.sub hg
  have hBound (k : Space3) : ‖b k‖ ≤ B + D :=
    (norm_sub_le _ _).trans (add_le_add (hB k)
      ((hG k).trans (mul_le_of_le_one_left hD₀ hβ₁)))
  have hZero (k : Space3) (hk : ‖(l^2)⁻¹ • k - p‖ ≤ 1/4) : b k = 0 :=
    sub_eq_zero.mpr (hAgreement l hl p hp hp' k hk)
  obtain ⟨he, heBound⟩ := flight_frame_exterior hl₁ p hu (m := m+2*n) h hb hBD hBound hZero
  let z (k : Space3) := (flightFrameOffset l p k)^m • u k
  have hOffset : Continuous (flightFrameOffset l p) :=
    continuous_const.add ((continuous_id.sub (continuous_const (y := l^2 • p))).const_smul l⁻¹).norm
  have hz : Measurable z := (hOffset.pow m).measurable.smul hu
  have hWeight : (fun k => (flightFrameOffset l p k)^(2*n) • z k) = v := by
    funext k
    change (flightFrameOffset l p k)^(2*n) • ((flightFrameOffset l p k)^m • u k) =
      (flightFrameOffset l p k)^(m+2*n) • u k
    rw [smul_smul, add_comm m (2*n), pow_add]
  have hWeighted : MemLp (fun k => (flightFrameOffset l p k)^(2*n) • z k) 2 volume := hWeight.symm ▸ h
  obtain ⟨hd, hdBound⟩ := flight_frame_exterior hl₁ p hz (m := 2*n) hWeighted hb hBD hBound hZero
  rw [hWeight] at hdBound
  have hzle (k : Space3) : ‖z k‖ ≤ ‖v k‖ := by
    have hW : 1 ≤ flightFrameOffset l p k := le_add_of_nonneg_right (norm_nonneg _)
    have hW₀ := zero_le_one.trans hW
    change ‖(flightFrameOffset l p k)^m • u k‖ ≤ ‖(flightFrameOffset l p k)^(m+2*n) • u k‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hW₀ _),
      Real.norm_of_nonneg (pow_nonneg hW₀ _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW (Nat.le_add_right _ _)) (norm_nonneg _)
  let f (k : Space3) := g k * z k
  let major : Space3 → ℝ := (β * D) • fun k => ‖v k‖
  have hMajor : MemLp major 2 volume := h.norm.const_smul (β * D)
  have hfDom (k : Space3) : ‖f k‖ ≤ major k := by
    change ‖g k * z k‖ ≤ (β * D) * ‖v k‖
    rw [norm_mul]
    exact mul_le_mul (hG k) (hzle k) (norm_nonneg _) (mul_nonneg hβ hD₀)
  have hf : MemLp f 2 volume := hMajor.mono' (hg.mul hz).aestronglyMeasurable (.of_forall hfDom)
  have hfBound : lpNorm f 2 volume ≤ D * lpNorm v 2 volume * β := by
    refine (lpNorm_mono_real hMajor hfDom).trans_eq ?_
    change lpNorm ((β * D) • fun k => ‖v k‖) 2 volume = _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (mul_nonneg hβ hD₀),
      lpNorm_norm h.aestronglyMeasurable]
    ring
  let d (k : Space3) := b k * z k
  have hw : w = d + f := by
    funext k
    change (flightFrameOffset l p k)^m • (A k * u k) =
      (A k - g k) * ((flightFrameOffset l p k)^m • u k) + g k * ((flightFrameOffset l p k)^m • u k)
    simp only [Complex.real_smul]
    ring
  refine ⟨hw ▸ hd.add hf, ?_, he, heBound.trans ?_⟩
  · rw [hw]
    calc
      _ ≤ lpNorm d 2 volume + lpNorm f 2 volume := lpNorm_add_le hd (by norm_num)
      _ ≤ (B+D) * 4^(2*n) * lpNorm v 2 volume * β + D * lpNorm v 2 volume * β :=
        add_le_add hdBound hfBound
      _ = Cw * lpNorm v 2 volume * β := by dsimp only [Cw]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCw lpNorm_nonneg) hβ
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe lpNorm_nonneg)
      (pow_nonneg (inv_nonneg.mpr hl₀.le) _)

end QG.Scalar.Fields
