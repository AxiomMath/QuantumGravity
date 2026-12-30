import QG.Scalar.Integration.Calibration.ReceiverAnnularDecay
import QG.Scalar.Integration.Calibration.ReceiverFiniteRows
import Mathlib.Order.Filter.Prod

/-! The scaled error after truncation to the native receiver aperture. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Fields
open private receiverMass_pos from QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleRows

set_option autoImplicit false

/-- The original `L`-scaled trace error vanishes with the annular
second or higher centered moment and decay of the separately scaled
squared fitted-map root defect. -/
theorem receiverFiniteTrace_tendsto {c : Constants} {δ : ℝ} (hδ : 0 < δ)
    {α : Type*} {l : Filter α} (L : α → ℝ) (hL : Tendsto L l atTop)
    {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (C K : ℝ)
    (trace finite defect : α → ℝ)
    (hDefect : Tendsto (fun x => L x * defect x) l (𝓝 0))
    (hError : ∀ᶠ x in l,
      |trace x - finite x| ≤ L x * c.mass *
        (K * (2 * (C * L x * rareReturn_annularLog δ (L x) ^ k / L x ^ (2 * m)) +
          (2 / c.mass) * defect x))) :
    Tendsto (fun x => trace x - finite x) l (𝓝 0) := by
  have hMargin : (1 : ℝ) + 1 < 2 * (m : ℝ) := by
    have h : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [h]
  have hNative := receiverAnnularEnergy_scaled_tendsto hδ hMargin k C
  simp only [Real.rpow_one] at hNative
  have hLim := ((hNative.comp hL).const_mul (c.mass * K * 2)).add (hDefect.const_mul (2 * K))
  simp only [mul_zero, add_zero] at hLim
  refine squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hError) (hLim.congr ?_)
  intro x
  let native := C * L x * rareReturn_annularLog δ (L x) ^ k / L x ^ (2 * m)
  change c.mass * K * 2 * (L x * native) + 2 * K * (L x * defect x) =
    L x * c.mass * (K * (2 * native + (2 / c.mass) * defect x))
  field_simp [(receiverMass_pos c).ne']

/-- Uniform control of each retained signed row gives uniform control of
its unweighted finite sum. The constant is independent of the moving center. -/
theorem receiverDyadicAperture_sum_abs_le (s : ScalarModel.BH.Schedule) (center : ℝ)
    (row : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hRow : ∀ j ∈ receiverDyadicAperture s center, |row j| ≤ ε) :
    |∑ j ∈ receiverDyadicAperture s center, row j| ≤ 9 * ε := by
  calc
    _ ≤ ∑ j ∈ receiverDyadicAperture s center, |row j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ receiverDyadicAperture s center, ε := Finset.sum_le_sum hRow
    _ = (receiverDyadicAperture s center).card * ε := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast receiverDyadicAperture_card_le s center) hε

/-- The aperture estimate is uniform on the original prescribed date set,
with physical dilation `length c R`. Both remaining signed contributions
are tested on the same product filter and the same finite rows. -/
theorem receiverPhysicalDateTrace_tendsto {c : Constants} {δ : ℝ} (hδ : 0 < δ)
    {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (C K : ℝ) (dates : Set ℝ)
    (trace finite defect : ℝ × ℝ → ℝ)
    (hDefect : Tendsto (fun q => ScalarModel.BH.length c q.1 * defect q) (atTop ×ˢ 𝓟 dates) (𝓝 0))
    (hError : ∀ᶠ q in atTop ×ˢ 𝓟 dates,
      let L := ScalarModel.BH.length c q.1
      |trace q - finite q| ≤ L * c.mass *
        (K * (2 * (C * L * rareReturn_annularLog δ L ^ k / L ^ (2 * m)) +
          (2 / c.mass) * defect q)))
    (hFinite : Tendsto finite (atTop ×ˢ 𝓟 dates) (𝓝 0)) :
    Tendsto trace (atTop ×ˢ 𝓟 dates) (𝓝 0) := by
  have hLength : Tendsto (ScalarModel.BH.length c) atTop atTop := by
    unfold ScalarModel.BH.length
    exact tendsto_id.atTop_mul_const (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
  have h := receiverFiniteTrace_tendsto (c := c) hδ _ (hLength.comp tendsto_fst)
    hm k C K trace finite defect hDefect hError
  simpa only [zero_add, sub_add_cancel] using h.add hFinite

end QG.Scalar.Integration
