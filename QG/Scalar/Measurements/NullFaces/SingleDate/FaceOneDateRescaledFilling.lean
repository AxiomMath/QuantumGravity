import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorPrefilter
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSoftPriceCentre
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower

/-! A common soft-body scale can be chosen from the filtered ordinary
energy while retaining the original physical bins. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BodyPlacement (nearestScale)
open scoped Topology

namespace QG.Scalar.Laboratory

open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower

/-- All the designed bands stay inside the canonical filling band after
changing the scale by any factor in a fixed compact positive interval. -/
theorem oneDate_prefilter_bands_in_rescaled_filling {radius : Radius} (p : Body.Calibration radius)
    {C lower upper entropy : ℝ} {z g : ℝ → ℝ} (D : OneDateFillingBinDesign C z g lower upper entropy)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, ∀ A ∈ Icc (γ * a) (δ * a), ∀ i,
      Ioo (D.lo i * oneDatePrefilterScale p a / a) (D.hi i * oneDatePrefilterScale p a / a) ⊆ Body.filling A := by
  let s := p.κ ^ (2 / 3 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos p.price.1 _
  have hγ' : 0 < γ ^ (-2 / 5 : ℝ) := Real.rpow_pos_of_pos hγ _
  have hδ' : 0 < δ ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hHi (i : Fin D.size) : 0 < D.hi i :=
    ((D.lo_pos i).trans (D.tag_inside i).1).trans (D.tag_inside i).2
  have hLo (i : Fin D.size) : ∀ᶠ a : ℝ in atTop,
      a ^ (-(1 / 15) : ℝ) < D.lo i / (s * γ ^ (-2 / 5 : ℝ)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 15)).eventually_lt_const
      (div_pos (D.lo_pos i) (mul_pos hs hγ'))
  have hUp (i : Fin D.size) : ∀ᶠ a : ℝ in atTop,
      a ^ (-(1 / 12) : ℝ) < (δ ^ (-1 / 4 : ℝ) * s) / D.hi i :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually_lt_const
      (div_pos (mul_pos hδ' hs) (hHi i))
  filter_upwards [eventually_all.mpr hLo, eventually_all.mpr hUp,
    eventually_gt_atTop (0 : ℝ)] with a hla hua ha
  have hScale : oneDatePrefilterScale p a / a = a ^ (-(1 / 3) : ℝ) / s := by
    calc
      _ = (a ^ (2 / 3 : ℝ) / s) / a := by
        rw [oneDatePrefilterScale, Real.div_rpow ha.le p.price.1.le]
      _ = (a ^ (2 / 3 : ℝ) * a ^ (-1 : ℝ)) / s := by rw [Real.rpow_neg_one]; ring
      _ = _ := by rw [← Real.rpow_add ha]; norm_num
  have hLExp : a ^ (-2 / 5 : ℝ) = a ^ (-(1 / 15) : ℝ) * a ^ (-(1 / 3) : ℝ) := by
    rw [← Real.rpow_add ha]; norm_num
  have hUExp : a ^ (-(1 / 3) : ℝ) = a ^ (-(1 / 12) : ℝ) * a ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add ha]; norm_num
  intro A hA i f hf
  have hlo : γ ^ (-2 / 5 : ℝ) * a ^ (-(1 / 15) : ℝ) ≤ D.lo i / s := by
    have h := (le_div_iff₀ (mul_pos hs hγ')).mp (hla i).le
    exact (le_div_iff₀ hs).mpr (by nlinarith only [h])
  have hhi : D.hi i / s * a ^ (-(1 / 12) : ℝ) ≤ δ ^ (-1 / 4 : ℝ) := by
    have h := (le_div_iff₀ (hHi i)).mp (hua i).le
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hs).mpr (by nlinarith only [h])
  have hLower : A ^ (-2 / 5 : ℝ) ≤ D.lo i * oneDatePrefilterScale p a / a := by
    calc
      _ ≤ (γ * a) ^ (-2 / 5 : ℝ) := Real.rpow_le_rpow_of_nonpos (mul_pos hγ ha) hA.1 (by norm_num)
      _ = (γ ^ (-2 / 5 : ℝ) * a ^ (-(1 / 15) : ℝ)) * a ^ (-(1 / 3) : ℝ) := by
        rw [Real.mul_rpow hγ.le ha.le, hLExp, mul_assoc]
      _ ≤ D.lo i / s * a ^ (-(1 / 3) : ℝ) := mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = _ := by rw [mul_div_assoc, hScale]; ring
  have hUpper : D.hi i * oneDatePrefilterScale p a / a ≤ A ^ (-1 / 4 : ℝ) := by
    calc
      _ = (D.hi i / s * a ^ (-(1 / 12) : ℝ)) * a ^ (-1 / 4 : ℝ) := by
        rw [mul_div_assoc, hScale, hUExp]; ring
      _ ≤ δ ^ (-1 / 4 : ℝ) * a ^ (-1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg ha.le (-1 / 4 : ℝ))
      _ = (δ * a) ^ (-1 / 4 : ℝ) := (Real.mul_rpow hδ.le ha.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos ((mul_pos hγ ha).trans_le hA.1) hA.2 (by norm_num)
  exact ⟨hLower.trans hf.1.le, hf.2.le.trans hUpper⟩

private theorem physicalSoftCentre_range {radius : Radius} (p : Body.Calibration radius)
    {a e lower : ℝ} (ha : 0 < a) (hlo : 0 ≤ lower)
    (he : e ∈ Icc (lower * (oneDatePrefilterScale p a) ^ 4 / a) ((oneDatePrefilterScale p a) ^ 4 / a)) :
    oneDateSoftCentre p e ∈ Icc (lower ^ (3 / 5 : ℝ) * a) a := by
  let K := oneDatePrefilterScale p a
  have hκ := p.price.1
  have hPow : p.κ ^ (8 / 3 : ℝ) * (K ^ 4 / a) = a ^ (5 / 3 : ℝ) := by
    dsimp [K, oneDatePrefilterScale]
    rw [← Real.rpow_mul_natCast (div_nonneg ha.le hκ.le),
      show (2 / 3 : ℝ) * ((4 : ℕ) : ℝ) = 8 / 3 by norm_num,
      Real.div_rpow ha.le hκ.le]
    have h := Real.rpow_pos_of_pos hκ (8 / 3 : ℝ)
    calc
      _ = a ^ (8 / 3 : ℝ) / a := by field_simp [h.ne']
      _ = a ^ (8 / 3 : ℝ) / a ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub ha]; norm_num
  have hE₀ : 0 ≤ e := (div_nonneg (mul_nonneg hlo (pow_nonneg (Real.rpow_nonneg (div_nonneg ha.le hκ.le) _) 4)) ha.le).trans he.1
  have hκ' : 0 ≤ p.κ ^ (8 / 3 : ℝ) := Real.rpow_nonneg hκ.le _
  have hUpper := mul_le_mul_of_nonneg_left he.2 hκ'
  rw [hPow] at hUpper
  have hLower : lower * a ^ (5 / 3 : ℝ) ≤ p.κ ^ (8 / 3 : ℝ) * e := by
    calc
      _ = p.κ ^ (8 / 3 : ℝ) * (lower * K ^ 4 / a) := by rw [← hPow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he.1 hκ'
  have hExp : (a ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) = a := by
    rw [← Real.rpow_mul ha.le, show (5 / 3 : ℝ) * (3 / 5) = 1 by norm_num, Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have h := Real.rpow_le_rpow (mul_nonneg hlo (Real.rpow_nonneg ha.le (5 / 3 : ℝ))) hLower
      (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [Real.mul_rpow hlo (Real.rpow_nonneg ha.le (5 / 3 : ℝ)), hExp] at h
    exact h
  · have h := Real.rpow_le_rpow (mul_nonneg hκ' hE₀) hUpper (by norm_num : (0 : ℝ) ≤ 3 / 5)
    rw [hExp] at h
    exact h

/-- Every centre within the calibrated kinetic endpoints supplies one
fourth-power price scale whose filling band still contains all original
rounded frequencies. The estimates are uniform over the centre. -/
theorem oneDate_prefilter_retag_after_centre {radius : Radius} (p : Body.Calibration radius)
    {C lower upper entropy : ℝ} {z g : ℝ → ℝ} (D : OneDateFillingBinDesign C z g lower upper entropy)
    (hlo : 0 < lower) :
    ∀ᶠ a : ℝ in atTop, ∀ e ∈ Icc (lower * (oneDatePrefilterScale p a) ^ 4 / a) ((oneDatePrefilterScale p a) ^ 4 / a),
      ∀ i, Ioo (D.lo i * oneDatePrefilterScale p a / a) (D.hi i * oneDatePrefilterScale p a / a) ⊆
        Body.filling (nearestScale (oneDateSoftCentre p e)) := by
  let γ := lower ^ (3 / 5 : ℝ) / 2
  have hγ : 0 < γ := half_pos (Real.rpow_pos_of_pos hlo _)
  have hRat : ∀ᶠ m : ℝ in atTop, m / 2 ≤ nearestScale m ∧ nearestScale m ≤ 2 * m := by
    filter_upwards [nearestScale_div_tendsto.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
      nearestScale_div_tendsto.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
      eventually_gt_atTop (0 : ℝ)] with m hl hu hm
    exact ⟨by linarith [(lt_div_iff₀ hm).mp hl], ((div_lt_iff₀ hm).mp hu).le⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hRat
  filter_upwards [oneDate_prefilter_bands_in_rescaled_filling p D hγ (show (0 : ℝ) < 2 by norm_num),
    eventually_ge_atTop (m₀ / (lower ^ (3 / 5 : ℝ))), eventually_gt_atTop (0 : ℝ)] with a hBand hLarge ha
  intro e he
  have hCentre := physicalSoftCentre_range p ha hlo.le he
  have hm : m₀ ≤ oneDateSoftCentre p e := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hlo (3 / 5 : ℝ))).mp hLarge
    exact (by simpa only [mul_comm] using h : m₀ ≤ lower ^ (3 / 5 : ℝ) * a).trans hCentre.1
  have hR := hm₀ _ hm
  apply hBand _ ⟨?_, hR.2.trans (mul_le_mul_of_nonneg_left hCentre.2 (by norm_num))⟩
  dsimp [γ]
  linarith only [hCentre.1, hR.1]

end QG.Scalar.Laboratory
