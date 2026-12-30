import QG.Scalar.Measurements.Stations.Waves.StationWaveBase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Comparison of the cap density in the areal and affine coordinates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationCapScale {L a x s d v y W : ℝ} (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hx : 0 < x) (hxL : x ≤ L) (hs : 0 < s)
    (hxs : x ≤ L * s) (hsx : s ≤ L * x)
    (hd : L⁻¹ ≤ d ∧ d ≤ L)
    (hw : 1 + a * L⁻¹ / x^2 ≤ W ∧ W ≤ 1 + a * L / x^2) :
    d * (v^2 + W * y^2) ≤ L * (2 * L^4) * ((v * d)^2 + a * (y / s)^2) ∧
    (v * d)^2 + a * (y / s)^2 ≤ L * (2 * L^4) * (d * (v^2 + W * y^2)) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hd₀ : 0 ≤ d := (inv_nonneg.mpr hLpos.le).trans hd.1
  have hLd : 1 ≤ L * d := by
    simpa only [mul_inv_cancel₀ hLpos.ne'] using mul_le_mul_of_nonneg_left hd.1 hLpos.le
  have hW₀ : 0 ≤ W := le_trans (by positivity) hw.1
  have hD₂ : L^2 ≤ 2 * L^4 :=
    (pow_le_pow_right₀ hL (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hD₃ : L^3 ≤ 2 * L^4 :=
    (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hQuot {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ L * p) :
      (y / p)^2 ≤ L^2 * (y / q)^2 := calc
    _ = (q / p)^2 * (y / q)^2 := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hq.le hp.le) ((div_le_iff₀ hp).2 hqp) _) (sq_nonneg _)
  have hwUpper : W ≤ 2 * L^2 * a / x^2 := by
    have h₁ : 1 ≤ L^2 * a / x^2 :=
      (le_div_iff₀ (sq_pos_of_pos hx)).2 (by
        rw [one_mul]
        exact (pow_le_pow_left₀ hx.le hxL _).trans
          (le_mul_of_one_le_right (sq_nonneg _) ha))
    have h₂ : a * L / x^2 ≤ L^2 * a / x^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      rw [mul_comm a L]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide : 2 ≠ 0)) ha₀
    refine hw.2.trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring
  have hwLower : a / x^2 ≤ L * W := calc
    _ = L * (a * L⁻¹ / x^2) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans hw.1) hLpos.le
  have hDerivativeUpper : v^2 ≤ L^2 * (v * d)^2 := calc
    _ ≤ (L * d)^2 * v^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hLd)
    _ = _ := by ring
  have hDerivativeLower : (v * d)^2 ≤ L^2 * v^2 := by
    rw [mul_pow, mul_comm (v^2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd₀ hd.2 _) (sq_nonneg _)
  have hMassUpper : W * y^2 ≤ (2 * L^4) * (a * (y / s)^2) := calc
    _ ≤ (2 * L^2 * a / x^2) * y^2 := mul_le_mul_of_nonneg_right hwUpper (sq_nonneg _)
    _ = (2 * L^2 * a) * (y / x)^2 := by rw [div_pow]; ring
    _ ≤ (2 * L^2 * a) * (L^2 * (y / s)^2) :=
      mul_le_mul_of_nonneg_left (hQuot hx hs hsx) (by positivity)
    _ = _ := by ring
  have hMassLower : a * (y / s)^2 ≤ (2 * L^4) * (W * y^2) := calc
    _ ≤ a * (L^2 * (y / x)^2) := mul_le_mul_of_nonneg_left (hQuot hs hx hxs) ha₀
    _ = (L^2 * (a / x^2)) * y^2 := by rw [div_pow]; ring
    _ ≤ (L^2 * (L * W)) * y^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwLower (sq_nonneg _)) (sq_nonneg _)
    _ = L^3 * (W * y^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD₃ (by positivity)
  have hUpper : v^2 + W * y^2 ≤ (2 * L^4) * ((v * d)^2 + a * (y / s)^2) := by
    rw [mul_add]
    exact add_le_add (hDerivativeUpper.trans (mul_le_mul_of_nonneg_right hD₂ (sq_nonneg _)))
      hMassUpper
  have hLower : (v * d)^2 + a * (y / s)^2 ≤ (2 * L^4) * (v^2 + W * y^2) := by
    rw [mul_add]
    exact add_le_add (hDerivativeLower.trans (mul_le_mul_of_nonneg_right hD₂ (sq_nonneg _)))
      hMassLower
  constructor
  · calc
      _ ≤ L * (v^2 + W * y^2) := mul_le_mul_of_nonneg_right hd.2 (by positivity)
      _ ≤ L * ((2 * L^4) * ((v * d)^2 + a * (y / s)^2)) :=
        mul_le_mul_of_nonneg_left hUpper hLpos.le
      _ = _ := by ring
  · calc
      _ ≤ (2 * L^4) * (v^2 + W * y^2) := hLower
      _ ≤ (2 * L^4) * ((L * d) * (v^2 + W * y^2)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hLd) (by positivity)
      _ = _ := by ring

/-- The complete cap energies are equivalent under the controlled coordinate change. -/
theorem stationCapChange {L : ℝ} (hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ {a b B : ℝ}, 1 ≤ a → 0 < b → b ≤ L → 0 < B →
    ∀ (X g G w : ℝ → ℝ), StrictMonoOn X (Icc 0 B) →
    (∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 X s) → X 0 = 0 → X B = b →
    (∀ s ∈ Ioo 0 B, L⁻¹ ≤ deriv X s ∧ deriv X s ≤ L) →
    (∀ x ∈ Ioo 0 b, DifferentiableAt ℝ g x) →
    (∀ s ∈ Ioo 0 B, g (X s) = G s) →
    (∀ x ∈ Ioo 0 b, 1 + a * L⁻¹ / x^2 ≤ w x ∧ w x ≤ 1 + a * L / x^2) →
    let F := fun x => (deriv g x)^2 + w x * (g x)^2
    let H := fun s => (deriv G s)^2 + a * (G s / s)^2
    IntervalIntegrable F volume 0 b →
    IntervalIntegrable H volume 0 B ∧
    (∫ x in (0:ℝ)..b, F x) ≤ C * ∫ s in (0:ℝ)..B, H s ∧
    (∫ s in (0:ℝ)..B, H s) ≤ C * ∫ x in (0:ℝ)..b, F x := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  refine ⟨L * (2 * L^4), one_le_mul_of_one_le_of_one_le hL
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL)), ?_⟩
  intro a b B ha hb hbL hB X g G w hX hSmooth h₀ h₁ hd hg hG hw F H hFInt
  let K (s : ℝ) := deriv X s * F (X s)
  have hXDiff : ∀ s ∈ Icc 0 B, DifferentiableAt ℝ X s :=
    fun s hs => (hSmooth s hs).differentiableAt_one
  have hXCont : ContinuousOn X (Icc 0 B) :=
    fun s hs => (hXDiff s hs).continuousAt.continuousWithinAt
  have hImage : X '' Ioo 0 B = Ioo 0 b := by
    simpa only [h₀,h₁] using hXCont.image_Ioo_of_strictMonoOn hB.le hX
  have hWithin (s : ℝ) (hs : s ∈ Ioo 0 B) : HasDerivWithinAt X (deriv X s) (Ioo 0 B) s :=
    (hXDiff s (Ioo_subset_Icc_self hs)).hasDerivAt.hasDerivWithinAt
  have hMono : MonotoneOn X (Ioo 0 B) := hX.monotoneOn.mono Ioo_subset_Icc_self
  have hXs (s : ℝ) (hs : s ∈ Ioo 0 B) : X s ∈ Ioo 0 b :=
    hImage ▸ mem_image_of_mem X hs
  have hGDeriv (s : ℝ) (hs : s ∈ Ioo 0 B) :
      HasDerivAt G (deriv g (X s) * deriv X s) s := by
    apply ((hg (X s) (hXs s hs)).hasDerivAt.comp s
      (hXDiff s (Ioo_subset_Icc_self hs)).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
    exact (hG z hz).symm
  have hScale (s : ℝ) (hs : s ∈ Ioo 0 B) : X s ≤ L*s ∧ s ≤ L*X s := by
    have hSub : Icc 0 s ⊆ Icc 0 B := Icc_subset_Icc_right hs.2.le
    obtain ⟨c,hc,hSlope⟩ := exists_deriv_eq_slope X hs.1 (hXCont.mono hSub)
      (fun t ht => (hXDiff t (hSub (Ioo_subset_Icc_self ht))).differentiableWithinAt)
    rw [h₀,sub_zero,sub_zero] at hSlope
    obtain ⟨hl,hu⟩ := hd c ⟨hc.1,hc.2.trans hs.2⟩
    rw [hSlope] at hl hu
    refine ⟨(div_le_iff₀ hs.1).1 hu, ?_⟩
    have hm := (le_div_iff₀ hs.1).1 hl
    calc
      s = L * (L⁻¹ * s) := by rw [← mul_assoc,mul_inv_cancel₀ hLpos.ne',one_mul]
      _ ≤ L * X s := mul_le_mul_of_nonneg_left hm hLpos.le
  have hPoint (s : ℝ) (hs : s ∈ Ioo 0 B) :
      K s ≤ L * (2 * L^4) * H s ∧ H s ≤ L * (2 * L^4) * K s := by
    have hx := hXs s hs
    obtain ⟨hxs,hsx⟩ := hScale s hs
    simpa only [K,F,H,(hGDeriv s hs).deriv,hG s hs] using
      stationCapScale hL ha hx.1 (hx.2.le.trans hbL) hs.1 hxs hsx (hd s hs) (hw _ hx)
        (v := deriv g (X s)) (y := g (X s))
  have hFOn : IntegrableOn F (X '' Ioo 0 B) := by
    rw [hImage]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mp hFInt
  have hKOn : IntegrableOn K (Ioo 0 B) := by
    simpa only [K,smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo
        hWithin hMono F).mp hFOn
  have hKInt := (intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mpr hKOn
  have hGCont : ContinuousOn G (Ioo 0 B) :=
    fun s hs => (hGDeriv s hs).continuousAt.continuousWithinAt
  have hGm := hGCont.aemeasurable (μ := volume) measurableSet_Ioo
  have hHm : AEMeasurable H (volume.restrict (Ioo 0 B)) :=
    ((measurable_deriv G).aemeasurable.pow_const 2).add
      (aemeasurable_const.mul ((hGm.div measurable_id.aemeasurable).pow_const 2))
  have hHInt : IntervalIntegrable H volume 0 B := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hB.le).mpr
    show Integrable H (volume.restrict (Ioo 0 B))
    refine (hKOn.const_mul (L * (2 * L^4))).mono' hHm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (show 0 ≤ H s from by dsimp [H]; positivity)]
    exact (hPoint s hs).2
  have hChange : (∫ x in (0:ℝ)..b, F x) = ∫ s in (0:ℝ)..B, K s := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo, ← hImage,
      integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hWithin hMono F,
      intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo]
    rfl
  refine ⟨hHInt, ?_, ?_⟩
  · rw [hChange, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hB.le hKInt (hHInt.const_mul _)
      (fun s hs => (hPoint s hs).1)
  · rw [hChange, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hB.le hHInt (hKInt.const_mul _)
      (fun s hs => (hPoint s hs).2)

end QG.Scalar.Measurements.Stations
