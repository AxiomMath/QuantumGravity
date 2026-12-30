import QG.Scalar.BlackHoles.Barriers.Apertures.LowCell
import QG.Scalar.BlackHoles.Barriers.Apertures.InterpolationNoiseTransmission
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Relative error in the power and entropy cell integrals. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped ENNReal

namespace QG.Scalar.Barriers

private theorem boson_deriv_at {x : ℝ} (hx : 0 < x) :
    HasDerivAt boson (Real.log (1 + x) - Real.log x) x := by
  have h := (Real.hasDerivAt_mul_log (x := 1 + x) (by positivity)).comp x
    ((hasDerivAt_id x).const_add 1)
  convert h.sub (Real.hasDerivAt_mul_log hx.ne') using 1
  · rfl
  · simp only [mul_one]
    ring

/-- Boson entropy is concave all the way to zero. -/
theorem boson_concave_nonneg : ConcaveOn ℝ (Ici 0) boson := by
  have hcont : Continuous boson := by
    unfold boson
    exact (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1 + x) by fun_prop)).sub
      Real.continuous_mul_log
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont.continuousOn
  · rw [interior_Ici]
    exact fun x hx => (boson_deriv_at hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(boson_deriv_at hx).deriv, (boson_deriv_at hy).deriv]
    have he (t : ℝ) (ht : 0 < t) :
        Real.log (1 + t) - Real.log t = Real.log (1 + t⁻¹) := by
      rw [← Real.log_div (show 1 + t ≠ 0 by positivity) ht.ne']
      congr 1
      field_simp
      ring
    rw [he x hx, he y hy]
    have hy' : 0 < y := hy
    exact Real.log_le_log (show 0 < 1 + y⁻¹ by positivity) (add_le_add (le_refl 1) (inv_anti₀ hx hxy))

private theorem boson_zero : boson 0 = 0 := by simp [boson]

private theorem boson_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    boson x ≤ boson y := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · rcases eq_or_lt_of_le hxy with rfl | hy
    · exact le_rfl
    · rw [boson_zero]; exact (boson_pos hy).le
  · exact boson_monotone_pos hx (hx.trans_le hxy) hxy

private theorem boson_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ boson x :=
  boson_zero ▸ boson_mono_nonneg le_rfl hx

/-- Concavity from zero gives the lower scaling inequality for contractions. -/
theorem boson_scale_contract {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    a * boson x ≤ boson (a * x) := by
  simpa only [smul_eq_mul, mul_zero, add_zero, boson_zero] using
    boson_concave_nonneg.2 hx (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) ha (sub_nonneg.mpr ha₁)
      (by ring)

private theorem boson_scale_expand {x a : ℝ} (hx : 0 ≤ x) (ha : 1 ≤ a) :
    boson (a * x) ≤ a * boson x := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have h := boson_scale_contract (mul_nonneg ha₀.le hx) (inv_nonneg.mpr ha₀.le) (inv_le_one_of_one_le₀ ha)
  rw [← mul_assoc, inv_mul_cancel₀ ha₀.ne', one_mul] at h
  rw [mul_comm a (boson x)]
  exact (div_le_iff₀ ha₀).mp (by simpa only [div_eq_inv_mul] using h)

/-- An occupation multiplier in [1−e, 1+e] yields the same entropy multipliers. -/
theorem boson_relative_bounds {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e)
    (hlo : (1 - e) * x ≤ y) (hhi : y ≤ (1 + e) * x) :
    (1 - e) * boson x ≤ boson y ∧ boson y ≤ (1 + e) * boson x := by
  constructor
  · by_cases he₁ : e ≤ 1
    · have ha := sub_nonneg.mpr he₁
      exact (boson_scale_contract hx ha (by linarith)).trans (boson_mono_nonneg (mul_nonneg ha hx) hlo)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (boson_nonneg hx)).trans (boson_nonneg hy)
  · exact (boson_mono_nonneg hy hhi).trans (boson_scale_expand hx (by linarith))

/-- Occupation computed from the inverse squared modulus of an approximate amplitude. -/
def approximatedOccupation (P : ℝ → ℂ) (z : ℝ) : ℝ :=
  (1 / ‖P z‖ ^ 2) * thermal z

private theorem approximatedOccupation_nonneg (P : ℝ → ℂ) {z : ℝ} (hz : 0 < z) :
    0 ≤ approximatedOccupation P z :=
  mul_nonneg (by positivity) (thermal_pos hz).le

theorem occupation_relative_bounds (F : Barrier) (i : ModeIndex) (P : ℝ → ℂ)
    {z ε : ℝ} (hz : 0 < z) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (h : ‖P z - F.A i.type i.degree z‖ ≤ ε * ‖F.A i.type i.degree z‖) :
    (1 - 3 * ε) * approximatedOccupation P z ≤ occupation F i z ∧
      occupation F i z ≤ (1 + 3 * ε) * approximatedOccupation P z := by
  obtain ⟨hlo, hhi⟩ := transmission_relative_bounds F i hz hε hε₁ h
  have ht := (thermal_pos hz).le
  constructor
  · simpa only [approximatedOccupation, occupation, div_eq_mul_inv, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hlo ht
  · simpa only [approximatedOccupation, occupation, div_eq_mul_inv, one_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right hhi ht

/-- The nonnegative rate integral of one real integrand over one Lebesgue cell. -/
def thermalCellIntegral (l h : ℝ) (g : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ioc l h, ENNReal.ofReal (g z / (2 * Real.pi))

private theorem thermalCellIntegral_compare {l h a b : ℝ} {f g : ℝ → ℝ}
    (hg : ∀ z ∈ Ioc l h, 0 ≤ g z) (hlo : ∀ z ∈ Ioc l h, a * g z ≤ f z)
    (hhi : ∀ z ∈ Ioc l h, f z ≤ b * g z) :
    ENNReal.ofReal a * thermalCellIntegral l h g ≤ thermalCellIntegral l h f ∧
      thermalCellIntegral l h f ≤ ENNReal.ofReal b * thermalCellIntegral l h g := by
  have hd : 0 ≤ 2 * Real.pi := by positivity
  have he (z : ℝ) (hz : z ∈ Ioc l h) (c : ℝ) :
      ENNReal.ofReal c * ENNReal.ofReal (g z / (2 * Real.pi)) =
        ENNReal.ofReal ((c * g z) / (2 * Real.pi)) := by
    rw [← ENNReal.ofReal_mul' (div_nonneg (hg z hz) hd), mul_div_assoc]
  unfold thermalCellIntegral
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun z hz => by
      rw [he z hz]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hlo z hz) hd)
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun z hz => by
      rw [he z hz]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hhi z hz) hd)

theorem power_cell_relative_bounds (F : Barrier) (i : ModeIndex) (P : ℝ → ℂ)
    {l h ε : ℝ} (hl : 0 ≤ l) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hP : ∀ z ∈ Ioc l h, ‖P z - F.A i.type i.degree z‖ ≤ ε * ‖F.A i.type i.degree z‖) :
    ENNReal.ofReal (1 - 3 * ε) * thermalCellIntegral l h (fun z => z * approximatedOccupation P z) ≤
      thermalCellIntegral l h (fun z => z * occupation F i z) ∧
    thermalCellIntegral l h (fun z => z * occupation F i z) ≤
      ENNReal.ofReal (1 + 3 * ε) * thermalCellIntegral l h (fun z => z * approximatedOccupation P z) := by
  have hzpos (z : ℝ) (hz : z ∈ Ioc l h) : 0 < z := hl.trans_lt hz.1
  refine thermalCellIntegral_compare (fun z hz =>
    mul_nonneg (hzpos z hz).le (approximatedOccupation_nonneg P (hzpos z hz))) ?_ ?_
  · intro z hz
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (occupation_relative_bounds F i P (hzpos z hz) hε hε₁ (hP z hz)).1
      (hzpos z hz).le
  · intro z hz
    rw [mul_left_comm (1 + 3 * ε)]
    exact mul_le_mul_of_nonneg_left (occupation_relative_bounds F i P (hzpos z hz) hε hε₁ (hP z hz)).2
      (hzpos z hz).le

theorem entropy_cell_relative_bounds (F : Barrier) (i : ModeIndex) (P : ℝ → ℂ)
    {l h ε : ℝ} (hl : 0 ≤ l) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hP : ∀ z ∈ Ioc l h, ‖P z - F.A i.type i.degree z‖ ≤ ε * ‖F.A i.type i.degree z‖) :
    ENNReal.ofReal (1 - 3 * ε) * thermalCellIntegral l h (fun z => boson (approximatedOccupation P z)) ≤
      thermalCellIntegral l h (fun z => boson (occupation F i z)) ∧
    thermalCellIntegral l h (fun z => boson (occupation F i z)) ≤
      ENNReal.ofReal (1 + 3 * ε) * thermalCellIntegral l h (fun z => boson (approximatedOccupation P z)) := by
  have hrel (z : ℝ) (hz : z ∈ Ioc l h) :
      (1 - 3 * ε) * boson (approximatedOccupation P z) ≤ boson (occupation F i z) ∧
        boson (occupation F i z) ≤ (1 + 3 * ε) * boson (approximatedOccupation P z) := by
    have hzpos : 0 < z := hl.trans_lt hz.1
    obtain ⟨hlo, hhi⟩ := occupation_relative_bounds F i P hzpos hε hε₁ (hP z hz)
    exact boson_relative_bounds (approximatedOccupation_nonneg P hzpos) (occupation_pos F i hzpos).le
      (by positivity) hlo hhi
  exact thermalCellIntegral_compare
    (fun z hz => boson_nonneg (approximatedOccupation_nonneg P (hl.trans_lt hz.1)))
    (fun z hz => (hrel z hz).1) (fun z hz => (hrel z hz).2)

end QG.Scalar.Barriers
