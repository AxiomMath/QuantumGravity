import QG.Scalar.Laboratory.Controls.ScoreScale
import QG.Scalar.Laboratory.Controls.ScoreNorms
import QG.Scalar.Laboratory.Controls.ScoreAmplitude

/-! The resolved high aperture slots retain their physical frequency after demodulation. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson.Labels

theorem tone_abs_le (s : Option (Fin 40)) : |tone s| ≤ 139 := by
  cases s with
  | none => simp [tone]
  | some i =>
    have hi : (i.val : ℝ) ≤ 39 := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have hp : 0 ≤ 100 + (i.val : ℝ) := by positivity
    have hs : |side i| = 1 := by
      by_cases h : i.val % 4 = 0 ∨ i.val % 4 = 3 <;> simp [side, h]
    rw [tone, abs_mul, hs, one_mul, abs_of_nonneg hp]
    linarith

/-- The selected aperture shell keeps its high momentum between explicit
multiples of the carrier. These bounds are independent of the reading
and of the selected mode within the high slot. -/
theorem apertureHigh_frequency {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (i : Fin d) {slot : Fin 40} (ht : Z.tag i = some slot)
    (hj : 1 ≤ j) {ξ : Space3} (hξ : ξ ∈ Function.support (Z.f i)) :
    99 * carrier j ≤ c.length * ‖ξ‖ ∧ c.length * ‖ξ‖ ≤ 140 * carrier j := by
  have hs := ((Z.finite.2 i).2 ξ hξ).2
  rw [ht] at hs
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpow : (j : ℝ)^(-3:ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hj' (by norm_num)
  have hB := abs_lt.mp (hs.1.trans_le hjpow)
  have hCarrier := one_le_carrier j
  have hi : (slot.val : ℝ) ≤ 39 := by exact_mod_cast (Nat.le_of_lt_succ slot.isLt)
  have hmin : 100 * carrier j ≤ bandSlot j slot := by
    unfold bandSlot
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (zero_le_one.trans hCarrier)
  have hmax : bandSlot j slot ≤ 139 * carrier j := by
    unfold bandSlot
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hCarrier)
  constructor <;> linarith

/-- The same shell bounds in the spatial Fourier coordinate of the
canonical score price, before dividing the high velocity. -/
theorem apertureHigh_shift {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (i : Fin d) {slot : Fin 40} (ht : Z.tag i = some slot)
    (hj : 1 ≤ j) {k : Space3} (a : Component)
    (hk : let b := physicalS j * c.length
          let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
          Z.f i (b⁻¹ • (k + q)) a ≠ 0) :
    let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
    let Q := physicalS j * carrier j
    ‖k‖ ≤ Z.R ∧ 99 * Q ≤ ‖k + q‖ ∧ ‖k + q‖ ≤ 140 * Q := by
  let b := physicalS j * c.length
  let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
  let ξ := b⁻¹ • (k + q)
  have hξ : ξ ∈ Function.support (Z.f i) := fun h => hk (congrFun h a)
  have hb : 0 < b := apertureLength_pos c j
  have hS := physicalS_pos_score j
  have hShift : b • ξ = k + q := smul_inv_smul₀ hb.ne' _
  have hNorm : physicalS j * (c.length * ‖ξ‖) = ‖k + q‖ := by
    calc
      _ = b * ‖ξ‖ := by unfold b; ring
      _ = ‖b • ξ‖ := (norm_smul b ξ).trans (by rw [Real.norm_of_nonneg hb.le]) |>.symm
      _ = _ := congrArg norm hShift
  have hsmall := ((Z.finite.2 i).2 ξ hξ).1
  change ‖b • ξ - q‖ ≤ Z.R at hsmall
  rw [hShift, add_sub_cancel_right] at hsmall
  have hband := apertureHigh_frequency Z i ht hj hξ
  change ‖k‖ ≤ Z.R ∧ 99 * (physicalS j * carrier j) ≤ ‖k + q‖ ∧
    ‖k + q‖ ≤ 140 * (physicalS j * carrier j)
  refine ⟨hsmall, ?_, ?_⟩
  · rw [← hNorm, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left hband.1 hS.le
  · rw [← hNorm]
    exact (mul_le_mul_of_nonneg_left hband.2 hS.le).trans (by ring_nf; rfl)

private def highBall (R : ℝ) : ℝ≥0∞ :=
  1 + volume (Metric.closedBall (0 : Space3) R) ^ (1/2 : ℝ)

private def highCoefficient (h R : ℝ) (s : ℕ) : ℝ :=
  (Real.sqrt (1 + (139 : ℝ)^2) * Real.sqrt (1 + R^2))^s *
    (Real.sqrt (2*h) / 2) * Real.sqrt 140

/-- Common coefficient for the four high single-tone prices. -/
def scoreHighConstant (c : Constants) (R : ℝ) (s : ℕ) : ℝ≥0∞ :=
  highBall R * ENNReal.ofReal (highCoefficient c.hbar R s / c.length)

theorem scoreHighConstant_lt_top (c : Constants) (R : ℝ) (s : ℕ) :
    scoreHighConstant c R s < ⊤ := by
  have hV : volume (Metric.closedBall (0 : Space3) R) < ⊤ := measure_closedBall_lt_top
  exact ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.rpow_lt_top_of_nonneg (by norm_num) hV.ne⟩)
    ENNReal.ofReal_lt_top

private theorem highJacobian {b : ℝ} (hb : 0 < b) (D : ℝ) (hD : 0 ≤ D) :
    ENNReal.ofReal ((b^3)⁻¹ * Real.sqrt b * D) * ENNReal.ofReal (b ^ (3/2 : ℝ)) =
      ENNReal.ofReal (D / b) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hp : Real.sqrt b * b ^ (3/2 : ℝ) = b^2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb, show (1/2 : ℝ) + 3/2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  calc
    _ = (b^3)⁻¹ * (Real.sqrt b * b ^ (3/2 : ℝ)) * D := by ring
    _ = _ := by rw [hp]; field_simp

private def highCombined (g : Space3 → ℂ) : ℝ≥0∞ :=
  eLpNorm g 1 volume + eLpNorm g 2 volume

private theorem highMultiplier_price {c : Constants} {x : Realized c} {w : Field x}
    {j d : ℕ} (Z : Aperture w j d) (i : Fin d) (a : Component) (z : ℂ) (s : ℕ)
    {M : Space3 → ℂ} (hm : AEStronglyMeasurable M volume) {r : ℝ} (hr : 0 ≤ r)
    (hM : let b := physicalS j * c.length
          let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
          ∀ k, Z.f i (b⁻¹ • (k + q)) a ≠ 0 →
            ‖M k‖ ≤ (b^3)⁻¹ * Real.sqrt b * (highCoefficient c.hbar Z.R s * r)) :
    let b := physicalS j * c.length
    let q := (tone (Z.tag i) * physicalS j * carrier j) • axis 2
    highCombined (fun k => M k * (z * Z.f i (b⁻¹ • (k + q)) a)) ≤
      scoreHighConstant c Z.R s * (‖z‖ₑ * ENNReal.ofReal ((physicalS j)⁻¹ * r)) := by
  let b := physicalS j * c.length
  let A := highCoefficient c.hbar Z.R s
  have hb : 0 < b := apertureLength_pos c j
  have hS := physicalS_pos_score j
  have hlen : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hA : 0 ≤ A := by unfold A highCoefficient; positivity
  obtain ⟨h₂, h₁⟩ := apertureComponent_multiplier_norms Z i a z hm hM
  dsimp only at h₂ h₁ ⊢
  have hj : ENNReal.ofReal (((physicalS j * c.length)^3)⁻¹ *
      Real.sqrt (physicalS j * c.length) * (highCoefficient c.hbar Z.R s * r)) *
        ENNReal.ofReal ((physicalS j * c.length) ^ (3/2 : ℝ)) =
      ENNReal.ofReal (A * r / b) := highJacobian hb _ (mul_nonneg hA hr)
  rw [hj] at h₂ h₁
  have hsep : ENNReal.ofReal (A * r / b) =
      ENNReal.ofReal (A / c.length) * ENNReal.ofReal ((physicalS j)⁻¹ * r) := by
    rw [← ENNReal.ofReal_mul (div_nonneg hA hlen.le)]
    congr 1
    unfold b
    field_simp
  unfold highCombined scoreHighConstant highBall
  exact (add_le_add h₁ h₂).trans_eq (by rw [hsep]; unfold A; ring)

private def highW (l : ℝ) (s : ℕ) (k : Space3) : ℝ :=
  (Real.sqrt (1 + l^2) * bracket k)^s

private def highQWeight (h b l : ℝ) (s : ℕ) (k q : Space3) : ℝ :=
  highW l s k * (b^3)⁻¹ * (Real.sqrt (2*h) / 2) * (Real.sqrt ‖b⁻¹ • (k+q)‖)⁻¹

private def highPWeight (h b l : ℝ) (s : ℕ) (k q : Space3) : ℝ :=
  highW l s k * (b^3)⁻¹ * b * (Real.sqrt (2*h) / 2) * Real.sqrt ‖b⁻¹ • (k+q)‖

private theorem highWeight_bounds {h b l R Q : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hQ : 0 < Q) (hl : |l| ≤ 139) (s : ℕ) (k q : Space3)
    (hk : ‖k‖ ≤ R) (hlo : 99 * Q ≤ ‖k+q‖) (hhi : ‖k+q‖ ≤ 140 * Q) :
    let B := (b^3)⁻¹ * Real.sqrt b
    let A := highCoefficient h R s
    highQWeight h b l s k q ≤ B * (A * (Real.sqrt Q)⁻¹) ∧
    highPWeight h b l s k q / bracket (k+q) ≤ B * (A * (Real.sqrt Q)⁻¹) ∧
    highPWeight h b l s k q ≤ B * (A * Real.sqrt Q) ∧
    ∀ m : Axis, ‖(k+q) m‖ * highQWeight h b l s k q ≤ B * (A * Real.sqrt Q) := by
  let t := ‖k+q‖
  have htQ : Q ≤ t := by dsimp [t]; linarith
  have ht : 0 < t := hQ.trans_le htQ
  have ht₀ := ht.le
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hW : highW l s k ≤ (Real.sqrt (1 + (139 : ℝ)^2) * Real.sqrt (1 + R^2))^s := by
    unfold highW bracket
    have hlsq : l^2 ≤ (139 : ℝ)^2 := sq_le_sq.mpr (by simpa using hl)
    gcongr
  have hroot : Real.sqrt ‖b⁻¹ • (k+q)‖ = (Real.sqrt b)⁻¹ * Real.sqrt t := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
      Real.sqrt_mul (inv_nonneg.mpr hb.le), Real.sqrt_inv]
  have hs₂ : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
    apply (mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hb).ne').2
    rw [← pow_two, Real.sq_sqrt hb.le]
  let L := (b^3)⁻¹ * Real.sqrt b * (highW l s k * (Real.sqrt (2*h) / 2))
  let U := (b^3)⁻¹ * Real.sqrt b *
    ((Real.sqrt (1 + (139 : ℝ)^2) * Real.sqrt (1 + R^2))^s * (Real.sqrt (2*h) / 2))
  have hL : L ≤ U := by unfold L U; gcongr
  have hL₀ : 0 ≤ L := by unfold L highW bracket; positivity
  have hU₀ : 0 ≤ U := hL₀.trans hL
  have hEqQ : highQWeight h b l s k q = L * (Real.sqrt t)⁻¹ := by
    unfold highQWeight L
    rw [hroot, mul_inv, inv_inv]
    ring
  have hEqP : highPWeight h b l s k q = L * Real.sqrt t := by
    unfold highPWeight L
    rw [hroot]
    calc
      _ = (b^3)⁻¹ * (b * (Real.sqrt b)⁻¹) *
          (highW l s k * (Real.sqrt (2*h) / 2)) * Real.sqrt t := by ring
      _ = _ := by rw [hs₂]
  have hqin : (Real.sqrt t)⁻¹ ≤ (Real.sqrt Q)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (Real.sqrt_pos.2 hQ)
      (Real.sqrt_le_sqrt htQ)
  have hpin : Real.sqrt t ≤ Real.sqrt 140 * Real.sqrt Q := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 140)]
    exact Real.sqrt_le_sqrt hhi
  have hdiv : Real.sqrt t / bracket (k+q) ≤ (Real.sqrt t)⁻¹ := by
    have hbr : t ≤ bracket (k+q) := by
      unfold bracket
      apply Real.le_sqrt_of_sq_le
      dsimp [t]
      linarith
    have hst := Real.sqrt_pos.2 ht
    apply (div_le_iff₀ (ht.trans_le hbr)).mpr
    apply (le_inv_mul_iff₀ hst).2
    rw [← pow_two, Real.sq_sqrt ht₀]
    exact hbr
  have h140 : 1 ≤ Real.sqrt 140 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 140)
  have hsmall : U * (Real.sqrt Q)⁻¹ ≤ U * Real.sqrt 140 * (Real.sqrt Q)⁻¹ := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hU₀ h140) (by positivity)
  have hD (m : Axis) : ‖(k+q) m‖ * (Real.sqrt t)⁻¹ ≤ Real.sqrt t := by
    calc
      _ ≤ t * (Real.sqrt t)⁻¹ := mul_le_mul_of_nonneg_right
        (PiLp.norm_apply_le (k+q) m) (by positivity)
      _ = _ := by
        apply (mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr ht).ne').2
        rw [← pow_two, Real.sq_sqrt ht₀]
  dsimp only
  have hA (r : ℝ) : (b^3)⁻¹ * Real.sqrt b * (highCoefficient h R s * r) = U * Real.sqrt 140 * r := by
    unfold U highCoefficient
    ring
  rw [hEqQ, hEqP, hA, hA]
  refine ⟨?_, ?_, ?_, fun m => ?_⟩
  · exact (mul_le_mul hL hqin (by positivity) hU₀).trans hsmall
  · rw [mul_div_assoc]
    exact (mul_le_mul hL (hdiv.trans hqin) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hU₀).trans hsmall
  · rw [mul_assoc U]
    exact mul_le_mul hL hpin (by positivity) hU₀
  · rw [mul_left_comm, mul_assoc U]
    exact mul_le_mul hL ((hD m).trans hpin) (by positivity) hU₀

private theorem highPrice_congr {F G : Space3 → ℂ} {B : ℝ≥0∞} (h : F =ᵐ[volume] G)
    (hG : highCombined G ≤ B) : eLpNorm F 1 volume + eLpNorm F 2 volume ≤ B := by
  rwa [eLpNorm_congr_ae h, eLpNorm_congr_ae h]

/-- Weighted prices of the positive Fourier tone of a single resolved high
aperture slot. The derivative carries the shifted physical momentum. -/
theorem apertureHigh_weighted_rows {c : Constants} {x : Realized c} {w : Field x} {j d : ℕ}
    (Z : Aperture w j d) (i : Fin d) {slot : Fin 40} (ht : Z.tag i = some slot) (hj : 1 ≤ j)
    (u v : Label) (z : ℂ) (hu : amplitude c.hbar u = z • Z.f i)
    (hv : amplitude c.hbar v = Complex.I • (z • Z.f i)) (s : ℕ) (a : Component) (m : Axis) :
    let b := physicalS j * c.length
    let Q := physicalS j * carrier j
    let l := tone (Z.tag i)
    let q := (l * physicalS j * carrier j) • axis 2
    let U (y : Label) (k : Space3) := transform (fun p => sliceComponent a y.1 (b • p)) (k+q)
    let V (y : Label) (k : Space3) := transform (fun p => b * sliceComponent a y.2 (b • p)) (k+q)
    let F := fun k => (((Real.sqrt (1 + l^2) * bracket k)^s : ℝ) : ℂ) *
      ((U u k - Complex.I * U v k) / 2)
    let G := fun k => (((Real.sqrt (1 + l^2) * bracket k)^s : ℝ) : ℂ) *
      ((V u k - Complex.I * V v k) / 2)
    let G' := fun k => G k / (bracket (k+q) : ℂ)
    let D := fun k => Complex.I * ((k+q) m : ℂ) * F k
    let Bsmall := scoreHighConstant c Z.R s * (‖z‖ₑ *
      ENNReal.ofReal ((physicalS j)⁻¹ * (Real.sqrt Q)⁻¹))
    let Blarge := scoreHighConstant c Z.R s * (‖z‖ₑ *
      ENNReal.ofReal ((physicalS j)⁻¹ * Real.sqrt Q))
    (eLpNorm F 1 volume + eLpNorm F 2 volume ≤ Bsmall) ∧
    (eLpNorm G' 1 volume + eLpNorm G' 2 volume ≤ Bsmall) ∧
    (eLpNorm G 1 volume + eLpNorm G 2 volume ≤ Blarge) ∧
    (eLpNorm D 1 volume + eLpNorm D 2 volume ≤ Blarge) := by
  let b := physicalS j * c.length
  let Q := physicalS j * carrier j
  let l := tone (Z.tag i)
  let q := (l * physicalS j * carrier j) • axis 2
  let Mq := fun k => (highQWeight c.hbar b l s k q : ℂ)
  let Mp := fun k => -Complex.I * (highPWeight c.hbar b l s k q : ℂ)
  let Mpd := fun k => Mp k / (bracket (k+q) : ℂ)
  let Md := fun k => Complex.I * ((k+q) m : ℂ) * Mq k
  have hb : 0 < b := apertureLength_pos c j
  have hQ : 0 < Q := mul_pos (physicalS_pos_score j) (zero_lt_one.trans_le (one_le_carrier j))
  have hqa : 0 ≤ (Real.sqrt Q)⁻¹ := by positivity
  have hpa : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
  have hQm : Measurable Mq := by unfold Mq highQWeight highW bracket; fun_prop
  have hPm : Measurable Mp := by unfold Mp highPWeight highW bracket; fun_prop
  have hPdm : Measurable Mpd := hPm.div (by unfold bracket; fun_prop)
  have hDm : Measurable Md := (measurable_const.mul (by fun_prop)).mul hQm
  have hq₀ (k : Space3) : 0 ≤ highQWeight c.hbar b l s k q := by
    unfold highQWeight highW bracket
    positivity
  have hp₀ (k : Space3) : 0 ≤ highPWeight c.hbar b l s k q := by
    unfold highPWeight highW bracket
    positivity
  have hweights (k : Space3) (hk : Z.f i (b⁻¹ • (k+q)) a ≠ 0) := by
    obtain ⟨hball, hlo, hhi⟩ := apertureHigh_shift Z i ht hj a hk
    exact highWeight_bounds (h := c.hbar) hb Z.finite.1 hQ (tone_abs_le (Z.tag i))
      s k q hball hlo hhi
  have hqb (k : Space3) (hk : Z.f i (b⁻¹ • (k+q)) a ≠ 0) :
      ‖Mq k‖ ≤ (b^3)⁻¹ * Real.sqrt b * (highCoefficient c.hbar Z.R s * (Real.sqrt Q)⁻¹) := by
    rw [show Mq k = _ from rfl, Complex.norm_real, Real.norm_of_nonneg (hq₀ k)]
    exact (hweights k hk).1
  have hpb (k : Space3) (hk : Z.f i (b⁻¹ • (k+q)) a ≠ 0) :
      ‖Mp k‖ ≤ (b^3)⁻¹ * Real.sqrt b * (highCoefficient c.hbar Z.R s * Real.sqrt Q) := by
    rw [show Mp k = _ from rfl, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (hp₀ k)]
    exact (hweights k hk).2.2.1
  have hpdb (k : Space3) (hk : Z.f i (b⁻¹ • (k+q)) a ≠ 0) :
      ‖Mpd k‖ ≤ (b^3)⁻¹ * Real.sqrt b * (highCoefficient c.hbar Z.R s * (Real.sqrt Q)⁻¹) := by
    have hbr : 0 ≤ bracket (k+q) := Real.sqrt_nonneg _
    rw [show Mpd k = _ from rfl, norm_div, show Mp k = _ from rfl, norm_mul,
      norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hp₀ k), Real.norm_of_nonneg hbr]
    exact (hweights k hk).2.1
  have hdb (k : Space3) (hk : Z.f i (b⁻¹ • (k+q)) a ≠ 0) :
      ‖Md k‖ ≤ (b^3)⁻¹ * Real.sqrt b * (highCoefficient c.hbar Z.R s * Real.sqrt Q) := by
    rw [show Md k = _ from rfl, norm_mul, norm_mul, Complex.norm_I, one_mul,
      show Mq k = _ from rfl, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hq₀ k)]
    exact (hweights k hk).2.2.2 m
  have hsmall := highMultiplier_price Z i a z s hQm.aestronglyMeasurable hqa hqb
  have hdiv := highMultiplier_price Z i a z s hPdm.aestronglyMeasurable hqa hpdb
  have hlarge := highMultiplier_price Z i a z s hPm.aestronglyMeasurable hpa hpb
  have hderiv := highMultiplier_price Z i a z s hDm.aestronglyMeasurable hpa hdb
  have hnon : ∀ᵐ k : Space3 ∂volume, k+q ≠ 0 := by
    apply ae_iff.mpr
    convert (measure_singleton (-q) : volume ({-q} : Set Space3) = 0) using 2
    ext k
    simp [eq_neg_iff_add_eq_zero]
  dsimp only
  refine ⟨highPrice_congr ?_ hsmall, highPrice_congr ?_ hdiv,
    highPrice_congr ?_ hlarge, highPrice_congr ?_ hderiv⟩
  all_goals
    filter_upwards [hnon] with k hk
    obtain ⟨hqp, hpp, _, _⟩ := scoreFourier_dilated_quadratures c.quantum hb u v hu hv hk a
    dsimp only [b, q, l] at hqp hpp
    dsimp only [Mq, Mp, Mpd, Md, highQWeight, highPWeight, highW, b, q, l]
    first | rw [hqp] | rw [hpp]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring

end QG.Scalar.Laboratory
