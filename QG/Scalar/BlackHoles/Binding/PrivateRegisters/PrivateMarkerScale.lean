import QG.ScalarModel.BlackHoles.Binding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The primary and secondary physical markers obtained by dilating the same bank marker. -/

noncomputable section

open Filter

namespace QG.Scalar.Binding.PrivateMarkerScale

open QG.ScalarModel QG.ScalarModel.BH

/-- The common marker bank is evaluated at this scale. -/
def bank (primary : Bool) (a : ℝ) : ℝ :=
  if primary then (a ^ (1/4 : ℝ) + 1/2)^4 else a ^ (4/5 : ℝ)

/-- The physical frequency of a particle is multiplied by this factor in the bank. -/
def stretch (primary : Bool) (a : ℝ) : ℝ :=
  if primary then (a / bank true a) ^ (3/4 : ℝ) else a ^ (1/5 : ℝ)

theorem bank_pos (primary : Bool) {a : ℝ} (ha : 0 < a) : 0 < bank primary a := by
  cases primary
  · exact Real.rpow_pos_of_pos ha _
  · exact pow_pos (add_pos (Real.rpow_pos_of_pos ha _) (by norm_num)) _

theorem stretch_pos (primary : Bool) {a : ℝ} (ha : 0 < a) : 0 < stretch primary a := by
  cases primary
  · exact Real.rpow_pos_of_pos ha _
  · exact Real.rpow_pos_of_pos (div_pos ha (bank_pos true ha)) _

private theorem primary_bank_quarter {a : ℝ} (ha : 0 < a) :
    bank true a ^ (1/4 : ℝ) = a ^ (1/4 : ℝ) + 1/2 := by
  let t := a ^ (1/4 : ℝ) + 1/2
  have ht : 0 ≤ t := add_nonneg (Real.rpow_nonneg ha.le _) (by norm_num)
  change (t^4) ^ (1/4 : ℝ) = t
  rw [← Real.rpow_natCast_mul ht]
  norm_num

private theorem le_primary_bank {a : ℝ} (ha : 0 < a) : a ≤ bank true a := by
  have he : (a ^ (1/4 : ℝ))^4 = a := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  change a ≤ (a ^ (1/4 : ℝ) + 1/2)^4
  calc
    a = (a ^ (1/4 : ℝ))^4 := he.symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg ha.le _)
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1/2)) 4

theorem bank_ge (primary : Bool) {a : ℝ} (ha : 1 ≤ a) : a ^ (4/5 : ℝ) ≤ bank primary a := by
  cases primary
  · rfl
  · exact (Real.rpow_le_self_of_one_le ha (by norm_num)).trans
      (le_primary_bank (zero_lt_one.trans_le ha))

theorem bank_atTop (primary : Bool) : Tendsto (bank primary) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono fun _ ha => bank_ge primary ha)
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4/5))

theorem bank_mul_stretch_bounds (primary : Bool) {a : ℝ} (ha : 1 ≤ a) :
    a ≤ bank primary a * stretch primary a ∧ bank primary a * stretch primary a ≤ 2*a := by
  have hpos : 0 < a := zero_lt_one.trans_le ha
  cases primary
  · have he : bank false a * stretch false a = a := by
      change a ^ (4/5 : ℝ) * a ^ (1/5 : ℝ) = a
      rw [← Real.rpow_add hpos]
      norm_num
    rw [he]
    exact ⟨le_rfl, by linarith⟩
  · let A := bank true a
    have hA : 0 < A := bank_pos true hpos
    have hmul : A * stretch true a = a + a ^ (3/4 : ℝ) / 2 := by
      change A * (a / A) ^ (3/4 : ℝ) = _
      rw [Real.div_rpow hpos.le hA.le]
      calc
        _ = a ^ (3/4 : ℝ) * (A / A ^ (3/4 : ℝ)) := by ring
        _ = a ^ (3/4 : ℝ) * A ^ (1/4 : ℝ) := by
          congr 1
          calc
            _ = A ^ (1 : ℝ) / A ^ (3/4 : ℝ) := by rw [Real.rpow_one]
            _ = _ := by rw [← Real.rpow_sub hA]; norm_num
        _ = _ := by
          rw [primary_bank_quarter hpos, mul_add, ← Real.rpow_add hpos,
            show (3/4 : ℝ) + 1/4 = 1 by norm_num, Real.rpow_one]
          ring
    change a ≤ A * stretch true a ∧ A * stretch true a ≤ 2*a
    rw [hmul]
    constructor
    · linarith [Real.rpow_nonneg hpos.le (3/4 : ℝ)]
    · linarith [Real.rpow_le_self_of_one_le ha (by norm_num : (3/4 : ℝ) ≤ 1)]

/-- Both banks fit inside the original physical momentum radius after undoing the stretch. -/
theorem momentum_radius_le (primary : Bool) {a τ : ℝ} (ha : 1 ≤ a)
    (hτ : 0 < τ) (hτmax : τ ≤ 1/8) :
    bank primary a ^ (-1 + τ : ℝ) / stretch primary a ≤ a ^ (-1 + τ : ℝ) := by
  have hpos : 0 < a := zero_lt_one.trans_le ha
  cases primary
  · change (a ^ (4/5 : ℝ)) ^ (-1 + τ : ℝ) / a ^ (1/5 : ℝ) ≤ _
    rw [← Real.rpow_mul hpos.le, ← Real.rpow_sub hpos]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  · let A := bank true a
    have hA : 0 < A := bank_pos true hpos
    change A ^ (-1 + τ : ℝ) / (a / A) ^ (3/4 : ℝ) ≤ _
    rw [Real.div_rpow hpos.le hA.le, div_div_eq_mul_div, ← Real.rpow_add hA]
    calc
      _ ≤ a ^ (-1 + τ + 3/4 : ℝ) / a ^ (3/4 : ℝ) :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hpos (le_primary_bank hpos) (by linarith))
          (Real.rpow_nonneg hpos.le _)
      _ = _ := by rw [← Real.rpow_sub hpos]; congr 1; ring

/-- The rescaled bank marker is exactly the shifted primary marker, including its profile. -/
theorem primary_marker {a : ℝ} (ha : 0 < a) (h : ℝ) :
    Body.marker (bank true a) false (stretch true a * h) = Body.marker a true h := by
  let A := bank true a
  let s := stretch true a
  have hA : 0 < A := bank_pos true ha
  have hs : A ^ (3/4 : ℝ) * s = a ^ (3/4 : ℝ) := by
    change A ^ (3/4 : ℝ) * (a / A) ^ (3/4 : ℝ) = _
    rw [Real.div_rpow ha.le hA.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hA _).ne']
  have hcentre : A ^ (3/4 : ℝ) * A ^ (-1/2 : ℝ) = a ^ (1/4 : ℝ) + 1/2 := by
    rw [← Real.rpow_add hA, show (3/4 : ℝ) + (-1/2) = 1/4 by norm_num, primary_bank_quarter ha]
  have hc₁ : a ^ (3/4 : ℝ) * a ^ (-1/2 : ℝ) = a ^ (1/4 : ℝ) := by
    rw [← Real.rpow_add ha]; congr 1; norm_num
  have hc₂ : a ^ (3/4 : ℝ) * a ^ (-3/4 : ℝ) = 1 := by
    rw [← Real.rpow_add ha, show (3/4 : ℝ) + (-3/4) = 0 by norm_num, Real.rpow_zero]
  change Body.marker A false (s * h) = _
  unfold Body.marker
  congr 1
  simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero]
  calc
    _ = 20 * ((A ^ (3/4 : ℝ) * s) * h - A ^ (3/4 : ℝ) * A ^ (-1/2 : ℝ)) := by ring
    _ = 20 * (a ^ (3/4 : ℝ) * h - (a ^ (1/4 : ℝ) + 1/2)) := by rw [hs, hcentre]
    _ = _ := by
      symm
      calc
        _ = 20 * (a ^ (3/4 : ℝ) * h - a ^ (3/4 : ℝ) * a ^ (-1/2 : ℝ) -
            (a ^ (3/4 : ℝ) * a ^ (-3/4 : ℝ)) / 2) := by ring
        _ = _ := by rw [hc₁, hc₂]; ring

/-- At large scales, the rescaled unshifted bank marker is supported inside the secondary window. -/
theorem eventually_secondary_marker : ∀ᶠ a : ℝ in atTop, ∀ h : ℝ,
    Body.marker (bank false a) false (stretch false a * h) ≠ 0 → Body.secondMarker a h := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).eventually_ge_atTop (3/2 : ℝ)]
    with a ha haSize h hmark
  have hscaled : (a ^ (4/5 : ℝ)) ^ (3/4 : ℝ) * a ^ (1/5 : ℝ) = a ^ (4/5 : ℝ) := by
    rw [← Real.rpow_mul ha.le, ← Real.rpow_add ha]; congr 1; norm_num
  have hcentre : (a ^ (4/5 : ℝ)) ^ (-1/2 : ℝ) = a ^ (1/5 : ℝ) * a ^ (-3/5 : ℝ) := by
    rw [← Real.rpow_mul ha.le, ← Real.rpow_add ha]; congr 1; norm_num
  have he : Body.marker (bank false a) false (stretch false a * h) =
      baseBump (20 * a ^ (4/5 : ℝ) * (h - a ^ (-3/5 : ℝ))) := by
    unfold Body.marker
    congr 1
    change 20 * (a ^ (4/5 : ℝ)) ^ (3/4 : ℝ) *
      (a ^ (1/5 : ℝ) * h - (a ^ (4/5 : ℝ)) ^ (-1/2 : ℝ) - 0) = _
    rw [hcentre, sub_zero, ← mul_sub]
    calc
      _ = 20 * ((a ^ (4/5 : ℝ)) ^ (3/4 : ℝ) * a ^ (1/5 : ℝ)) *
          (h - a ^ (-3/5 : ℝ)) := by ring
      _ = _ := by rw [hscaled]
  rw [he, baseBump] at hmark
  have hlt : |20 * a ^ (4/5 : ℝ) * (h - a ^ (-3/5 : ℝ))| < 1 := by
    by_contra hn
    exact hmark (ite_eq_right hn)
  have hf : 0 < 20 * a ^ (4/5 : ℝ) := mul_pos (by norm_num) (Real.rpow_pos_of_pos ha _)
  rw [abs_mul, abs_of_pos hf] at hlt
  have hwidth : 1 ≤ (20 * a ^ (4/5 : ℝ)) * (a ^ (-3/5 : ℝ) / 30) := by
    calc
      _ ≤ (20 : ℝ) / 30 * a ^ (1/5 : ℝ) := by linarith
      _ = _ := by
        rw [show (1/5 : ℝ) = 4/5 + (-3/5) by norm_num, Real.rpow_add ha]
        ring
  exact le_of_mul_le_mul_left (hlt.le.trans hwidth) hf


end QG.Scalar.Binding.PrivateMarkerScale
