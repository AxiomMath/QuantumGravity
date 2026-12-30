import QG.ScalarModel.BlackHoles.Flight
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A smooth packet whose squared translates partition the line at a fixed spacing. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel.BH.Driven MeasureTheory
open scoped BigOperators

private def packetRadius (v : ℝ) : ℝ := (v + 1) / 4

private theorem packetRadius_lt_spacing {v : ℝ} (hv : 3 / 4 < v) : packetRadius v < v := by
  unfold packetRadius
  linarith

private theorem packetRadius_lt_half {v : ℝ} (hv : v < 1) : packetRadius v < 1 / 2 := by
  unfold packetRadius
  linarith

private theorem packet_overlap_pos {v : ℝ} (hv : v < 1) : 0 < 2 * packetRadius v - v := by
  unfold packetRadius
  linarith

private theorem smoothTransition_reflect (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)), eq_sub_iff_add_eq, ← add_div,
    add_comm (expNegInvGlue (1 - x)), div_self (Real.smoothTransition.pos_denom x).ne']

private def packetAngle (v x : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((x - (v - packetRadius v)) / (2 * packetRadius v - v))

private def packetSide (v x : ℝ) : ℝ := Real.cos (packetAngle v x)

/-- The reflected cosine ramps agree on a central plateau and taper to zero
at the two edges. -/
def translatePacket (v x : ℝ) : ℝ :=
  packetSide v x * packetSide v (-x) / Real.sqrt v

private theorem translatePacket_contDiff (v : ℝ) (n : ℕ) :
    ContDiff ℝ n (translatePacket v) := by
  unfold translatePacket packetSide packetAngle
  fun_prop

private theorem translatePacket_even (v : ℝ) : Function.Even (translatePacket v) := by
  intro x
  simp only [translatePacket, neg_neg, mul_comm (packetSide v (-x))]

private theorem packetSide_one {v x : ℝ} (hv : v < 1) (hx : x ≤ v - packetRadius v) :
    packetSide v x = 1 := by
  rw [packetSide, packetAngle,
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (packet_overlap_pos hv).le),
    mul_zero, Real.cos_zero]

private theorem packetSide_zero {v x : ℝ} (hv : v < 1) (hx : packetRadius v ≤ x) :
    packetSide v x = 0 := by
  have harg : 1 ≤ (x - (v - packetRadius v)) / (2 * packetRadius v - v) :=
    (le_div_iff₀ (packet_overlap_pos hv)).2 (by linarith)
  rw [packetSide, packetAngle, Real.smoothTransition.one_of_one_le harg, mul_one,
    Real.cos_pi_div_two]

private theorem translatePacket_zero {v x : ℝ} (hv : v < 1)
    (hx : x ≤ -packetRadius v ∨ packetRadius v ≤ x) : translatePacket v x = 0 := by
  rcases hx with hx | hx
  · rw [translatePacket, packetSide_zero hv (by linarith : packetRadius v ≤ -x),
      mul_zero, zero_div]
  · rw [translatePacket, packetSide_zero hv hx, zero_mul, zero_div]

private theorem translatePacket_tsupport_radius {v : ℝ} (hv : v < 1) :
    tsupport (translatePacket v) ⊆ Set.Icc (-packetRadius v) (packetRadius v) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (translatePacket_zero hv (Or.inl h.le))),
    le_of_not_gt (fun h => hx (translatePacket_zero hv (Or.inr h.le)))⟩

private theorem packetAngle_reflect {v : ℝ} (hv : v < 1) (x : ℝ) :
    packetAngle v (v - x) = Real.pi / 2 - packetAngle v x := by
  have harg :
      (v - x - (v - packetRadius v)) / (2 * packetRadius v - v) =
        1 - (x - (v - packetRadius v)) / (2 * packetRadius v - v) := by
    rw [eq_sub_iff_add_eq, ← add_div]
    rw [show v - x - (v - packetRadius v) + (x - (v - packetRadius v)) =
      2 * packetRadius v - v by ring, div_self (packet_overlap_pos hv).ne']
  simp only [packetAngle, harg, smoothTransition_reflect]
  ring

private theorem translatePacket_pair {v x : ℝ} (hv : 3 / 4 < v) (hv' : v < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) v) :
    translatePacket v x ^ 2 + translatePacket v (x - v) ^ 2 = 1 / v := by
  have hpos : 0 < v := by linarith
  have hinner : 0 < v - packetRadius v := sub_pos.mpr (packetRadius_lt_spacing hv)
  have hleft : packetSide v (-x) = 1 := packetSide_one hv' (by linarith [hx.1])
  have hright : packetSide v (x - v) = 1 := packetSide_one hv' (by linarith [hx.2])
  have hreflect : packetSide v (-(x - v)) = Real.sin (packetAngle v x) := by
    rw [packetSide, neg_sub, packetAngle_reflect hv', Real.cos_pi_div_two_sub]
  unfold translatePacket
  rw [hleft, hright, hreflect, mul_one, one_mul, packetSide, div_pow, div_pow, ← add_div,
    Real.cos_sq_add_sin_sq, Real.sq_sqrt hpos.le]

private theorem translatePacket_hasSum_cell {v x : ℝ} (hv : 3 / 4 < v) (hv' : v < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) v) :
    HasSum (fun k : ℤ => translatePacket v (x + k * v) ^ 2) (1 / v) := by
  have hpos : 0 < v := by linarith
  have hrad := packetRadius_lt_spacing hv
  let f : ℤ → ℝ := fun k => translatePacket v (x + k * v) ^ 2
  have hzero (k : ℤ) (hk : k ∉ ({0, -1} : Finset ℤ)) : f k = 0 := by
    have hk0 : k ≠ 0 := fun he => hk (by simp [he])
    have hkneg : k ≠ -1 := fun he => hk (by simp [he])
    have hout : x + (k : ℝ) * v ≤ -packetRadius v ∨ packetRadius v ≤ x + (k : ℝ) * v := by
      by_cases hk1 : 1 ≤ k
      · have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hkv := mul_le_mul_of_nonneg_right hk1' hpos.le
        exact Or.inr (by linarith [hx.1])
      · have hk2 : k ≤ -2 := by omega
        have hk2' : (k : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hk2
        have hkv := mul_le_mul_of_nonneg_right hk2' hpos.le
        exact Or.inl (by linarith [hx.2])
    simp [f, translatePacket_zero hv' hout]
  have hsum : HasSum f (∑ k ∈ ({0, -1} : Finset ℤ), f k) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hval : (∑ k ∈ ({0, -1} : Finset ℤ), f k) = 1 / v := by
    simpa [f, Finset.sum_insert, sub_eq_add_neg] using translatePacket_pair hv hv' hx
  rwa [hval] at hsum

private theorem translatePacket_hasSum {v : ℝ} (hv : 3 / 4 < v) (hv' : v < 1) (y : ℝ) :
    HasSum (fun k : ℤ => translatePacket v (y + k * v) ^ 2) (1 / v) := by
  have hpos : 0 < v := by linarith
  let m : ℤ := ⌊y / v⌋
  let x : ℝ := y - (m : ℝ) * v
  have hx0 : 0 ≤ x := sub_nonneg.mpr ((le_div_iff₀ hpos).mp (Int.floor_le (y / v)))
  have hxv : x < v := by
    have h := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (y / v))
    dsimp [x, m]
    linarith only [h]
  have hsum := (Equiv.addRight m).hasSum_iff.mpr
    (translatePacket_hasSum_cell hv hv' ⟨hx0, hxv.le⟩)
  convert hsum using 1
  funext k
  change translatePacket v (y + (k : ℝ) * v) ^ 2 =
    translatePacket v (x + ((k + m : ℤ) : ℝ) * v) ^ 2
  rw [show y + (k : ℝ) * v = x + ((k + m : ℤ) : ℝ) * v by push_cast; dsimp [x]; ring]

private theorem translatePacket_square_integral {v : ℝ} (hv : 3 / 4 < v) (hv' : v < 1) :
    (∫ x, translatePacket v x ^ 2) = 1 := by
  have hpos : 0 < v := by linarith
  have hrad := packetRadius_lt_spacing hv
  let f : ℝ → ℝ := fun x => translatePacket v x ^ 2
  have hc : Continuous f := ((translatePacket_contDiff v 0).continuous).pow 2
  have hsupport : Function.support f ⊆ Set.Ioc (-v) v := by
    intro x hx
    have hxne : translatePacket v x ≠ 0 := by
      intro h
      exact hx (by simp [f, h])
    have hmem := translatePacket_tsupport_radius hv' (subset_closure hxne)
    exact ⟨by linarith [hmem.1], hmem.2.trans hrad.le⟩
  calc
    (∫ x, f x) = ∫ x in (-v)..v, f x :=
      (intervalIntegral.integral_eq_integral_of_support_subset hsupport).symm
    _ = (∫ x in (-v)..(0 : ℝ), f x) + ∫ x in (0 : ℝ)..v, f x :=
      (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    _ = (∫ x in (0 : ℝ)..v, f (x - v)) + ∫ x in (0 : ℝ)..v, f x := by
      rw [intervalIntegral.integral_comp_sub_right, zero_sub, sub_self]
    _ = ∫ x in (0 : ℝ)..v, f (x - v) + f x :=
      (intervalIntegral.integral_add ((hc.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)).symm
    _ = ∫ _ in (0 : ℝ)..v, (1 / v) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hpos.le]
      intro x hx
      change f (x - v) + f x = 1 / v
      rw [add_comm]
      exact translatePacket_pair hv hv' hx
    _ = 1 := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hpos.ne']

/-- The translate packet meets all clauses of the driven route's shape field. -/
theorem translatePacket_shape {v : ℝ} (hv : 3 / 4 < v) (hv' : v < 1) :
    unitBump (translatePacket v) ∧
      tsupport (translatePacket v) ⊆ Set.Ioo (-1 / 2) (1 / 2) ∧
      ∀ y, HasSum (fun k : ℤ => (translatePacket v (y + k * v)) ^ 2) (1 / v) := by
  have hrad := packetRadius_lt_half hv'
  have hsupport : tsupport (translatePacket v) ⊆ Set.Ioo (-1 / 2) (1 / 2) := by
    intro x hx
    obtain ⟨hl, hu⟩ := translatePacket_tsupport_radius hv' hx
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨translatePacket_contDiff v, translatePacket_even v,
    translatePacket_square_integral hv hv', ?_⟩, hsupport, translatePacket_hasSum hv hv'⟩
  exact hsupport.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

end QG.Scalar.Records
