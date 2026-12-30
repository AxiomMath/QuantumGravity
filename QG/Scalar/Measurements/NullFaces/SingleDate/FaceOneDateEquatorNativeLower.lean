import QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateKineticRank

/-! Volume V, the exact letters at the flat equator. The physical construction supplies the
localized compact row and its registered energy graph. The nearest-scale choice and the
true paid coefficient are consequences of those suppliers. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Witness
open QG.Canonical.BodyPlacement (nearestScale)
open private generated_mono from QG.Scalar.Measurements.Survey.Apparatus.FlatAccess
open private equatorCoefficientAt_choose_left from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSharpCoefficient

private theorem nearestScale_div_tendsto :
    Tendsto (fun m : ℝ => nearestScale m / m) atTop (𝓝 1) := by
  have hroot : Tendsto (fun m : ℝ => Real.sqrt (Real.sqrt m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  have herr : Tendsto (fun m : ℝ => 15 / Real.sqrt (Real.sqrt m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hroot
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), herr.eventually_lt_const hε] with m hm he
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  let q := Real.sqrt (Real.sqrt m)
  have hq : 0 < q := Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hm₀)
  have hp : q ^ 4 = m := by
    change (Real.sqrt (Real.sqrt m)) ^ 4 = m
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sq_sqrt (Real.sqrt_nonneg m), Real.sq_sqrt hm₀.le]
  rw [Real.dist_eq, show nearestScale m / m - 1 = (nearestScale m - m) / m by
    rw [sub_div, div_self hm₀.ne']]
  have hb : |(nearestScale m - m) / m| ≤ 15 * q ^ 3 / m := by
    rw [abs_div, abs_of_pos hm₀]
    exact div_le_div_of_nonneg_right (QG.Scalar.Binding.nearestScale_distance_le hm) hm₀.le
  have hh : 15 * q ^ 3 / m = 15 / q := by
    rw [← hp]
    field_simp
  rw [hh] at hb
  exact hb.trans_lt he

private theorem nearestScale_attained_of_pos {m : ℝ} (hm : 0 < m) (ha : 0 < nearestScale m) :
    ∃ k : ℕ, 0 < k ∧ nearestScale m = (k : ℝ) ^ 4 := by
  rw [QG.Scalar.Binding.nearestScale_eq hm.le] at ha ⊢
  split_ifs at ha ⊢ with h
  · refine ⟨⌊Real.sqrt (Real.sqrt m)⌋₊, ?_, rfl⟩
    by_contra! hz
    simp [Nat.le_zero.mp hz] at ha
  · exact ⟨⌊Real.sqrt (Real.sqrt m)⌋₊ + 1, Nat.succ_pos _, rfl⟩

/-- The actual closest fourth power has the required dimensionless scale
and aperture ratios. The scale is attained by a positive fourth power
at every sufficiently large mass. -/
theorem oneDate_nearestScale_limits {r y : ℝ} {B : ℝ → ℝ}
    (hy : 0 < y) (hB : Tendsto (fun m => B m / m) atTop (𝓝 r)) :
    let a := fun m => nearestScale (y * m)
    Tendsto (fun m => a m / m) atTop (𝓝 y) ∧
    Tendsto a atTop atTop ∧
    Tendsto (fun m => B m / a m) atTop (𝓝 (r / y)) ∧
    (∀ᶠ m in atTop, ∃ k : ℕ, 0 < k ∧ a m = (k : ℝ) ^ 4) := by
  dsimp only
  have hyM : Tendsto (fun m : ℝ => y * m) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hy).mpr tendsto_id
  have ha : Tendsto (fun m => nearestScale (y * m) / m) atTop (𝓝 y) := by
    have h := (nearestScale_div_tendsto.comp hyM).mul_const y
    simp only [one_mul] at h
    apply h.congr
    intro m
    simp only [Function.comp_apply]
    by_cases hm : m = 0
    · simp [hm]
    · field_simp
  have hag : Tendsto (fun m => nearestScale (y * m)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ((tendsto_const_mul_atTop_of_pos (half_pos hy)).mpr tendsto_id)
    filter_upwards [ha.eventually_const_lt (show y / 2 < y by linarith),
      eventually_ge_atTop (1 : ℝ)] with m hm hm₁
    exact ((lt_div_iff₀ (zero_lt_one.trans_le hm₁)).mp hm).le
  refine ⟨ha, hag, (hB.div ha hy.ne').congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
    exact div_div_div_cancel_right₀ (zero_lt_one.trans_le hm).ne' _ _
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hag.eventually_ge_atTop (1 : ℝ)] with m hm₁ hm₂
    exact nearestScale_attained_of_pos (mul_pos hy (zero_lt_one.trans_le hm₁))
      (zero_lt_one.trans_le hm₂)

private def nativeRate {radius : Radius} (p : Body.Calibration radius) (b : ℝ) :=
  4 * Body.boseScale b / (3 * p.κ ^ 2)

private theorem nativeRate_continuous {radius : Radius} (p : Body.Calibration radius) :
    Continuous (nativeRate p) := by
  unfold nativeRate Body.boseScale
  fun_prop

private theorem oneDate_inside_mono {c : Constants} (x : Realized c) {R B : ℝ} (h : R ≤ B) :
    BH.inside x R ⊆ BH.inside x B := by
  unfold BH.inside supportedLabels
  apply generated_mono
  have hlength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hballs : Metric.ball (0 : Space3) (c.length * R) ⊆ Metric.ball 0 (c.length * B) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_left h hlength)
  rintro T ⟨z, hz₁, hz₂, rfl⟩
  exact ⟨z, ⟨hz₁.1.trans hballs, fun i j => (hz₁.2 i j).trans hballs⟩,
    ⟨hz₂.1.trans hballs, fun i j => (hz₂.2 i j).trans hballs⟩, rfl⟩

/-- The remaining physical input is an original compact occupation row at
the indicated inner radius, with its calibrated count and the true-energy
column bound on its whole encoded span. -/
structure OneDateNativeFilling {c : Constants} (x : Realized c) {radius : Radius}
    (p : Body.Calibration radius) (b a η : ℝ) where
  n : ℕ
  n_pos : 0 < n
  letters : Fin n → Op x.H
  row : ∀ i j, (letters i).adjoint * letters j = if i = j then 1 else 0
  inside : ∀ i, letters i ∈ BH.inside x (b * a)
  count : (4 * Body.boseScale b / (3 * p.κ ^ 2) - η) * a ^ 2 ≤ Real.log n
  priceGraph : ∀ v : (Dits n).E, ∃ w,
    Graph x.D.energy.operator (oneDateCompactOccupationCode letters row x.o
      (Cutoffs.vacuumNorm x.D) v) w ∧ ‖w‖ ≤ (1 + η) * a * c.mass * ‖v‖

/-- Fix a subcritical price ratio, place its row at a fixed strictly
interior comoving radius, and pass to the nearest fourth-power scales.
The paid channel retains the whole-input price even when every input
is tested. -/
theorem oneDate_paid_of_nearestScale_nativeFilling {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius) {M : ℝ → Algebra x.H}
    {B : ℝ → ℝ} {ε r y ξ : ℝ}
    (hε : ε ∈ Set.Ico (0 : ℝ) 1) (hr : 0 < r)
    (hy : y ∈ Set.Ioo (0 : ℝ) (1 - ε / 2)⁻¹) (hξ : 0 < ξ)
    (hB : Tendsto (fun m => B m / m) atTop (𝓝 r))
    (hInside : ∀ᶠ m in atTop, BH.inside x (B m) ⊆ M (B m))
    (hSupply : ∀ b ∈ Set.Ioo (0 : ℝ) (r / y), ∀ η > (0 : ℝ),
      ∀ᶠ m in atTop, Nonempty (OneDateNativeFilling x p b (nearestScale (y * m)) η)) :
    ∀ᶠ m in atTop, ∀ qu every, ∃ s ≥ (equatorCoefficientAt r y - ξ) * m ^ 2,
      Comm.paid x (M (B m)) qu every m ε s := by
  let a := fun m => nearestScale (y * m)
  obtain ⟨ha, haTop, hRatio, _⟩ := oneDate_nearestScale_limits hy.1 hB
  let target := equatorCoefficientAt r y - ξ
  have htarget : target < nativeRate p (r / y) * y ^ 2 := by
    have hc := oneDateKinetic_letter_scale p hr.le hy.1 (m := 1)
    rw [mul_one] at hc
    unfold target nativeRate
    rw [hc, show (1 : ℝ) ^ 2 = 1 from one_pow 2, mul_one]
    linarith
  have hbR : 0 < r / y := div_pos hr hy.1
  have hcont : Continuous (fun b => nativeRate p b * y ^ 2) :=
    nativeRate_continuous p |>.mul continuous_const
  have hClose : ∀ᶠ b in 𝓝 (r / y), b ∈ Ioi 0 ∧ target < nativeRate p b * y ^ 2 :=
    (eventually_gt_nhds hbR).and (hcont.continuousAt.tendsto.eventually_const_lt htarget)
  have hBelow : ∀ᶠ b in 𝓝[<] (r / y), b ∈ Iio (r / y) := self_mem_nhdsWithin
  obtain ⟨b, ⟨hb, hbCount⟩, hb'⟩ := ((hClose.filter_mono nhdsWithin_le_nhds).and hBelow).exists
  let q := 1 - ε / 2
  have hq : 0 < q := by dsimp [q]; linarith [hε.2]
  have hqy : q * y < 1 := by
    have h := (lt_div_iff₀ hq).mp (show y < 1 / q by simpa only [one_div] using hy.2)
    simpa only [mul_comm] using h
  let gap := nativeRate p b * y ^ 2 - target
  let η := min (gap / (2 * y ^ 2)) ((1 - q * y) / (2 * (q * y)))
  have hy₂ : 0 < y ^ 2 := sq_pos_of_pos hy.1
  have hqy₀ : 0 < q * y := mul_pos hq hy.1
  have hη : 0 < η :=
    lt_min (div_pos (sub_pos.mpr hbCount) (by positivity))
      (div_pos (sub_pos.mpr hqy) (mul_pos (by norm_num) hqy₀))
  have hηCount : η * (2 * y ^ 2) ≤ gap :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hηPrice : η * (2 * (q * y)) ≤ 1 - q * y :=
    (le_div_iff₀ (mul_pos (by norm_num) hqy₀)).mp (min_le_right _ _)
  have hStrictCount : target < (nativeRate p b - η) * y ^ 2 := by
    dsimp [gap] at hηCount
    nlinarith only [hηCount, hbCount]
  have hStrictPrice : q * (1 + η) * y < 1 := by
    have heq : q * (1 + η) * y = q * y + η * (q * y) := by ring
    rw [heq]
    nlinarith only [hηPrice, hqy]
  have hCount : ∀ᶠ m in atTop, target < (nativeRate p b - η) * (a m / m) ^ 2 :=
    ((ha.pow 2).const_mul (nativeRate p b - η)).eventually_const_lt hStrictCount
  have hPrice : ∀ᶠ m in atTop, q * (1 + η) * (a m / m) < 1 :=
    (ha.const_mul (q * (1 + η))).eventually_lt_const hStrictPrice
  have hAperture : ∀ᶠ m in atTop, b < B m / a m := hRatio.eventually_const_lt hb'
  have hMass : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  filter_upwards [hSupply b ⟨hb, hb'⟩ η hη, hCount, hPrice, hAperture, hInside,
    eventually_ge_atTop (1 : ℝ), haTop.eventually_ge_atTop (1 : ℝ)]
    with m hRow hC hP hA hI hm ha₁
  obtain ⟨D⟩ := hRow
  have hm₀ := zero_lt_one.trans_le hm
  have ha₀ : 0 < a m := zero_lt_one.trans_le ha₁
  have hBIncluded : BH.inside x (b * a m) ⊆ BH.inside x (B m) :=
    oneDate_inside_mono x ((lt_div_iff₀ ha₀).mp hA).le
  have hPrice' : q * ((1 + η) * a m * c.mass) ≤ m * c.mass := by
    have hP' : (q * (1 + η)) * a m < m := by
      have hp : (q * (1 + η) * a m) / m < 1 := by
        simpa only [mul_div_assoc] using hP
      simpa only [one_mul] using (div_lt_iff₀ hm₀).mp hp
    rw [show q * ((1 + η) * a m * c.mass) = (q * (1 + η) * a m) * c.mass by ring]
    exact mul_le_mul_of_nonneg_right hP'.le hMass.le
  have hCount' : target * m ^ 2 ≤ Real.log D.n := by
    have hc := mul_lt_mul_of_pos_right hC (sq_pos_of_pos hm₀)
    rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hm₀.ne'] at hc
    exact hc.le.trans D.count
  intro qu every
  exact ⟨Real.log D.n, hCount', oneDateCompactEquatorPaid x (B m) hI D.letters D.row
    (fun i => hBIncluded (D.inside i)) D.n_pos (by positivity) hε D.priceGraph hPrice' qu every⟩

/-- Exhaust the subcritical price ratios and retain the canonical sharp
lower statement, including every encoded input when the error is zero. -/
theorem sharpLower_of_nearestScale_nativeFilling {c : Constants} (x : Realized c)
    {radius : Radius} (p : Body.Calibration radius) {M : ℝ → Algebra x.H}
    (hInside : ∀ B, BH.inside x B ⊆ M B)
    (hSupply : ∀ y > (0 : ℝ), ∀ b > (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ m in atTop, Nonempty (OneDateNativeFilling x p b (nearestScale (y * m)) η)) :
    SharpLower (x := x) M := by
  intro ε hε r hr B hB δ hδ
  obtain ⟨y, hy, hqy, hCoeff⟩ :=
    equatorCoefficientAt_choose_left (r := r) hε (half_pos hδ)
  filter_upwards [oneDate_paid_of_nearestScale_nativeFilling x p hε hr ⟨hy, hqy⟩ (half_pos hδ)
    hB (.of_forall fun m => hInside (B m)) (fun b hb η hη => hSupply y hy b hb.1 η hη)] with m hm
  intro qu
  obtain ⟨s, hs, hp⟩ := hm qu (decide (ε = 0))
  refine ⟨s, ?_, hp⟩
  exact (mul_le_mul_of_nonneg_right (by linarith : Comm.coefficient r ε - δ ≤
    equatorCoefficientAt r y - δ / 2) (sq_nonneg m)).trans hs

end QG.Scalar.Laboratory
