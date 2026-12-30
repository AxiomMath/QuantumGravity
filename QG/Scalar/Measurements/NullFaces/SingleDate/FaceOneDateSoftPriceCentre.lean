import QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale

/-! The unmarked charge window at the physical fourth-power scale selected
by the centre of the ordinary filling energy. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BodyPlacement (nearestScale)

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding (nearestScale_eq)
open private scale_rounding from QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale

/-- At large filling energy, half the gap between adjacent fourth powers
fits the original soft row's tolerance, even when a nearby shell energy
is used in place of the centre. -/
theorem oneDate_nearestScale_centred {m : ℝ} (hm : 625 ≤ m) :
    ∃ n : ℕ, 5 ≤ n ∧ nearestScale m = (n : ℝ) ^ 4 ∧
      |nearestScale m - m| ≤ 5 * (n : ℝ) ^ 3 := by
  have hm₀ : 0 ≤ m := by linarith
  let q := Real.sqrt (Real.sqrt m)
  let n := ⌊q⌋₊
  let lo := (n : ℝ) ^ 4
  let hi := ((n + 1 : ℕ) : ℝ) ^ 4
  have hq : 5 ≤ q := by
    dsimp [q]
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg m), Real.le_sqrt (by norm_num) hm₀]
    norm_num
    exact hm
  have hn : 5 ≤ n := Nat.le_floor (by simpa using hq)
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have ⟨hl, hh⟩ : lo ≤ m ∧ m < hi := scale_rounding hm₀
  have hStep : hi - lo ≤ 10 * (n : ℝ) ^ 3 := by
    have h₁ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (show 0 ≤ (n : ℝ) - 1 by linarith)]
    have h₂ : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      nlinarith only [mul_nonneg (sq_nonneg (n : ℝ)) (show 0 ≤ (n : ℝ) - 1 by linarith)]
    have h₃ : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      nlinarith only [mul_nonneg (sq_nonneg (n : ℝ)) (show 0 ≤ (n : ℝ) - 2 by linarith)]
    dsimp [lo, hi]
    push_cast
    nlinarith only [h₁, h₂, h₃, hn']
  rw [nearestScale_eq hm₀]
  change ∃ j : ℕ, 5 ≤ j ∧ (if m - lo ≤ hi - m then lo else hi) = (j : ℝ) ^ 4 ∧
    |(if m - lo ≤ hi - m then lo else hi) - m| ≤ 5 * (j : ℝ) ^ 3
  split_ifs with h
  · refine ⟨n, hn, rfl, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith
  · refine ⟨n + 1, by omega, rfl, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hh.le)]
    have hpow : (n : ℝ) ^ 3 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 := by gcongr; omega
    linarith

/-- The ordinary filling energy that prices to a given unmarked scale. -/
def oneDateSoftCentre {radius : Radius} (p : Body.Calibration radius) (e : ℝ) : ℝ :=
  (p.κ ^ (8 / 3 : ℝ) * e) ^ (3 / 5 : ℝ)

private theorem oneDateSoftCentre_eq {radius : Radius} (p : Body.Calibration radius)
    {e : ℝ} (he : 0 ≤ e) :
    e = oneDateSoftCentre p e ^ (5 / 3 : ℝ) / p.κ ^ (8 / 3 : ℝ) := by
  have hk : 0 < p.κ ^ (8 / 3 : ℝ) := Real.rpow_pos_of_pos p.price.1 _
  unfold oneDateSoftCentre
  rw [← Real.rpow_mul (mul_nonneg hk.le he), show (3 / 5 : ℝ) * (5 / 3) = 1 by norm_num,
    Real.rpow_one, mul_comm, mul_div_cancel_right₀ _ hk.ne']

private theorem fraction_rpow_dist_one {q t : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (ht' : t ≤ 1) :
    |q ^ t - 1| ≤ |q - 1| := by
  rcases le_or_gt q 1 with h | h
  · have h₁ : q ^ t ≤ 1 := by
      simpa using Real.rpow_le_rpow hq h ht.le
    have h₂ : q ≤ q ^ t := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hq h ht.le ht'
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have h₁ : 1 ≤ q ^ t := by
      simpa using Real.rpow_le_rpow zero_le_one h.le ht.le
    have h₂ := Real.rpow_le_self_of_one_le h.le ht'
    rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h.le)]
    linarith

/-- The soft charge of the centre lies between the unrounded calibrated
scale and the chosen fourth power. -/
theorem oneDate_soft_charge_centre_distance {radius : Radius} (p : Body.Calibration radius)
    {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) :
    |Body.charge p false (a * e) - a| ≤ |oneDateSoftCentre p e - a| := by
  let s := oneDateSoftCentre p e
  have hs : 0 ≤ s := Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg p.price.1.le _) he) _
  have hκ : 0 < p.κ := p.price.1
  have hpow : (p.κ ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) = p.κ := by
    rw [← Real.rpow_mul hκ.le, show (8 / 3 : ℝ) * (3 / 8) = 1 by norm_num, Real.rpow_one]
  have hsPow : (s ^ (5 / 3 : ℝ)) ^ (3 / 8 : ℝ) = s ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_mul hs]
    norm_num
  have hPrice : Body.charge p false (a * e) = a * (s / a) ^ (5 / 8 : ℝ) := by
    conv_lhs => rw [oneDateSoftCentre_eq p he]
    unfold Body.charge
    rw [show Body.kappa p false = p.κ by simp [Body.kappa],
      Real.mul_rpow ha.le (by positivity), Real.div_rpow (by positivity) (by positivity), hpow, hsPow,
      Real.div_rpow hs ha.le]
    have haPow : a ^ (3 / 8 : ℝ) * a ^ (5 / 8 : ℝ) = a := by
      rw [← Real.rpow_add ha, show (3 / 8 : ℝ) + (5 / 8) = 1 by norm_num, Real.rpow_one]
    field_simp [hκ.ne', (Real.rpow_pos_of_pos ha (5 / 8 : ℝ)).ne']
    linear_combination (s ^ (5 / 8 : ℝ)) * haPow
  rw [hPrice, ← mul_sub_one, abs_mul, abs_of_pos ha]
  calc
    _ ≤ a * |s / a - 1| := mul_le_mul_of_nonneg_left
      (fraction_rpow_dist_one (div_nonneg hs ha.le) (by norm_num) (by norm_num)) ha.le
    _ = |a * (s / a - 1)| := by rw [abs_mul, abs_of_pos ha]
    _ = |s - a| := congrArg abs (by field_simp [ha.ne'])

/-- The original soft charge window on a whole relative energy interval,
using the fourth power selected at the common ordinary centre. The width
allows a factor `1 / (2*n)` of the centre energy for a scale `n ^ 4`. -/
theorem oneDate_soft_charge_near_centre {radius : Radius} (p : Body.Calibration radius)
    {e : ℝ} (he : 0 < e) (hLarge : 625 ≤ oneDateSoftCentre p e) :
    let a := nearestScale (oneDateSoftCentre p e)
    ∃ n : ℕ, 5 ≤ n ∧ a = (n : ℝ) ^ 4 ∧
      ∀ E ≥ 0, |E - e| ≤ e / (2 * n) →
        |Body.charge p false (a * E) - a| ≤ 6 * a ^ (3 / 4 : ℝ) := by
  intro a
  obtain ⟨n, hn, ha, hr⟩ := oneDate_nearestScale_centred hLarge
  change a = (n : ℝ) ^ 4 at ha
  have hn₅ : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have ha₀ : 0 < a := by rw [ha]; positivity
  have haPow : a ^ (3 / 4 : ℝ) = (n : ℝ) ^ 3 := by
    rw [ha, ← Real.rpow_natCast_mul hn₀.le,
      show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let f := Body.charge p false (a * e)
  have hf₀ : 0 ≤ f :=
    mul_nonneg (by simpa [Body.kappa] using p.price.1.le) (Real.rpow_nonneg (mul_nonneg ha₀.le he.le) _)
  have hRound : |f - a| ≤ 5 * (n : ℝ) ^ 3 :=
    (oneDate_soft_charge_centre_distance p ha₀ he.le).trans (by
      simpa only [abs_sub_comm (oneDateSoftCentre p e)] using hr)
  have hf : f ≤ 2 * a := by
    have h := (abs_le.mp hRound).2
    have hPow : 5 * (n : ℝ) ^ 3 ≤ a := by
      rw [ha, show (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right hn₅ (by positivity)
    linarith
  refine ⟨n, hn, ha, fun E hE hNear => ?_⟩
  have hPrice : Body.charge p false (a * E) = f * (E / e) ^ (3 / 8 : ℝ) := by
    calc
      Body.charge p false (a * E) = Body.charge p false ((a * e) * (E / e)) :=
        congrArg (Body.charge p false) (by field_simp [he.ne'])
      _ = _ := by
        simp only [f, Body.charge]
        rw [Real.mul_rpow (mul_nonneg ha₀.le he.le) (div_nonneg hE he.le), mul_assoc]
  have hDiff : |Body.charge p false (a * E) - f| ≤ (n : ℝ) ^ 3 := by
    rw [hPrice, ← mul_sub_one, abs_mul, abs_of_nonneg hf₀]
    have hRel : |E / e - 1| ≤ (2 * (n : ℝ))⁻¹ := by
      rw [show E / e - 1 = (E - e) / e by field_simp, abs_div, abs_of_pos he]
      calc
        _ ≤ (e / (2 * (n : ℝ))) / e := div_le_div_of_nonneg_right hNear he.le
        _ = _ := by field_simp
    calc
      _ ≤ f * (2 * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_left
        ((fraction_rpow_dist_one (div_nonneg hE he.le) (by norm_num) (by norm_num)).trans hRel) hf₀
      _ ≤ (2 * a) * (2 * (n : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := by rw [ha]; field_simp [hn₀.ne']
  rw [haPow]
  calc
    _ ≤ |Body.charge p false (a * E) - f| + |f - a| := by
      convert abs_add_le (Body.charge p false (a * E) - f) (f - a) using 2; ring
    _ ≤ 6 * (n : ℝ) ^ 3 := by linarith

private theorem filling_excludes_other_bands {a h : ℝ} (ha : 32 ≤ a)
    (hf : h ∈ Body.filling a) : h ∉ Body.low a ∧ h ∉ Body.hardBand a ∧ ¬ Body.secondMarker a h := by
  have ha₀ : 0 < a := by linarith
  have hOne : 1 < a := by linarith
  have hLo : a ^ (-3 / 4 : ℝ) < a ^ (-2 / 5 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hOne (by norm_num)
  have hHi : a ^ (-1 / 4 : ℝ) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hOne.le (show (-1 / 4 : ℝ) ≤ 0 by norm_num)
  have hMarker : 2 ≤ a ^ (1 / 5 : ℝ) := by
    have hpow : (32 : ℝ) ^ (1 / 5 : ℝ) = 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact hpow ▸ Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 32) ha (by norm_num)
  refine ⟨fun h => hLo.not_ge (hf.1.trans h.2), ?_, ?_⟩
  · intro hBand
    have hBand' := hBand.1
    change a / 25 < h at hBand'
    linarith [hf.2.trans hHi]
  · intro hBand
    have hSecond := (abs_le.mp hBand).2
    have hLower : 2 * a ^ (-3 / 5 : ℝ) ≤ h := by
      calc
        _ ≤ a ^ (-3 / 5 : ℝ) * a ^ (1 / 5 : ℝ) := by
          rw [mul_comm 2]
          exact mul_le_mul_of_nonneg_left hMarker (Real.rpow_nonneg ha₀.le (-3 / 5 : ℝ))
        _ = a ^ (-2 / 5 : ℝ) := by
          rw [← Real.rpow_add ha₀, show (-3 / 5 : ℝ) + (1 / 5) = -2 / 5 by norm_num]
        _ ≤ h := hf.1
    linarith [Real.rpow_pos_of_pos ha₀ (-3 / 5 : ℝ)]

/-- The canonical unmarked body row accepts the entire filling shell at
the selected centre. The only separate guards are the marker momentum,
particle count, and total momentum. -/
theorem oneDate_soft_row_near_centre {radius : Radius} (p : Body.Calibration radius)
    {e : ℝ} (he : 0 < e) (hLarge : 625 ≤ oneDateSoftCentre p e) :
    let a := nearestScale (oneDateSoftCentre p e)
    ∃ j : ℕ, 5 ≤ j ∧ a = (j : ℝ) ^ 4 ∧
      ∀ {c : Constants} {n : ℕ} (q : Space3) (k : Shell n) (σ : Spins n),
      (∀ l, frequency c (k l) ∈ Body.filling a) →
      |Body.energy c k - e| ≤ e / (2 * j) →
      ‖q‖ ≤ a ^ (-7 / 8 : ℝ) → (n : ℝ) + 3 ≤ a ^ 5 →
      ‖q + c.length • (∑ l, k l)‖ ≤ a ^ (1 / 16 : ℝ) →
      Body.row p c a false false q k σ := by
  intro a
  obtain ⟨j, hj, ha, hCharge⟩ := oneDate_soft_charge_near_centre p he hLarge
  change a = (j : ℝ) ^ 4 at ha
  have ha32 : 32 ≤ a := by
    rw [ha]
    have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
    exact (show (32 : ℝ) ≤ 5 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hj' _)
  refine ⟨j, hj, ha, ?_⟩
  intro c n q k σ hBand hNear hq hn hP
  have hSep (l : Fin n) := filling_excludes_other_bands ha32 (hBand l)
  have hlo : Body.bandSum c k (Body.low a) = 0 := by
    simp [Body.bandSum, (hSep _).1]
  have hFill : Body.bandSum c k (Body.filling a) = Body.energy c k := by
    simp [Body.bandSum, Body.energy, hBand]
  have hHard : Body.num c k (Body.hardBand a) = 0 := by
    simp [Body.num, (hSep _).2.1]
  have hMark : Body.num c k {f | Body.secondMarker a f} = 0 := by
    simp [Body.num, (hSep _).2.2]
  have hEnergy : 0 ≤ Body.energy c k := Finset.sum_nonneg fun _ _ => by
    unfold frequency Constants.length
    positivity
  have hPrice : |Body.price p c a false k - a| ≤ 8 * a ^ (3 / 4 : ℝ) := by
    simp only [Body.price, hlo, hFill, Bool.false_eq_true, ↓reduceIte, zero_add]
    exact (hCharge _ hEnergy hNear).trans (by
      exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith) _))
  unfold Body.row
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, hlo, hHard, hMark]
  exact ⟨hq, hn, hP, hPrice, fun l => Or.inr (Or.inl (hBand l)), by simp,
    by simp [Real.rpow_nonneg (by linarith : 0 ≤ a)]⟩

end QG.Scalar.Laboratory
