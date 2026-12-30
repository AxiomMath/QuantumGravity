import QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPriceChart

/-! Energy and hard-band estimates on the actual large-body input waves. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BodyPlacement
open QG.Scalar.Binding.PressureFillingPriceChart (priceTarget price_kappa_pos priceChart_ratio_limits)
open scoped Classical Topology

namespace QG.Scalar.Binding.HardLarge

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
variable {s : IdleLaw.Setting} {e M τ C : ℝ} {v : x.H.E}

theorem frequency_nonneg (c : Constants) (k : Space3) : 0 ≤ frequency c k :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem nearestScale_one_le (hM : 1 ≤ M) : 1 ≤ nearestScale M := by
  have hfloor : (1 : ℕ) ≤ ⌊Real.sqrt (Real.sqrt M)⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hM))
  rw [QG.Scalar.Binding.nearestScale_eq (zero_le_one.trans hM)]
  split_ifs
  · exact one_le_pow₀ (by exact_mod_cast hfloor)
  · apply one_le_pow₀
    exact_mod_cast (hfloor.trans (Nat.le_succ _))

theorem marker_le_two {a h : ℝ} (ha : 1 ≤ a) (hh : h ∈ markerBand a) : h ≤ 2 := by
  rcases hh with ⟨copy, hh⟩ | hh
  · have hlo := Real.one_le_rpow ha (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    have hbase := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
    have hshift := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
    have hδ : (if copy then a ^ (-3 / 4 : ℝ) / 2 else 0) ≤ 1 / 2 := by
      cases copy
      · norm_num
      · simp only [ite_true]
        linarith
    unfold Body.marker baseBump at hh
    have habs := lt_of_not_ge fun hn => hh (ite_eq_right (not_lt_of_ge hn))
    by_contra! hbad
    have hdiff : (1 / 2 : ℝ) ≤ h - a ^ (-1 / 2 : ℝ) -
        (if copy then a ^ (-3 / 4 : ℝ) / 2 else 0) := by linarith
    have hprod := mul_le_mul (show (20 : ℝ) ≤ 20 * a ^ (3 / 4 : ℝ) by linarith)
      hdiff (by norm_num) (by positivity)
    linarith only [(abs_lt.mp habs).2, hprod]
  · have hbase := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-3 / 5 : ℝ) ≤ 0 by norm_num)
    unfold Body.secondMarker at hh
    linarith only [(abs_le.mp hh).2, hbase]

theorem bandSum_eq_sum_legs {n : ℕ} (k : Shell n) (I : Set ℝ) :
    Body.bandSum c k I = ∑ i ∈ bandLegs c k I, frequency c (k i) := by
  simp only [Body.bandSum, bandLegs, Finset.sum_filter]

theorem marker_sum_le {n : ℕ} (k : Shell n) {a : ℝ} (ha : 1 ≤ a)
    (hcard : (bandLegs c k (markerBand a)).card = 3 ∨
      (bandLegs c k (markerBand a)).card = 6) :
    Body.bandSum c k (markerBand a) ≤ 12 := by
  rw [bandSum_eq_sum_legs]
  calc
    _ ≤ ∑ _ ∈ bandLegs c k (markerBand a), (2 : ℝ) :=
      Finset.sum_le_sum fun _ hi => marker_le_two ha (Finset.mem_filter.mp hi).2
    _ ≤ 12 := by rcases hcard with h | h <;> simp [h] <;> norm_num

/-- All nonzero filling coefficients obey the physical width plus the
energy of at most six markers. -/
theorem filling_energy (hM : 1 ≤ M) (h : Filling x p M τ C v) :
    Supported x v (fun _ k _ =>
      Body.energy c k ≤ priceTarget p true M + C * M ^ (-1 + 2 * τ) + 12) := by
  intro n
  filter_upwards [h.2.2 n] with k hk σ hn
  obtain ⟨hband, hcard, _, _, hwidth⟩ := hk σ hn
  have hsum : Body.energy c k ≤ Body.bandSum c k (Body.filling (nearestScale M)) +
      Body.bandSum c k (markerBand (nearestScale M)) := by
    unfold Body.energy Body.bandSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases hband i with hi | ⟨hi, _⟩
    · rw [ite_eq_left hi]
      split_ifs
      · linarith [frequency_nonneg c (k i)]
      · simp
    · rw [ite_eq_left hi]
      split_ifs
      · linarith [frequency_nonneg c (k i)]
      · simp
  have hfill := (le_abs_self _).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hwidth)
  have hmark := marker_sum_le k (nearestScale_one_le hM) hcard
  unfold priceTarget
  linarith only [hsum, hfill, hmark]

/-- Every nonzero hard coefficient is in the eight-scalar sector, with
the actual shell frequencies and energy width. -/
theorem hard_wave (h : QG.Canonical.BodyPlacement.Hard x b M τ C v) :
    Supported x v (fun n k σ => n = 8 ∧
      (∀ i, σ i = sc ∧ frequency c (k i) ∈ Body.hardBand M) ∧
      |Body.energy c k - M| + ‖Body.momentum c k‖ ≤ C * M ^ (-1 + τ)) := by
  intro n
  by_cases hN : n = 8
  · subst n
    obtain ⟨_, _, _, g, _, _, hts, _, _, hrep⟩ := h
    filter_upwards [hrep] with k hk σ hn
    have hg : k ∈ tsupport g := by
      by_contra hbad
      have hg0 : g k = 0 := not_not.mp fun hne => hbad (subset_closure hne)
      exact hn (by rw [hk]; simp [QG.Canonical.ReferenceShell.coefficient, hg0])
    have hsc : ∀ j, σ j = sc := by
      by_contra hbad
      exact hn ((hk σ).trans (ite_eq_right hbad))
    exact ⟨rfl, fun i => ⟨hsc i, (hts k hg).1 i⟩, (hts k hg).2⟩
  · filter_upwards [h.2.2.1 n hN] with k hk σ hn
    exact (hn (congrFun hk σ)).elim

theorem partner_wave_energy (hC : 0 ≤ C) (h : Partner x s e M τ C v) :
    Supported x v (fun _ k _ => Body.energy c k ≤ 7 * (C * r s.1 ^ (2 / 5 : ℝ))) := by
  intro n
  filter_upwards [h.2.2.2 n] with k hk σ hn
  obtain ⟨hN, hlegs, _⟩ := hk σ hn
  have hN' : (n : ℝ) ≤ 7 := by rcases hN with rfl | rfl <;> norm_num
  unfold Body.energy
  calc
    _ ≤ ∑ _ : Fin n, C * r s.1 ^ (2 / 5 : ℝ) := Finset.sum_le_sum fun i _ => (hlegs i).2.2
    _ = (n : ℝ) * (C * r s.1 ^ (2 / 5 : ℝ)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hN' (mul_nonneg hC (Real.rpow_nonneg (by unfold r; positivity) _))

theorem travel_wave_energy (h : HighTravel x s C v) :
    Supported x v (fun _ k _ => Body.energy c k ≤ 6 * r s.1) :=
  fun n => (h n).mono fun _ hk σ hn => (hk σ hn).2.1

/-- The hard kinetic price with the closest fourth power factored out. -/
theorem priceTarget_eq (p : Body.Calibration b) (hM : 1 ≤ M) :
    priceTarget p true M = (M / nearestScale M) *
      (Body.kappa p true) ^ (-8 / 3 : ℝ) * M ^ (5 / 3 : ℝ) := by
  have hMpos := zero_lt_one.trans_le hM
  have hκ := price_kappa_pos p true
  have hpow : M ^ (8 / 3 : ℝ) = M * M ^ (5 / 3 : ℝ) := by
    rw [show (8 / 3 : ℝ) = 1 + 5 / 3 by norm_num, Real.rpow_add hMpos, Real.rpow_one]
  rw [priceTarget, Real.div_rpow hMpos.le hκ.le, hpow, show (-8 / 3 : ℝ) = -(8 / 3) by ring, Real.rpow_neg hκ.le]
  ring

/-- Fixed constant and radius-sized remainders preserve the sharp
kinetic coefficient uniformly once the body level is sufficiently high. -/
theorem eventually_energy_envelope (p : Body.Calibration b) {η : ℝ} (hη : 0 < η) (A B : ℝ) :
    ∀ᶠ M : ℝ in atTop, priceTarget p true M + A + B * M ^ (10 / 9 : ℝ) ≤
      (1 + η) * (Body.kappa p true) ^ (-8 / 3 : ℝ) * M ^ (5 / 3 : ℝ) := by
  let K := (Body.kappa p true) ^ (-8 / 3 : ℝ)
  have hK : 0 < K := Real.rpow_pos_of_pos (price_kappa_pos p true) _
  have hRatio : Tendsto (fun M => M / nearestScale M) atTop (𝓝 1) := by
    have h := (priceChart_ratio_limits p false).2.1
    have hκ : Body.kappa p false = p.κ := by simp [Body.kappa]
    simpa [QG.Scalar.Binding.PressureFillingPriceChart.priceChart, hκ, p.price.1.ne'] using h
  have hA : Tendsto (fun M : ℝ => A / M ^ (5 / 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have hB : Tendsto (fun M : ℝ => B * M ^ (-5 / 9 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (y := 5 / 9) (by norm_num)).const_mul B
  have hT : Tendsto (fun M : ℝ =>
      M / nearestScale M * K + A / M ^ (5 / 3 : ℝ) + B * M ^ (-5 / 9 : ℝ))
      atTop (𝓝 K) := by
    simpa only [one_mul, add_zero] using ((hRatio.mul_const K).add hA).add hB
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hT.eventually_lt_const (show K < (1 + η) * K by nlinarith [mul_pos hη hK])] with M hM h
  have hMpos := zero_lt_one.trans_le hM
  have hP := Real.rpow_pos_of_pos hMpos (5 / 3 : ℝ)
  have hPow : M ^ (-5 / 9 : ℝ) * M ^ (5 / 3 : ℝ) = M ^ (10 / 9 : ℝ) := by
    rw [← Real.rpow_add hMpos]
    congr 1
    norm_num
  have hmul := mul_le_mul_of_nonneg_right h.le hP.le
  rw [add_mul, add_mul, div_mul_cancel₀ _ hP.ne', mul_assoc B, hPow] at hmul
  rw [priceTarget_eq p hM]
  exact hmul

theorem eventually_filling_energy (p : Body.Calibration b) (C : ℝ) (hC : 0 ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℝ in atTop, ∀ τ ≤ (1 / 2048 : ℝ), ∀ v : x.H.E, Filling x p M τ C v →
      Supported x v (fun _ k _ => Body.energy c k ≤
        (1 + η) * (Body.kappa p true) ^ (-8 / 3 : ℝ) * M ^ (5 / 3 : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_energy_envelope p hη (C + 12) 0]
    with M hM hE
  intro τ hτ v hv n
  have hwidth : C * M ^ (-1 + 2 * τ) ≤ C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hM (by linarith : -1 + 2 * τ ≤ 0)) hC
  filter_upwards [filling_energy hM hv n] with k hk σ hn
  have he := hk σ hn
  simp only [zero_mul, add_zero] at hE
  linarith only [hwidth, he, hE]

end QG.Scalar.Binding.HardLarge
