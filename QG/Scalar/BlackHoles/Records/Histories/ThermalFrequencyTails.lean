import QG.Scalar.BlackHoles.Records.Histories.ThermalRiemann
import QG.Scalar.BlackHoles.Barriers.Apertures.ThermalPointwise
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform endpoint control for the two fixed-list thermal frequency limits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Scalar.Barriers

private theorem occupation_frequency_bound (F : Barrier) (i : ModeIndex)
    {r rate x₀ x k : ℝ} (hr : 0 < r) (h₀ : 0 < x₀) (hrate : r ≤ rate)
    (hx : x₀ ≤ x) (hk : 0 < k) :
    0 < thermalOccupationDensity F i rate (x * k) ∧
      thermalOccupationDensity F i rate (x * k) ≤
        Real.exp (-(r * x₀ * k)) / (2 * (r * x₀ * k)) := by
  have hratePos := hr.trans_le hrate
  have hzx := mul_pos (h₀.trans_le hx) hk
  let z := rate * (x * k) / (4 * Real.pi)
  have hz : 0 < z := by dsimp only [z]; positivity
  have hΓ := transmission_bounds F i.high hzx
  have heq : thermalOccupationDensity F i rate (x * k) =
      Γ F i.type i.degree (x * k) * thermal z := by
    unfold thermalOccupationDensity thermal
    rw [div_eq_mul_inv]
    congr 4
    dsimp only [z]
    have hπ := Real.pi_pos.ne'
    field_simp
    ring
  rw [heq]
  refine ⟨mul_pos hΓ.1 (thermal_pos hz), ?_⟩
  have h₁ : 0 < r * x₀ * k := by positivity
  have h₂ : r * x₀ * k ≤ rate * (x * k) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hrate hx h₀.le hratePos.le) hk.le
  have hden : 4 * Real.pi * z = rate * (x * k) := by
    dsimp only [z]
    have hπ := Real.pi_pos.ne'
    field_simp
  calc
    _ ≤ thermal z := mul_le_of_le_one_left (thermal_pos hz).le hΓ.2
    _ ≤ Real.exp (-(4 * Real.pi * z)) / (8 * Real.pi * z) := thermal_le hz
    _ = Real.exp (-(rate * (x * k))) / (2 * (rate * (x * k))) := by
      rw [← hden]
      ring_nf
    _ ≤ _ := div_le_div₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.mpr (neg_le_neg h₂)) (by positivity)
      (mul_le_mul_of_nonneg_left h₂ (by norm_num))

private theorem boson_le_log_add_one {n : ℝ} (hn : 0 < n) :
    boson n ≤ Real.log (1 + n) + 1 := by
  have he : 1 + n⁻¹ = (1 + n) / n := by
    field_simp
    ring
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + n⁻¹ by positivity)
  have hm : n * Real.log (1 + n⁻¹) ≤ 1 := by
    calc
      _ ≤ n * ((1 + n⁻¹) - 1) := mul_le_mul_of_nonneg_left h hn.le
      _ = 1 := by rw [add_sub_cancel_left, mul_inv_cancel₀ hn.ne']
  rw [he, Real.log_div (by positivity) hn.ne'] at hm
  unfold boson
  linarith

/-- A uniform low-frequency logarithmic and high-frequency exponential
envelope for both thermal weights, simultaneously for all lines. -/
theorem thermalFrequency_modal_envelopes {r x₀ : ℝ} (hr : 0 < r) (hx₀ : 0 < x₀) :
    ∃ C > (0 : ℝ), ∃ h > (0 : ℝ), ∀ (F : Barrier) (i : ModeIndex) {rate x k : ℝ},
      r ≤ rate → x₀ ≤ x → 0 < k →
      let n := thermalOccupationDensity F i rate (x * k)
      (0 ≤ k * n ∧ 0 ≤ boson n) ∧
      (k ≤ 1 → k * n ≤ C * (1 - Real.log k) ∧ boson n ≤ C * (1 - Real.log k)) ∧
      (1 ≤ k → k * n ≤ C * Real.exp (-h * k) ∧ boson n ≤ C * Real.exp (-h * k)) := by
  let c := r * x₀
  let A := 1 / (2 * c)
  let B := 1 + Real.log (1 + A)
  let C := A + B + 4 * Real.sqrt A
  have hc : 0 < c := mul_pos hr hx₀
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (Real.log_nonneg (le_add_of_nonneg_right hA.le))
  have hC : 0 < C := by dsimp only [C]; positivity [show 0 < B by linarith]
  have hCA : A ≤ C := by dsimp only [C]; linarith [Real.sqrt_nonneg A]
  have hCB : B ≤ C := by dsimp only [C]; linarith [Real.sqrt_nonneg A]
  have hCS : 4 * Real.sqrt A ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, c / 2, half_pos hc, fun F i rate x k hrate hx hk => ?_⟩
  let n := thermalOccupationDensity F i rate (x * k)
  obtain ⟨hn, hn₁⟩ := occupation_frequency_bound F i hr hx₀ hrate hx hk
  change 0 < n at hn
  have hN : n ≤ A * Real.exp (-c * k) / k := by
    refine hn₁.trans_eq ?_
    dsimp only [c, A]
    rw [neg_mul]
    ring
  have hmass : k * n ≤ A * Real.exp (-c * k) := by
    rw [mul_comm k n]
    exact (le_div_iff₀ hk).mp hN
  have hexp : Real.exp (-c * k) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hk.le)
  have hNA : n ≤ A / k := hN.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hA.le hexp) hk.le)
  refine ⟨⟨mul_nonneg hk.le hn.le, (QG.Scalar.Barriers.boson_pos hn).le⟩,
    fun hk₁ => ?_, fun hk₁ => ?_⟩
  · have hlog : Real.log k ≤ 0 := Real.log_nonpos hk.le hk₁
    have hL : 1 ≤ 1 - Real.log k := by linarith
    constructor
    · exact hmass.trans ((mul_le_of_le_one_right hA.le hexp).trans
        (hCA.trans (le_mul_of_one_le_right hC.le hL)))
    · have htop : 1 + n ≤ (1 + A) / k := (le_div_iff₀ hk).mpr (by
        have hmul := (le_div_iff₀ hk).mp hNA
        linarith only [show (1 + n) * k = k + n * k by ring, hk₁, hmul])
      have hl := Real.log_le_log (show 0 < 1 + n by positivity) htop
      rw [Real.log_div (by positivity) hk.ne'] at hl
      calc
        _ ≤ B - Real.log k := by
          have := boson_le_log_add_one hn
          dsimp only [B]
          linarith
        _ ≤ B * (1 - Real.log k) := by
          have := mul_nonneg (sub_nonneg.mpr hB) (neg_nonneg.mpr hlog)
          nlinarith only [this]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCB (zero_le_one.trans hL)
  · have he : Real.exp (-c * k) ≤ Real.exp (-(c / 2) * k) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc.le hk.le])
    constructor
    · exact hmass.trans (mul_le_mul hCA he (Real.exp_nonneg _) hC.le)
    · have hN' := hN.trans (div_le_self (show 0 ≤ A * Real.exp (-c * k) by positivity) hk₁)
      have hs := Real.sqrt_le_sqrt hN'
      rw [Real.sqrt_mul hA.le] at hs
      have heq : Real.sqrt (Real.exp (-c * k)) = Real.exp (-(c / 2) * k) := by
        rw [← Real.sqrt_sq (Real.exp_nonneg (-(c / 2) * k)), pow_two, ← Real.exp_add]
        congr 2
        ring
      rw [heq] at hs
      calc
        _ ≤ 4 * Real.sqrt n := boson_le_sqrt hn
        _ ≤ 4 * (Real.sqrt A * Real.exp (-(c / 2) * k)) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
        _ = (4 * Real.sqrt A) * Real.exp (-(c / 2) * k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCS (Real.exp_nonneg _)

private def grid (δ : ℝ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * δ

private theorem grid_pos {δ : ℝ} (hδ : 0 < δ) (j : ℕ) : 0 < grid δ j := by
  unfold grid
  positivity

private theorem grid_range_iff {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (j : ℕ) :
    j ∈ Finset.range ⌊a / δ⌋₊ ↔ grid δ j ≤ a := by
  rw [Finset.mem_range, ← Nat.succ_le_iff, Nat.le_floor_iff (div_nonneg ha hδ.le),
    Nat.cast_succ, le_div_iff₀ hδ, grid]

private theorem right_grid_sum_le_integral {g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (m N : ℕ) (hg : IntervalIntegrable g volume ((m : ℝ) * δ) (((m + N : ℕ) : ℝ) * δ))
    (hanti : AntitoneOn g (Ioc ((m : ℝ) * δ) (((m + N : ℕ) : ℝ) * δ))) :
    δ * (∑ j ∈ Finset.range N, g (grid δ (j + m))) ≤
      ∫ k in ((m : ℝ) * δ)..(((m + N : ℕ) : ℝ) * δ), g k := by
  let e (j : ℕ) := ((m + j : ℕ) : ℝ) * δ
  have he : Monotone e := fun _ _ h => mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.add_le_add_left h m) hδ.le
  have heδ (j : ℕ) : e (j + 1) - e j = δ := by dsimp [e]; push_cast; ring
  have hegrid (j : ℕ) : grid δ (j + m) = e (j + 1) := by
    dsimp [grid, e]
    push_cast
    ring
  have hgz : IntervalIntegrable g volume (e 0) (e N) := by simpa [e] using hg
  have hanti' : AntitoneOn g (Ioc (e 0) (e N)) := by simpa [e] using hanti
  have hcell (j : ℕ) (hj : j < N) : IntervalIntegrable g volume (e j) (e (j + 1)) := by
    have hle := he (Nat.le_succ j)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hgz.1.mono_set (Ioc_subset_Ioc (he (Nat.zero_le j)) (he (Nat.succ_le_of_lt hj)))
  change _ ≤ ∫ k in (m : ℝ) * δ..e N, g k
  rw [show (m : ℝ) * δ = e 0 by simp [e], Finset.mul_sum,
    ← intervalIntegral.sum_integral_adjacent_intervals hcell]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjN := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have hstep := he (Nat.le_succ j)
  have hstrict : e j < e (j + 1) := by linarith only [heδ j, hδ]
  rw [hegrid, ← heδ j, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hstep intervalIntegrable_const
    (hcell j (Finset.mem_range.mp hj)) fun k hk => ?_
  exact hanti' ⟨(he (Nat.zero_le j)).trans_lt hk.1, hk.2.le.trans (he hjN)⟩
    ⟨(he (Nat.zero_le j)).trans_lt hstrict, he hjN⟩ hk.2.le

private theorem low_interval_integrable (a b : ℝ) :
    IntervalIntegrable (fun k : ℝ => 1 - Real.log k) volume a b :=
  intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'

private theorem low_envelope_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ k in Ioc 0 a, (1 - Real.log k)) = a * (2 - Real.log a) := by
  rw [← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const, smul_eq_mul, integral_log]
  ring

/-- The logarithmic low-frequency tail holds on every positive mesh. -/
private theorem frequencyGrid_low_log_tail {δ a : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    δ * (∑ j ∈ Finset.range ⌊a / δ⌋₊, (1 - Real.log (grid δ j))) ≤
      a * (2 - Real.log a) := by
  let n := ⌊a / δ⌋₊
  have hn : (n : ℝ) * δ ≤ a :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ha hδ.le))
  have hbound := right_grid_sum_le_integral hδ 0 n (low_interval_integrable _ _)
    (g := fun k => 1 - Real.log k) (fun _ hk _ _ hkl =>
      sub_le_sub_left (Real.log_le_log (by simpa using hk.1) hkl) _)
  simp only [Nat.add_zero, Nat.zero_add, Nat.cast_zero, zero_mul] at hbound
  refine hbound.trans ?_
  rw [← low_envelope_integral ha]
  refine (intervalIntegral.integral_mono_interval le_rfl
      (mul_nonneg (Nat.cast_nonneg n) hδ.le) hn ?_ (low_interval_integrable 0 a)).trans_eq
      (intervalIntegral.integral_of_le ha)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
  exact sub_nonneg.mpr ((Real.log_nonpos hk.1.le (hk.2.trans ha₁)).trans zero_le_one)

private theorem high_envelope_integral {h : ℝ} (hh : 0 < h) (b : ℝ) :
    (∫ k in Ioi b, Real.exp (-h * k)) = Real.exp (-h * b) / h := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hh), div_neg, neg_div]
  ring

private theorem grid_exp_summable {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) (n : ℕ) :
    Summable (fun j : ℕ => Real.exp (-h * grid δ (j + n))) := by
  let q := Real.exp (-h * δ)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh) hδ)
  have hs := (summable_geometric_of_lt_one (Real.exp_nonneg (-h * δ)) hq).mul_left
    (Real.exp (-h * grid δ n))
  refine hs.congr fun j => ?_
  dsimp only [grid, q]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The exponential high-frequency tail starts at the first right endpoint
strictly above the cutoff. The one-cell correction is explicit. -/
private theorem frequencyGrid_high_exp_tail {δ b h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    δ * (∑' j : ℕ, Real.exp (-h * grid δ (j + ⌊b / δ⌋₊))) ≤
      Real.exp (-h * (b - δ)) / h := by
  let n := ⌊b / δ⌋₊
  let f (k : ℝ) := Real.exp (-h * k)
  have hfloor : b < ((n : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hInt := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hh) ((n : ℝ) * δ)
  have hanti : Antitone f := fun _ _ hxy =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hh.le))
  have hsum := grid_exp_summable hδ hh n
  change δ * (∑' j : ℕ, f (grid δ (j + n))) ≤ _
  rw [← hsum.tsum_mul_left]
  refine ((hsum.mul_left δ).tsum_le_of_sum_le (fun s => ?_)).trans
    (show (∫ k in Ioi ((n : ℝ) * δ), f k) ≤ _ from ?_)
  · obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    have hsub : (∑ j ∈ s, δ * f (grid δ (j + n))) ≤
        ∑ j ∈ Finset.range N, δ * f (grid δ (j + n)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ =>
        mul_nonneg hδ.le (Real.exp_nonneg _))
    refine hsub.trans ?_
    rw [← Finset.mul_sum]
    have hstep : (n : ℝ) * δ ≤ (((n + N : ℕ) : ℝ)) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right n N) hδ.le
    have hI : IntervalIntegrable f volume ((n : ℝ) * δ) (((n + N : ℕ) : ℝ) * δ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hstep]
      exact hInt.mono_set fun _ hk => hk.1
    refine (right_grid_sum_le_integral hδ n N hI (hanti.antitoneOn _)).trans ?_
    rw [intervalIntegral.integral_of_le hstep]
    exact setIntegral_mono_set hInt (Eventually.of_forall fun _ => Real.exp_nonneg _)
      (show Ioc ((n : ℝ) * δ) (((n + N : ℕ) : ℝ) * δ) ⊆ Ioi ((n : ℝ) * δ) from
        fun _ hk => hk.1).eventuallySubset
  · change (∫ k in Ioi ((n : ℝ) * δ), Real.exp (-h * k)) ≤ _
    rw [high_envelope_integral hh]
    exact div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hh.le))) hh.le

private theorem grid_tails {δ a b C h : ℝ} {f : ℕ → ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hC : 0 ≤ C) (hh : 0 < h) (hf : Summable f)
    (hlo : ∀ j, grid δ j ≤ a → f j ≤ C * (1 - Real.log (grid δ j)))
    (hhi : ∀ j, b < grid δ j → f j ≤ C * Real.exp (-h * grid δ j)) :
    (δ * ∑ j ∈ Finset.range ⌊a / δ⌋₊, f j) ≤ C * (a * (2 - Real.log a)) ∧
    (δ * ∑' j : ℕ, f (j + ⌊b / δ⌋₊)) ≤ C * (Real.exp (-h * (b - 1)) / h) := by
  constructor
  · calc
      _ ≤ δ * (∑ j ∈ Finset.range ⌊a / δ⌋₊, C * (1 - Real.log (grid δ j))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
          hlo j ((grid_range_iff hδ ha j).mp hj)) hδ.le
      _ = C * (δ * (∑ j ∈ Finset.range ⌊a / δ⌋₊, (1 - Real.log (grid δ j)))) := by
        rw [← Finset.mul_sum, mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (frequencyGrid_low_log_tail hδ ha ha₁) hC
  · let n := ⌊b / δ⌋₊
    have hb₀ : 0 ≤ b := zero_le_one.trans hb
    have hstart (j : ℕ) : b < grid δ (j + n) := by
      refine lt_of_not_ge (fun hj => ?_)
      have hhj := (grid_range_iff hδ hb₀ (j + n)).mpr hj
      exact (Nat.not_lt_of_ge (Nat.le_add_left n j)) (Finset.mem_range.mp hhj)
    have hg := grid_exp_summable hδ hh n
    have hbound := ((summable_nat_add_iff n).mpr hf).tsum_le_tsum
      (fun j => hhi (j + n) (hstart j)) (hg.mul_left C)
    calc
      _ ≤ δ * (∑' j : ℕ, C * Real.exp (-h * grid δ (j + n))) :=
        mul_le_mul_of_nonneg_left hbound hδ.le
      _ = C * (δ * ∑' j : ℕ, Real.exp (-h * grid δ (j + n))) := by
        rw [hg.tsum_mul_left, mul_left_comm]
      _ ≤ C * (Real.exp (-h * (b - δ)) / h) :=
        mul_le_mul_of_nonneg_left (frequencyGrid_high_exp_tail (b := b) hδ hh) hC
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hh.le) hC
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (sub_le_sub_left hδ₁ b) (neg_nonpos.mpr hh.le))

private theorem low_envelope_integrable_scaled (C : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun k : ℝ => C * (1 - Real.log k)) (Ioc 0 a) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    (low_interval_integrable 0 a)).integrable.const_mul C

private theorem high_envelope_integrable_scaled (C : ℝ) {h : ℝ} (hh : 0 < h) (b : ℝ) :
    IntegrableOn (fun k : ℝ => C * Real.exp (-h * k)) (Ioi b) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hh) b).integrable.const_mul C

private theorem integrableOn_of_frequency_envelopes {f : ℝ → ℝ} {C h : ℝ}
    (hh : 0 < h) (hf : ContinuousOn f (Ioi 0))
    (hpos : ∀ k > 0, 0 ≤ f k)
    (hlo : ∀ k ∈ Ioc 0 1, f k ≤ C * (1 - Real.log k))
    (hhi : ∀ k ∈ Ioi 1, f k ≤ C * Real.exp (-h * k)) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · refine (low_envelope_integrable_scaled C (zero_le_one' ℝ)).integrable.mono'
      ((hf.mono (fun _ hk => hk.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    rw [Real.norm_of_nonneg (hpos k hk.1)]
    exact hlo k hk
  · refine (high_envelope_integrable_scaled C hh 1).integrable.mono'
      ((hf.mono (Ioi_subset_Ioi (zero_le_one' ℝ))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_of_nonneg (hpos k (zero_lt_one.trans hk))]
    exact hhi k hk

private theorem continuum_tails {f : ℝ → ℝ} {a b C h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) (hf : IntegrableOn f (Ioi 0))
    (hlo : ∀ k ∈ Ioc 0 a, f k ≤ C * (1 - Real.log k))
    (hhi : ∀ k ∈ Ioi b, f k ≤ C * Real.exp (-h * k)) :
    (∫ k in Ioc 0 a, f k) ≤ C * (a * (2 - Real.log a)) ∧
    (∫ k in Ioi b, f k) ≤ C * (Real.exp (-h * b) / h) := by
  constructor
  · have hu := setIntegral_mono_on (hf.mono_set (fun _ hk => hk.1))
      (low_envelope_integrable_scaled C ha) measurableSet_Ioc hlo
    rwa [integral_const_mul, low_envelope_integral ha] at hu
  · have hu := setIntegral_mono_on (hf.mono_set (Ioi_subset_Ioi hb))
      (high_envelope_integrable_scaled C hh b) measurableSet_Ioi hhi
    rwa [integral_const_mul, high_envelope_integral hh] at hu

private theorem integral_frequency_split {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ k in Ioi 0, f k) = (∫ k in Ioc 0 a, f k) + (∫ k in a..b, f k) +
      ∫ k in Ioi b, f k := by
  rw [← Ioc_union_Ioi_eq_Ioi (ha.trans hab),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf.mono_set (fun _ hk => hk.1)) (hf.mono_set (Ioi_subset_Ioi (ha.trans hab))),
    ← Ioc_union_Ioc_eq_Ioc ha hab,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.mono_set (fun _ hk => hk.1)) (hf.mono_set (fun _ hk => ha.trans_lt hk.1)),
    intervalIntegral.integral_of_le hab]

/-- The period-normalized full right-endpoint series on a finite line list. -/
def thermalFrequencyFull (d : Mesh) (F : Barrier) (L : Finset ModeIndex)
    (weight : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∑ i ∈ L, ∑' j : ℕ, weight (((j : ℝ) + 1) * d.δ) (nThermal d F x i j)) / τ₀ d

/-- The period-normalized matched continuum integral on a finite line list. -/
def thermalFrequencyContinuum (F : Barrier) (L : Finset ModeIndex)
    (weight : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ k in Ioi 0, ∑ i ∈ L, weight k (occupation F i (x * k))) / (2 * Real.pi)

private theorem normalized_grid_tails {d : Mesh} {a b C h : ℝ} {f : ℕ → ℝ}
    (hδ₁ : d.δ ≤ 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hC : 0 ≤ C) (hh : 0 < h) (hf : Summable f) (hpos : ∀ j, 0 ≤ f j)
    (hlo : ∀ j, grid d.δ j ≤ a → f j ≤ C * (1 - Real.log (grid d.δ j)))
    (hhi : ∀ j, b < grid d.δ j → f j ≤ C * Real.exp (-h * grid d.δ j)) :
    |(∑' j : ℕ, f j) / τ₀ d - (∑ j ∈ frequencyBandIndices d.δ a b, f j) / τ₀ d| ≤
      (C * (a * (2 - Real.log a)) + C * (Real.exp (-h * (b - 1)) / h)) / (2 * Real.pi) := by
  let m := ⌊a / d.δ⌋₊
  let n := ⌊b / d.δ⌋₊
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1
  have hπ : 0 < 2 * Real.pi := by positivity
  have hmn : m ≤ n := Nat.floor_mono (div_le_div_of_nonneg_right (ha₁.trans hb) hδ.le)
  obtain ⟨hL, hH⟩ := grid_tails hδ hδ₁ ha ha₁ hb hC hh hf hlo hhi
  have hrest : 0 ≤ (∑ j ∈ Finset.range m, f j) + ∑' j : ℕ, f (j + n) :=
    add_nonneg (Finset.sum_nonneg fun j _ => hpos j) (tsum_nonneg fun j => hpos _)
  have hsplit := hf.sum_add_tsum_nat_add n
  rw [← Finset.sum_range_add_sum_Ico f hmn] at hsplit
  rw [← sub_div, ← hsplit]
  change |((∑ j ∈ Finset.range m, f j) + (∑ j ∈ Finset.Ico m n, f j) +
      (∑' j : ℕ, f (j + n)) - (∑ j ∈ Finset.Ico m n, f j)) / τ₀ d| ≤ _
  rw [show (∑ j ∈ Finset.range m, f j) + (∑ j ∈ Finset.Ico m n, f j) +
      (∑' j : ℕ, f (j + n)) - (∑ j ∈ Finset.Ico m n, f j) =
      (∑ j ∈ Finset.range m, f j) + ∑' j : ℕ, f (j + n) by ring,
    frequencyBand_sum_div_period, abs_of_nonneg (by positivity [hv.1, hrest])]
  refine (div_le_div_iff_of_pos_right hπ).mpr ?_
  refine (mul_le_of_le_one_left (mul_nonneg hδ.le hrest) hv.2.le).trans ?_
  rw [mul_add]
  exact add_le_add hL hH

private theorem normalized_continuum_tails {f : ℝ → ℝ} {a b C h : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hh : 0 < h) (hf : IntegrableOn f (Ioi 0))
    (hpos : ∀ k > 0, 0 ≤ f k)
    (hlo : ∀ k ∈ Ioc 0 a, f k ≤ C * (1 - Real.log k))
    (hhi : ∀ k ∈ Ioi b, f k ≤ C * Real.exp (-h * k)) :
    |(∫ k in Ioi 0, f k) / (2 * Real.pi) - (∫ k in a..b, f k) / (2 * Real.pi)| ≤
      (C * (a * (2 - Real.log a)) + C * (Real.exp (-h * b) / h)) / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hnonneg : 0 ≤ (∫ k in Ioc 0 a, f k) + ∫ k in Ioi b, f k :=
    add_nonneg (setIntegral_nonneg measurableSet_Ioc fun k hk => hpos k hk.1)
      (setIntegral_nonneg measurableSet_Ioi fun k hk => hpos k ((ha.trans hab).trans_lt hk))
  obtain ⟨hL, hH⟩ := continuum_tails ha (ha.trans hab) hh hf hlo hhi
  rw [integral_frequency_split hf ha hab, ← sub_div]
  have he : (∫ k in Ioc 0 a, f k) + (∫ k in a..b, f k) + (∫ k in Ioi b, f k) -
      (∫ k in a..b, f k) = (∫ k in Ioc 0 a, f k) + ∫ k in Ioi b, f k := by ring
  rw [he, abs_of_nonneg (div_nonneg hnonneg hπ.le)]
  exact div_le_div_of_nonneg_right (add_le_add hL hH) hπ.le

/-- The same coefficients give uniform lower and upper frequency tails for
both fixed-list thermal rates. The grid estimate covers all `0 < δ ≤ 1` and
`r ≤ rate`, and the continuum is the matched rate `4π`. -/
theorem thermalFrequency_tails (F : Barrier) (L : Finset ModeIndex)
    {r x₀ : ℝ} (hr : 0 < r) (hr₀ : r ≤ 4 * Real.pi) (hx₀ : 0 < x₀) :
    ∃ C ≥ (0 : ℝ), ∃ h > (0 : ℝ), ∀ (weight : ℝ → ℝ → ℝ),
      (weight = (· * ·) ∨ weight = fun _ => boson) →
      ∀ {x : ℝ}, x₀ ≤ x →
        IntegrableOn (fun k => ∑ i ∈ L, weight k (occupation F i (x * k))) (Ioi 0) ∧
        ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 1 ≤ b →
          (∀ d : Mesh, d.δ ≤ 1 → r ≤ d.rate →
            |thermalFrequencyFull d F L weight x - thermalFrequencyBand d F L a b weight x| ≤
              (C * (a * (2 - Real.log a)) + C * (Real.exp (-h * (b - 1)) / h)) /
                (2 * Real.pi)) ∧
          |thermalFrequencyContinuum F L weight x -
            (∫ k in a..b, ∑ i ∈ L, weight k (occupation F i (x * k))) / (2 * Real.pi)| ≤
              (C * (a * (2 - Real.log a)) + C * (Real.exp (-h * b) / h)) / (2 * Real.pi) := by
  obtain ⟨K, hK, h, hh, hmodal⟩ := thermalFrequency_modal_envelopes hr hx₀
  let C := (L.card : ℝ) * K
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hK.le
  refine ⟨C, hC, h, hh, fun weight hw x hx => ?_⟩
  have hxpos := hx₀.trans_le hx
  let f (rate k : ℝ) := ∑ i ∈ L, weight k (thermalOccupationDensity F i rate (x * k))
  let g (k : ℝ) := ∑ i ∈ L, weight k (occupation F i (x * k))
  have hg (k : ℝ) : g k = f (4 * Real.pi) k := by
    simp only [g, f, thermalOccupationDensity_matched]
  have hbound {rate k : ℝ} (hrate : r ≤ rate) (hk : 0 < k) :
      0 ≤ f rate k ∧
      (k ≤ 1 → f rate k ≤ C * (1 - Real.log k)) ∧
      (1 ≤ k → f rate k ≤ C * Real.exp (-h * k)) := by
    have hbnd (u : ℝ) (hu : ∀ i ∈ L,
        weight k (thermalOccupationDensity F i rate (x * k)) ≤ K * u) :
        f rate k ≤ C * u := by
      change (∑ i ∈ L, weight k (thermalOccupationDensity F i rate (x * k))) ≤ C * u
      calc
        _ ≤ ∑ _i ∈ L, K * u := Finset.sum_le_sum hu
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, C, mul_assoc]
    refine ⟨Finset.sum_nonneg (fun i _ => ?_), fun hk₁ => hbnd _ (fun i _ => ?_),
      fun hk₁ => hbnd _ (fun i _ => ?_)⟩
    · obtain ⟨hi, _, _⟩ := hmodal F i hrate hx hk
      rcases hw with he | he
      · simpa only [he] using hi.1
      · simpa only [he] using hi.2
    · obtain ⟨_, hi, _⟩ := hmodal F i hrate hx hk
      rcases hw with he | he
      · simpa only [he] using (hi hk₁).1
      · simpa only [he] using (hi hk₁).2
    · obtain ⟨_, _, hi⟩ := hmodal F i hrate hx hk
      rcases hw with he | he
      · simpa only [he] using (hi hk₁).1
      · simpa only [he] using (hi hk₁).2
  have hcg : ContinuousOn g (Ioi 0) := by
    refine continuousOn_finsetSum L fun i _ => ?_
    have hm : MapsTo (fun k : ℝ => x * k) (Ioi 0) (Ioi 0) := fun _ hk => mul_pos hxpos hk
    rcases hw with he | he
    · simp only [he]
      exact continuousOn_id.mul
        ((occupation_continuousOn F i).comp (by fun_prop) hm)
    · simp only [he]
      exact (boson_occupation_continuousOn F i).comp (by fun_prop) hm
  have hposg (k : ℝ) (hk : 0 < k) : 0 ≤ g k := hg k ▸ (hbound hr₀ hk).1
  have hloG (k : ℝ) (hk : 0 < k) (hk₁ : k ≤ 1) : g k ≤ C * (1 - Real.log k) :=
    hg k ▸ (hbound hr₀ hk).2.1 hk₁
  have hhiG (k : ℝ) (hk : 0 < k) (hk₁ : 1 ≤ k) : g k ≤ C * Real.exp (-h * k) :=
    hg k ▸ (hbound hr₀ hk).2.2 hk₁
  have hIg : IntegrableOn g (Ioi 0) :=
    integrableOn_of_frequency_envelopes hh hcg hposg (fun k hk => hloG k hk.1 hk.2)
      (fun k hk => hhiG k (zero_lt_one.trans hk) hk.le)
  refine ⟨hIg, fun {a b} ha ha₁ hb => ⟨?_, ?_⟩⟩
  · intro d hδ₁ hrated
    have hδ := d.positive.2.1
    have hem (i : ModeIndex) : Summable (fun j : ℕ =>
        weight (grid d.δ j) (thermalOccupationDensity F i d.rate (x * grid d.δ j))) := by
      simp only [grid, ← nThermal_eq_thermalOccupationDensity]
      rcases hw with he | he
      · simpa only [he] using drift_summable d F hxpos i
      · simpa only [he] using production_summable d F hxpos i
    have hs : Summable (fun j : ℕ => f d.rate (grid d.δ j)) :=
      summable_sum (fun i _ => hem i)
    have hm : thermalFrequencyFull d F L weight x =
        (∑' j : ℕ, f d.rate (grid d.δ j)) / τ₀ d := by
      rw [thermalFrequencyFull]
      simp only [nThermal_eq_thermalOccupationDensity, f, grid]
      exact congrArg (· / τ₀ d) (Summable.tsum_finsetSum (s := L) (fun i _ => hem i)).symm
    have hband : thermalFrequencyBand d F L a b weight x =
        (∑ j ∈ frequencyBandIndices d.δ a b, f d.rate (grid d.δ j)) / τ₀ d := by
      simp only [thermalFrequencyBand, f, grid, nThermal_eq_thermalOccupationDensity]
      rw [Finset.sum_comm]
    rw [hm, hband]
    exact normalized_grid_tails hδ₁ ha ha₁ hb hC hh hs
      (fun j => (hbound hrated (grid_pos hδ j)).1)
      (fun j hj => (hbound hrated (grid_pos hδ j)).2.1 (hj.trans ha₁))
      (fun j hj => (hbound hrated (grid_pos hδ j)).2.2 (hb.trans hj.le))
  · exact normalized_continuum_tails ha (ha₁.trans hb) hh hIg hposg
      (fun k hk => hloG k hk.1 (hk.2.trans ha₁))
      (fun k hk => hhiG k (zero_lt_one.trans (hb.trans_lt hk)) (hb.trans hk.le))

/-- Full-frequency convergence, uniformly on the compact positive mass
interval, for either thermal rate and any fixed finite multiplet list. -/
theorem thermalFrequencyFull_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    (d : ι → Mesh) (F : Barrier) (L : Finset ModeIndex) {weight : ℝ → ℝ → ℝ}
    (hw : weight = (· * ·) ∨ weight = fun _ => boson) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀)
    (hδ : Tendsto (fun n => (d n).δ) l (𝓝 0))
    (hrate : Tendsto (fun n => (d n).rate) l (𝓝 (4 * Real.pi)))
    (hspeed : Tendsto (fun n => (d n).v) l (𝓝 1)) :
    TendstoUniformlyOn (fun n => thermalFrequencyFull (d n) F L weight)
      (thermalFrequencyContinuum F L weight) l (Icc x₀ x₁) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨C, hC, h, hh, ht⟩ := thermalFrequency_tails F L hπ
    (by linarith only [hπ]) hx₀
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let low (a : ℝ) := C * (a * (2 - Real.log a)) / (2 * Real.pi)
  let high (b : ℝ) := C * (Real.exp (-h * (b - 1)) / h) / (2 * Real.pi)
  have hl : Tendsto low (𝓝 (0 : ℝ)) (𝓝 0) := by
    have hlog := Real.continuous_mul_log.continuousAt (x := 0)
    have he : ContinuousAt low 0 := by
      have hf : ContinuousAt (fun a : ℝ => C * (a * 2 - a * Real.log a) / (2 * Real.pi)) 0 :=
        continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).sub hlog)
          |>.div_const _
      simpa only [← mul_sub] using hf
    simpa [low] using he.tendsto
  have hu : Tendsto high atTop (𝓝 0) := by
    have hl' : Tendsto (fun b : ℝ => b - 1) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        (tendsto_atTop_add_const_right atTop (-(1 : ℝ)) tendsto_id)
    have hh' := (tendsto_const_mul_atTop_of_pos hh).mpr hl'
    have hex := Real.tendsto_exp_neg_atTop_nhds_zero.comp hh'
    have hf : Tendsto (fun b : ℝ => Real.exp (-h * (b - 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using hex
    simpa only [high, zero_div, mul_zero] using
      ((hf.div_const h).const_mul C).div_const (2 * Real.pi)
  have he : 0 < ε / 6 := by positivity
  have hae : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  have hbe : ∀ᶠ b : ℝ in atTop, b ∈ Ici 1 := Ici_mem_atTop 1
  obtain ⟨a, ha, hlow⟩ := (hae.and
    ((hl.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds he))).exists
  obtain ⟨b, hb, hhigh⟩ := (hbe.and (hu.eventually (gt_mem_nhds he))).exists
  have hab := ha.2.trans hb
  have hband : TendstoUniformlyOn
      (fun n x => thermalFrequencyBand (d n) F L a b weight x)
      (fun x => (∫ k in a..b, ∑ i ∈ L, weight k (occupation F i (x * k))) / (2 * Real.pi))
      l (Icc x₀ x₁) := by
    rcases hw with rfl | rfl
    · exact thermalDriftBand_tendstoUniformlyOn d F L hx₀ ha.1 hab hδ hrate hspeed
    · exact thermalEntropyBand_tendstoUniformlyOn d F L hx₀ ha.1 hab hδ hrate hspeed
  have hbh := Metric.tendstoUniformlyOn_iff.mp hband (ε / 3) (by positivity)
  have hre : ∀ᶠ n in l, 2 * Real.pi < (d n).rate :=
    hrate.eventually (lt_mem_nhds (by linarith only [hπ]))
  have hde : ∀ᶠ n in l, (d n).δ < 1 := hδ.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hre, hde, hbh] with n hn hδn hbn
  intro x hx
  obtain ⟨hA, hB⟩ := (ht weight hw hx.1).2 ha.1.le ha.2 hb
  have hAL := hA (d n) hδn.le hn.le
  have hmono : C * (Real.exp (-h * b) / h) ≤ C * (Real.exp (-h * (b - 1)) / h) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hh.le) hC
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hh.le))
  have hBL := hB.trans (div_le_div_of_nonneg_right (add_le_add le_rfl hmono) hπ.le)
  rw [add_div] at hAL hBL
  change _ ≤ low a + high b at hAL hBL
  have hmid := hbn x hx
  rw [Real.dist_eq] at hmid ⊢
  let W := thermalFrequencyContinuum F L weight x
  let B := (∫ k in a..b, ∑ i ∈ L, weight k (occupation F i (x * k))) / (2 * Real.pi)
  let A := thermalFrequencyBand (d n) F L a b weight x
  let V := thermalFrequencyFull (d n) F L weight x
  change |W - V| < ε
  calc
    |W - V| ≤ |W - B| + |B - A| + |A - V| := by
      exact (abs_sub_le W A V).trans (add_le_add (abs_sub_le W B A) le_rfl)
    _ < ε := by
      rw [abs_sub_comm A V]
      linarith only [hmid, hAL, hBL, hlow, hhigh]

/-- Full-frequency drift limit on any fixed finite line list. -/
theorem thermalDriftFull_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    (d : ι → Mesh) (F : Barrier) (L : Finset ModeIndex) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀)
    (hδ : Tendsto (fun n => (d n).δ) l (𝓝 0))
    (hrate : Tendsto (fun n => (d n).rate) l (𝓝 (4 * Real.pi)))
    (hspeed : Tendsto (fun n => (d n).v) l (𝓝 1)) :
    TendstoUniformlyOn (fun n => thermalFrequencyFull (d n) F L (· * ·))
      (thermalFrequencyContinuum F L (· * ·)) l (Icc x₀ x₁) :=
  thermalFrequencyFull_tendstoUniformlyOn d F L (Or.inl rfl) hx₀ hδ hrate hspeed

/-- Full-frequency entropy production limit on any fixed finite line list. -/
theorem thermalEntropyFull_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    (d : ι → Mesh) (F : Barrier) (L : Finset ModeIndex) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀)
    (hδ : Tendsto (fun n => (d n).δ) l (𝓝 0))
    (hrate : Tendsto (fun n => (d n).rate) l (𝓝 (4 * Real.pi)))
    (hspeed : Tendsto (fun n => (d n).v) l (𝓝 1)) :
    TendstoUniformlyOn (fun n => thermalFrequencyFull (d n) F L (fun _ => boson))
      (thermalFrequencyContinuum F L (fun _ => boson)) l (Icc x₀ x₁) :=
  thermalFrequencyFull_tendstoUniformlyOn d F L (Or.inr rfl) hx₀ hδ hrate hspeed

theorem thermalFrequencyFull_drift (d : Mesh) (F : Barrier) (x : ℝ) :
    thermalFrequencyFull d F d.list (· * ·) x = drift d F x := rfl

theorem thermalFrequencyFull_production (d : Mesh) (F : Barrier) (x : ℝ) :
    thermalFrequencyFull d F d.list (fun _ => boson) x = production d F x := rfl

/-- The full matched power integral has the exact inverse-square mass factor. -/
theorem thermalDriftFull_change_variables (F : Barrier) (L : Finset ModeIndex)
    {x : ℝ} (hx : 0 < x) :
    thermalFrequencyContinuum F L (· * ·) x =
      (∫ z in Ioi 0, ∑ i ∈ L, z * occupation F i z) / (2 * Real.pi * x ^ 2) := by
  let g (z : ℝ) := ∑ i ∈ L, z * occupation F i z
  have he (k : ℝ) : (∑ i ∈ L, k * occupation F i (x * k)) = x⁻¹ * g (x * k) := by
    simp only [g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
  change (∫ k in Ioi 0, ∑ i ∈ L, k * occupation F i (x * k)) / _ = _
  simp_rw [he]
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hx, mul_zero, smul_eq_mul]
  simp only [g, div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

/-- The full matched entropy integral has the exact inverse mass factor. -/
theorem thermalEntropyFull_change_variables (F : Barrier) (L : Finset ModeIndex)
    {x : ℝ} (hx : 0 < x) :
    thermalFrequencyContinuum F L (fun _ => boson) x =
      (∫ z in Ioi 0, ∑ i ∈ L, boson (occupation F i z)) / (2 * Real.pi * x) := by
  let g (z : ℝ) := ∑ i ∈ L, boson (occupation F i z)
  change (∫ k in Ioi 0, g (x * k)) / (2 * Real.pi) = (∫ z in Ioi 0, g z) / _
  rw [integral_comp_mul_left_Ioi g 0 hx, mul_zero, smul_eq_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end QG.Scalar.Records
