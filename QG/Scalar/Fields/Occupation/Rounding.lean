import QG.ScalarModel.BlackHoles.SharpGuard
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.Floor

/-! Bounds and measurability for the common rounding and active-energy diagonal. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Fields
open ScalarModel BH

private theorem rounded_small {h : ℝ} (hh : 0 < h) (hlt : h < 1) :
    (64 / 65 : ℝ) ^ 16 * h ≤ rounded h ∧ rounded h ≤ h ∧
      h - rounded h ≤ h ^ (17 / 16 : ℝ) / 4 := by
  let t := h ^ (1 / 16 : ℝ)
  let d := 1 + (⌊64 / t⌋₊ : ℝ)
  let q := 64 / d
  have ht : 0 < t := Real.rpow_pos_of_pos hh _
  have ht1 : t ≤ 1 := Real.rpow_le_one hh.le hlt.le (by norm_num)
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : 0 < q := div_pos (by norm_num) hd
  have hlo : 64 / t < d := by
    simpa [d, add_comm] using (Nat.lt_floor_add_one (64 / t))
  have hhi : d ≤ 64 / t + 1 := by
    dsimp [d]
    linarith [Nat.floor_le (show 0 ≤ 64 / t by positivity)]
  have hdt : 64 < d * t := (div_lt_iff₀ ht).mp hlo
  have hdt' : d * t ≤ 64 + t := by
    calc
      d * t ≤ (64 / t + 1) * t := mul_le_mul_of_nonneg_right hhi ht.le
      _ = 64 + t := by field_simp
  have hqt : q ≤ t := (div_le_iff₀ hd).mpr (by linarith)
  have hqlo : (64 / 65 : ℝ) * t ≤ q := by
    apply (le_div_iff₀ hd).mpr
    calc
      (64 / 65 : ℝ) * t * d = (64 / 65) * (d * t) := by ring
      _ ≤ (64 / 65) * 65 := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ = 64 := by norm_num
  have hgap : t - q ≤ t ^ 2 / 64 := by
    have htd : t ≤ t ^ 2 / 64 * d := by
      have hmul := mul_le_mul_of_nonneg_right hdt.le ht.le
      calc
        t = (64 * t) / 64 := by ring
        _ ≤ ((d * t) * t) / 64 := div_le_div_of_nonneg_right hmul (by norm_num)
        _ = _ := by ring
    have hs : (t - q) * d = t * d - 64 := by
      dsimp [q]
      rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    apply (le_of_mul_le_mul_right _ hd)
    rw [hs]
    linarith
  have hpow : t ^ 16 = h := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hh.le (1 / 16 : ℝ) 16]
    norm_num
  have hpow17 : t ^ 17 = h ^ (17 / 16 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast hh.le (1 / 16 : ℝ) 17]
    congr 1
    norm_num
  have hround : rounded h = q ^ 16 := by
    rw [rounded, ite_eq_left ⟨hh, hlt⟩]
    have he : (-1 / 16 : ℝ) = -(1 / 16 : ℝ) := by ring
    rw [he, Real.rpow_neg hh.le]
    simp only [q, d, t, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hround, ← hpow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hqlo _
  · rw [hround, ← hpow]
    exact pow_le_pow_left₀ hq.le hqt _
  · have hdiff := abs_pow_sub_pow_le (a := t) (b := q) (n := 16)
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq.le hqt _)),
      abs_of_nonneg (sub_nonneg.mpr hqt), abs_of_pos ht, abs_of_pos hq, max_eq_left hqt] at hdiff
    calc
      h - rounded h = t ^ 16 - q ^ 16 := by rw [hround, hpow]
      _ ≤ (t - q) * 16 * t ^ 15 := by simpa using hdiff
      _ ≤ (t ^ 2 / 64) * 16 * t ^ 15 := by gcongr
      _ = h ^ (17 / 16 : ℝ) / 4 := by rw [← hpow17]; ring

theorem rounded_bounds {h : ℝ} (hh : 0 ≤ h) :
    (64 / 65 : ℝ) ^ 16 * h ≤ rounded h ∧ rounded h ≤ h ∧
      h - rounded h ≤ h ^ (17 / 16 : ℝ) / 4 := by
  by_cases hs : 0 < h ∧ h < 1
  · exact rounded_small hs.1 hs.2
  rw [rounded, ite_eq_right hs, sub_self]
  exact ⟨mul_le_of_le_one_left hh (by norm_num), le_rfl,
    div_nonneg (Real.rpow_nonneg hh _) (by norm_num)⟩

theorem rounded_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ rounded h :=
  (mul_nonneg (by positivity) hh).trans (rounded_bounds hh).1

private theorem frequency_nonneg (c : Constants) (k : Space3) : 0 ≤ frequency c k := by
  unfold frequency Constants.length
  positivity

private theorem ratio_bounds {a h : ℝ} (ha : 0 ≤ a) (hah : a ≤ h) :
    a ^ 2 / (1 + a) ≤ h ^ 2 / (1 + h) ∧
      h ^ 2 / (1 + h) - a ^ 2 / (1 + a) ≤ 2 * h * (h - a) := by
  have hh := ha.trans hah
  have hdena : 0 < 1 + a := by positivity
  have hdenh : 0 < 1 + h := by positivity
  have hs := pow_le_pow_left₀ ha hah 2
  constructor
  · apply (div_le_div_iff₀ hdena hdenh).mpr
    have hc : a ^ 2 * h ≤ h ^ 2 * a := by
      calc
        a ^ 2 * h = (a * h) * a := by ring
        _ ≤ (a * h) * h := mul_le_mul_of_nonneg_left hah (mul_nonneg ha hh)
        _ = h ^ 2 * a := by ring
    linarith
  · calc
      _ ≤ h ^ 2 / (1 + a) - a ^ 2 / (1 + a) :=
        sub_le_sub_right (div_le_div_of_nonneg_left (sq_nonneg h) hdena (by linarith)) _
      _ = (h ^ 2 - a ^ 2) / (1 + a) := (sub_div ..).symm
      _ ≤ h ^ 2 - a ^ 2 := div_le_self (sub_nonneg.mpr hs) (by linarith)
      _ ≤ 2 * h * (h - a) := by nlinarith [sq_nonneg (h - a)]

theorem rounded_ratio_bounds {h : ℝ} (hh : 0 ≤ h) :
    (64 / 65 : ℝ) ^ 32 * (h ^ 2 / (1 + h)) ≤ rounded h ^ 2 / (1 + rounded h) ∧
      rounded h ^ 2 / (1 + rounded h) ≤ h ^ 2 / (1 + h) ∧
      h ^ 2 / (1 + h) - rounded h ^ 2 / (1 + rounded h) ≤
        2 * h * (h ^ (17 / 16 : ℝ) / 4) := by
  have ha := rounded_nonneg hh
  obtain ⟨hlo, hhi, herr⟩ := rounded_bounds hh
  obtain ⟨hmono, hratio⟩ := ratio_bounds ha hhi
  refine ⟨?_, hmono, hratio.trans (mul_le_mul_of_nonneg_left herr (by positivity))⟩
  calc
    _ = (((64 / 65 : ℝ) ^ 16 * h) ^ 2) / (1 + h) := by ring
    _ ≤ rounded h ^ 2 / (1 + h) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlo 2) (by positivity)
    _ ≤ rounded h ^ 2 / (1 + rounded h) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem guardA_bounds (c : Constants) {n : ℕ} (k : Shell n) :
    (64 / 65 : ℝ) ^ 16 * sumEnergy c k id ≤ Guard.A c k ∧
      Guard.A c k ≤ sumEnergy c k id ∧
      sumEnergy c k id - Guard.A c k ≤ sumEnergy c k (fun h => h ^ (17 / 16 : ℝ) / 4) := by
  unfold Guard.A sumEnergy
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (rounded_bounds (frequency_nonneg c (k i))).1
  · exact Finset.sum_le_sum fun i _ => (rounded_bounds (frequency_nonneg c (k i))).2.1
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => (rounded_bounds (frequency_nonneg c (k i))).2.2

theorem guardB_bounds (c : Constants) {n : ℕ} (k : Shell n) :
    (64 / 65 : ℝ) ^ 32 * sumEnergy c k (fun h => h ^ 2 / (1 + h)) ≤ Guard.B c k ∧
      Guard.B c k ≤ sumEnergy c k (fun h => h ^ 2 / (1 + h)) ∧
      sumEnergy c k (fun h => h ^ 2 / (1 + h)) - Guard.B c k ≤
        sumEnergy c k (fun h => 2 * h * (h ^ (17 / 16 : ℝ) / 4)) := by
  unfold Guard.B sumEnergy
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (rounded_ratio_bounds (frequency_nonneg c (k i))).1
  · exact Finset.sum_le_sum fun i _ => (rounded_ratio_bounds (frequency_nonneg c (k i))).2.1
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => (rounded_ratio_bounds (frequency_nonneg c (k i))).2.2

private theorem rounded_gap_le {h : ℝ} (hh : 0 ≤ h) :
    h - rounded h ≤
      2 * (rounded h ^ (15 / 16 : ℝ) * (rounded h ^ 2 / (1 + rounded h)) ^ (1 / 16 : ℝ)) := by
  let a := rounded h
  have ha : 0 ≤ a := rounded_nonneg hh
  have hb : 0 ≤ a ^ 2 / (1 + a) := by positivity
  by_cases hs : 0 < h ∧ h < 1
  · obtain ⟨hlo, hhi, herr⟩ := rounded_bounds hh
    have hh2 : h ≤ 2 * a := by
      calc
        h = 2 * ((1 / 2 : ℝ) * h) := by ring
        _ ≤ 2 * a := by
          gcongr
          exact (mul_le_mul_of_nonneg_right (by norm_num) hh).trans hlo
    have hroot : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 16 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one 2)
    have hhroot : h ^ (1 / 16 : ℝ) ≤ 2 * a ^ (1 / 16 : ℝ) := by
      calc
        _ ≤ (2 * a) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow hh hh2 (by norm_num)
        _ = 2 ^ (1 / 16 : ℝ) * a ^ (1 / 16 : ℝ) := Real.mul_rpow (by norm_num) ha
        _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg ha _)
    have hsquare : a ^ 2 ≤ 2 * (a ^ 2 / (1 + a)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + a)]
      calc
        a ^ 2 * (1 + a) ≤ a ^ 2 * 2 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = _ := by ring
    have hsqroot : (a ^ 2) ^ (1 / 16 : ℝ) ≤ 2 * (a ^ 2 / (1 + a)) ^ (1 / 16 : ℝ) := by
      calc
        _ ≤ (2 * (a ^ 2 / (1 + a))) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (sq_nonneg _) hsquare (by norm_num)
        _ = 2 ^ (1 / 16 : ℝ) * (a ^ 2 / (1 + a)) ^ (1 / 16 : ℝ) :=
          Real.mul_rpow (by norm_num) hb
        _ ≤ _ := mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hb _)
    calc
      h - a ≤ h ^ (17 / 16 : ℝ) / 4 := herr
      _ = (h * h ^ (1 / 16 : ℝ)) / 4 := by
        rw [show (17 / 16 : ℝ) = 1 + 1 / 16 by norm_num, Real.rpow_add hs.1, Real.rpow_one]
      _ ≤ (2 * a * (2 * a ^ (1 / 16 : ℝ))) / 4 := by gcongr
      _ = a ^ (17 / 16 : ℝ) := by
        rw [show (17 / 16 : ℝ) = 1 + 1 / 16 by norm_num, Real.rpow_add_of_nonneg ha
          (by norm_num) (by norm_num), Real.rpow_one]
        ring
      _ = a ^ (15 / 16 : ℝ) * (a ^ 2) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_natCast_mul ha 2 (1 / 16 : ℝ),
          ← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num)]
        congr 1
        norm_num
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left hsqroot (Real.rpow_nonneg ha _)
  · have heq : a = h := by simp only [a, rounded, ite_eq_right hs]
    change h - a ≤ _
    rw [show h - a = 0 by rw [heq, sub_self]]
    exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))

/-- The rounding gap is controlled by the two rounded sums uniformly in the sector size. -/
theorem guard_rounding_gap (c : Constants) {n : ℕ} (k : Shell n) :
    0 ≤ sumEnergy c k id - Guard.A c k ∧
      sumEnergy c k id - Guard.A c k ≤
        2 * (Guard.A c k ^ (15 / 16 : ℝ) * Guard.B c k ^ (1 / 16 : ℝ)) := by
  refine ⟨sub_nonneg.mpr (guardA_bounds c k).2.1, ?_⟩
  let e := fun i : Fin n => rounded (frequency c (k i))
  let b := fun i : Fin n => e i ^ 2 / (1 + e i)
  have he (i) : 0 ≤ e i := rounded_nonneg (frequency_nonneg c (k i))
  have hb (i) : 0 ≤ b i := div_nonneg (sq_nonneg _) (by linarith [he i])
  have hpq : Real.HolderConjugate (16 / 15 : ℝ) 16 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i => e i ^ (15 / 16 : ℝ)) (g := fun i => b i ^ (1 / 16 : ℝ)) hpq
    (fun i _ => Real.rpow_nonneg (he i) _) (fun i _ => Real.rpow_nonneg (hb i) _)
  simp only [← Real.rpow_mul (he _), ← Real.rpow_mul (hb _)] at hholder
  norm_num at hholder
  change _ ≤ 2 * ((∑ i, e i) ^ (15 / 16 : ℝ) * (∑ i, b i) ^ (1 / 16 : ℝ))
  change (∑ i, frequency c (k i)) - (∑ i, e i) ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, 2 * (e i ^ (15 / 16 : ℝ) * b i ^ (1 / 16 : ℝ)) :=
      Finset.sum_le_sum fun i _ => rounded_gap_le (frequency_nonneg c (k i))
    _ = 2 * (∑ i, e i ^ (15 / 16 : ℝ) * b i ^ (1 / 16 : ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hholder (by norm_num)

theorem guard_rounding_gap_of_ratio (c : Constants) {n : ℕ}
    {k : Shell n} (hsharp : 1 + Guard.B c k ≤ Guard.A c k ^ (3 / 4 : ℝ)) :
    sumEnergy c k id - Guard.A c k ≤ 2 * Guard.A c k ^ (63 / 64 : ℝ) := by
  have ha : 0 ≤ Guard.A c k := by
    unfold Guard.A sumEnergy
    exact Finset.sum_nonneg fun i _ => rounded_nonneg (frequency_nonneg c (k i))
  have hb : 0 ≤ Guard.B c k := by
    unfold Guard.B sumEnergy
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
      (by linarith [rounded_nonneg (frequency_nonneg c (k i))])
  calc
    _ ≤ 2 * (Guard.A c k ^ (15 / 16 : ℝ) * Guard.B c k ^ (1 / 16 : ℝ)) :=
      (guard_rounding_gap c k).2
    _ ≤ 2 * (Guard.A c k ^ (15 / 16 : ℝ) *
          (Guard.A c k ^ (3 / 4 : ℝ)) ^ (1 / 16 : ℝ)) := by
      gcongr
      linarith
    _ = _ := by
      rw [← Real.rpow_mul ha, ← Real.rpow_add_of_nonneg ha (by norm_num) (by norm_num)]
      congr 2
      norm_num

theorem guard_rounding_gap_of_sharp (c : Constants) (s : Schedule) {n : ℕ}
    {k : Shell n} {base J : ℝ} (hs : Guard.sharp c s base J k) :
    sumEnergy c k id - Guard.A c k ≤ 2 * Guard.A c k ^ (63 / 64 : ℝ) :=
  guard_rounding_gap_of_ratio c hs.2.1

theorem measurable_rounded : Measurable rounded := by
  have hp : Measurable fun h : ℝ => (h ^ (1 / 16 : ℝ))⁻¹ :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 16)).measurable.inv
  have hf : Measurable fun h : ℝ => (⌊64 * (h ^ (1 / 16 : ℝ))⁻¹⌋₊ : ℝ) :=
    measurable_from_nat.comp (measurable_const.mul hp).nat_floor
  have hf' : Measurable fun h : ℝ =>
      if 0 < h ∧ h < 1 then (64 / (1 + (⌊64 * (h ^ (1 / 16 : ℝ))⁻¹⌋₊ : ℝ))) ^ 16 else h :=
    ((measurable_const.div (measurable_const.add hf)).pow_const 16).ite
      ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)) measurable_id
  convert hf' using 1
  funext h
  unfold rounded
  by_cases hh : 0 < h ∧ h < 1
  · have he : (-1 / 16 : ℝ) = -(1 / 16 : ℝ) := by ring
    simp only [ite_eq_left hh, he, Real.rpow_neg hh.1.le]
  · simp only [ite_eq_right hh]

private theorem measurable_frequency (c : Constants) : Measurable (frequency c) :=
  continuous_const.mul continuous_norm |>.measurable

private theorem measurable_sumEnergy (c : Constants) {n : ℕ} {b : ℝ → ℝ}
    (hb : Measurable b) : Measurable (fun k : Shell n => sumEnergy c k b) := by
  unfold sumEnergy
  exact Finset.univ.measurable_sum fun i _ =>
    hb.comp ((measurable_frequency c).comp (measurable_pi_apply i))

theorem measurable_guardA (c : Constants) (n : ℕ) :
    Measurable (Guard.A c : Shell n → ℝ) :=
  measurable_sumEnergy c measurable_rounded

theorem measurable_guardB (c : Constants) (n : ℕ) :
    Measurable (Guard.B c : Shell n → ℝ) :=
  measurable_sumEnergy c
    ((measurable_rounded.pow_const 2).div (measurable_const.add measurable_rounded))

theorem measurable_scaledEdge (b R : ℝ) : Measurable (scaledEdge b R) := by
  unfold scaledEdge
  exact (measurable_id.div_const R).ite
    (measurableSet_le (measurable_const.mul measurable_id) measurable_const) measurable_const

theorem measurable_activeEnergy (c : Constants) (n : ℕ) (b R : ℝ) :
    Measurable (fun k : Shell n => sumEnergy c k (scaledEdge b R)) :=
  measurable_sumEnergy c (measurable_scaledEdge b R)

theorem measurable_guard_diagonals (c : Constants) (s : Schedule) (n : ℕ) :
    Measurable (fun k : Shell n => (Guard.A c k, Guard.B c k,
      fun j => sumEnergy c k (scaledEdge (s.band j) (r j)))) :=
  (measurable_guardA c n).prodMk
    ((measurable_guardB c n).prodMk
      (Measurable.of_eval fun j => measurable_activeEnergy c n (s.band j) (r j)))

private theorem measurable_guardBand (c : Constants) (j : ℕ) :
    MeasurableSet {k : Space3 | Guard.band c j k} :=
  measurableSet_Ioo.preimage
    (measurable_const.mul (measurable_rounded.comp (measurable_frequency c)))

theorem measurable_guardSquare (c : Constants) (s : Schedule) (n : ℕ) :
    Measurable (Guard.square c s : Shell n → ℝ) := by
  unfold Guard.square
  apply Measurable.tsum
  intro j
  have hc : Measurable (s.χ j) := (s.support j).1 0 |>.continuous |>.measurable
  refine ((hc.comp (measurable_guardA c n)).pow_const 2).mul
    (Finset.univ.measurable_sum fun i _ => ?_)
  have hk : Measurable fun k : Shell n => k i := measurable_pi_apply i
  exact (((measurable_rounded.comp (measurable_frequency c)).comp hk).pow_const 2).ite
    ((measurable_guardBand c j).preimage hk) measurable_const

theorem scaledEdge_bounds (b : ℝ) {R h : ℝ} (hR : 0 < R) (hh : 0 ≤ h) :
    0 ≤ scaledEdge b R h ∧ scaledEdge b R h ≤ h / R ∧
      scaledEdge b R h ≤ b ^ 2 / R ^ 2 := by
  unfold scaledEdge
  split
  · rename_i hcut
    refine ⟨div_nonneg hh hR.le, le_rfl, ?_⟩
    rw [show R ^ 2 = R * R by ring, ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ hR).mpr (by rwa [mul_comm])) hR.le
  · exact ⟨le_rfl, div_nonneg hh hR.le, by positivity⟩

theorem activeEnergy_bounds (c : Constants) {n : ℕ} (k : Shell n) (b : ℝ) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ sumEnergy c k (scaledEdge b R) ∧
      sumEnergy c k (scaledEdge b R) ≤ sumEnergy c k id / R ∧
      sumEnergy c k (scaledEdge b R) ≤ (n : ℝ) * (b ^ 2 / R ^ 2) := by
  unfold sumEnergy
  refine ⟨Finset.sum_nonneg (fun i _ => (scaledEdge_bounds b hR (frequency_nonneg c (k i))).1),
    ?_, ?_⟩
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => (scaledEdge_bounds b hR (frequency_nonneg c (k i))).2.1
  · calc
      _ ≤ ∑ _ : Fin n, b ^ 2 / R ^ 2 :=
        Finset.sum_le_sum fun i _ => (scaledEdge_bounds b hR (frequency_nonneg c (k i))).2.2
      _ = _ := by simp

/-- Adding a leg changes the diagonal by its own active energy. -/
theorem activeEnergy_cons (c : Constants) {n : ℕ} (k : Shell n) (p : Space3) (b R : ℝ) :
    sumEnergy c (Fin.cons p k) (scaledEdge b R) - sumEnergy c k (scaledEdge b R) =
      scaledEdge b R (frequency c p) := by
  unfold sumEnergy
  rw [Fin.sum_univ_succ]
  simp

/-- The active energy uses the inclusive threshold on the unrounded frequencies. -/
theorem activeEnergy_eq (c : Constants) {n : ℕ} (k : Shell n) (b R : ℝ) :
    sumEnergy c k (scaledEdge b R) =
      (∑ i ∈ Finset.univ.filter (fun i => R * frequency c (k i) ≤ b ^ 2),
          R * frequency c (k i)) / R ^ 2 := by
  by_cases hR : R = 0
  · simp [sumEnergy, scaledEdge, hR]
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold scaledEdge
  split_ifs with hi
  · field_simp
  · rfl

end QG.Scalar.Fields
