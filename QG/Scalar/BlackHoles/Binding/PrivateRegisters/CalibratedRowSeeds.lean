import QG.Canonical.BlackHoles.BindingRanges

/-! Explicit residual momentum and scalar spin tuples at the calibrated
fourth-power row scales. -/

noncomputable section
open Filter
open scoped Classical BigOperators Topology
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale)

namespace QG.Scalar.Binding.CalibratedRowSeeds

variable {r : Radius} (p : Body.Calibration r) (c : Constants)

private def hardPairs (hard : Bool) : ℕ := if hard then 4 else 0

/-- The residual contains twice the number of antipodal pairs. -/
def seedSize (m : ℕ) (hard : Bool) : ℕ := (m ^ 8 + hardPairs hard) * 2

private abbrev PairIndex (m : ℕ) (hard : Bool) := Fin (m ^ 8) ⊕ Fin (hardPairs hard)

private def seedIndex (m : ℕ) (hard : Bool) :
    PairIndex m hard × Fin 2 ≃ Fin (seedSize m hard) :=
  (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private theorem kappa_pos (hard : Bool) : 0 < Body.kappa p hard := by
  have hχ : 0 < p.χ := zero_lt_one.trans_le p.volume.1.1
  have hκ := p.price.1
  cases hard <;> simp only [Body.kappa, Bool.false_eq_true, ↓reduceIte, mul_one] <;> positivity

private def fillingCoefficient (hard : Bool) : ℝ :=
  (Body.kappa p hard) ^ (-8 / 3 : ℝ) / 2

private theorem fillingCoefficient_pos (hard : Bool) : 0 < fillingCoefficient p hard :=
  half_pos (Real.rpow_pos_of_pos (kappa_pos p hard) _)

/-- The common frequency of every filling leg. -/
def fillingFrequency (a : ℝ) (hard : Bool) : ℝ :=
  fillingCoefficient p hard * a ^ (-1 / 3 : ℝ)

private def pairFrequency (m : ℕ) (hard : Bool) : PairIndex m hard → ℝ
  | .inl _ => fillingFrequency p (scale m) hard
  | .inr _ => scale m / 8

private def unitAxis : Space3 := PiLp.single 2 (0 : Fin 3) (1 : ℝ)

private theorem norm_unitAxis : ‖unitAxis‖ = 1 := by
  simp [unitAxis, PiLp.norm_single]

private def leg (h : ℝ) (i : Fin 2) : Space3 :=
  if i = 0 then (h / c.length) • unitAxis else -((h / c.length) • unitAxis)

private theorem leg_frequency {h : ℝ} (hh : 0 ≤ h) (i : Fin 2) :
    frequency c (leg c h i) = h := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have he : ‖(h / c.length) • unitAxis‖ = h / c.length := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hh hc.le), norm_unitAxis, mul_one]
  have hn : ‖leg c h i‖ = h / c.length := by
    by_cases hi : i = 0 <;> simp [leg, hi, he]
  rw [frequency, hn, mul_div_cancel₀ _ hc.ne']

/-- Opposite momenta in each pair, with the canonical physical frequency. -/
def seedMomenta (m : ℕ) (hard : Bool) : Shell (seedSize m hard) :=
  fun j =>
    let i := (seedIndex m hard).symm j
    leg c (pairFrequency p m hard i.1) i.2

/-- Every residual leg has scalar spin. -/
def seedSpins (m : ℕ) (hard : Bool) : Spins (seedSize m hard) := fun _ => sc

private theorem frequency_onPair {m : ℕ} (hm : 0 < scale m) {hard : Bool}
    (i : PairIndex m hard × Fin 2) :
    frequency c (seedMomenta p c m hard (seedIndex m hard i)) =
      pairFrequency p m hard i.1 := by
  have hh : 0 ≤ pairFrequency p m hard i.1 := by
    cases i.1 with
    | inl j => exact mul_nonneg (fillingCoefficient_pos p hard).le (Real.rpow_nonneg hm.le _)
    | inr j => exact div_nonneg hm.le (by norm_num)
  simpa only [seedMomenta, Equiv.symm_apply_apply] using leg_frequency c hh i.2

/-- Each antipodal pair cancels, so the residual total momentum vanishes exactly. -/
theorem seedMomentum_sum (m : ℕ) (hard : Bool) :
    ∑ j, seedMomenta p c m hard j = 0 := by
  rw [← (seedIndex m hard).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  simp [seedMomenta, leg, Fin.sum_univ_two]

private theorem seed_bandSum {m : ℕ} (hm : 0 < scale m) (hard : Bool) (I : Set ℝ) :
    Body.bandSum c (seedMomenta p c m hard) I =
      (m : ℝ) ^ 8 * (if fillingFrequency p (scale m) hard ∈ I
        then 2 * fillingFrequency p (scale m) hard else 0) +
      (hardPairs hard : ℝ) * (if scale m / 8 ∈ I then 2 * (scale m / 8) else 0) := by
  unfold Body.bandSum
  rw [← (seedIndex m hard).sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
  by_cases hf : fillingFrequency p (scale m) hard ∈ I <;>
    by_cases hh : scale m / 8 ∈ I <;>
    simp [frequency_onPair p c hm, pairFrequency, hf, hh, nsmul_eq_mul]

private theorem seed_num {m : ℕ} (hm : 0 < scale m) (hard : Bool) (I : Set ℝ) :
    Body.num c (seedMomenta p c m hard) I =
      m ^ 8 * (if fillingFrequency p (scale m) hard ∈ I then 2 else 0) +
      hardPairs hard * (if scale m / 8 ∈ I then 2 else 0) := by
  rw [Body.num, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← (seedIndex m hard).sum_comp, Fintype.sum_prod_type, Fintype.sum_sum_type]
  by_cases hf : fillingFrequency p (scale m) hard ∈ I <;>
    by_cases hh : scale m / 8 ∈ I <;>
    simp [frequency_onPair p c hm, pairFrequency, hf, hh]

private theorem filling_interior {a : ℝ} (ha : 0 < a) (hard : Bool)
    (hl : (fillingCoefficient p hard)⁻¹ < a ^ (1 / 15 : ℝ))
    (hu : fillingCoefficient p hard < a ^ (1 / 12 : ℝ)) :
    fillingFrequency p a hard ∈ Set.Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) := by
  have hmul (s : ℝ) : a ^ s * a ^ (1 / 3 : ℝ) = a ^ (s + 1 / 3) :=
    (Real.rpow_add ha _ _).symm
  have he : fillingFrequency p a hard * a ^ (1 / 3 : ℝ) = fillingCoefficient p hard := by
    rw [fillingFrequency, mul_assoc, hmul, show (-1 / 3 + 1 / 3 : ℝ) = 0 by norm_num,
      Real.rpow_zero, mul_one]
  refine ⟨(mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos ha (1 / 3 : ℝ))).mp ?_,
    (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos ha (1 / 3 : ℝ))).mp ?_⟩
  · rw [hmul, he, show (-2 / 5 + 1 / 3 : ℝ) = -(1 / 15) by norm_num, Real.rpow_neg ha.le]
    exact (inv_lt_comm₀ (Real.rpow_pos_of_pos ha _) (fillingCoefficient_pos p hard)).mpr hl
  · rwa [hmul, he, show (-1 / 4 + 1 / 3 : ℝ) = 1 / 12 by norm_num]

private theorem secondMarker_upper {a h : ℝ} (hh : Body.secondMarker a h) :
    h ≤ (31 / 30) * a ^ (-3 / 5 : ℝ) := by
  rw [Body.secondMarker] at hh
  linarith only [(abs_le.mp hh).2]

private theorem secondMarker_margin {a : ℝ} (ha : 0 < a)
    (hlarge : (31 / 30 : ℝ) < a ^ (1 / 5 : ℝ)) :
    (31 / 30) * a ^ (-3 / 5 : ℝ) < a ^ (-2 / 5 : ℝ) := by
  have hc := mul_lt_mul_of_pos_right hlarge (Real.rpow_pos_of_pos ha (-3 / 5 : ℝ))
  rwa [← Real.rpow_add ha, show (1 / 5 + -3 / 5 : ℝ) = -2 / 5 by norm_num] at hc

private theorem seedSize_lt {m : ℕ} (hm : 2 ≤ m) (hard : Bool) :
    (seedSize m hard : ℝ) + 3 < (scale m) ^ 5 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h8 : 1 ≤ (m : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  have h12 : (16 : ℝ) ≤ (m : ℝ) ^ 12 :=
    (by norm_num : (16 : ℝ) ≤ 2 ^ 12).trans (pow_le_pow_left₀ (by norm_num) hm' 12)
  have hn : (hardPairs hard : ℝ) ≤ 4 := by cases hard <;> norm_num [hardPairs]
  rw [seedSize, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, scale, ← pow_mul]
  change ((m : ℝ) ^ 8 + hardPairs hard) * 2 + 3 < (m : ℝ) ^ 20
  calc
    _ ≤ 13 * (m : ℝ) ^ 8 := by linarith only [h8, hn]
    _ < 16 * (m : ℝ) ^ 8 := mul_lt_mul_of_pos_right (by norm_num) (by linarith)
    _ ≤ _ := by
      rw [show (20 : ℕ) = 12 + 8 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_right h12 (by positivity)

private theorem filling_charge {m : ℕ} (hm : 0 < scale m) (hard : Bool) :
    Body.charge p hard
      (scale m * ((m : ℝ) ^ 8 * (2 * fillingFrequency p (scale m) hard))) = scale m := by
  let a := scale m
  let k := Body.kappa p hard
  have hk : 0 < k := kappa_pos p hard
  have h8 : (m : ℝ) ^ 8 = a ^ 2 := by simp [a, scale, ← pow_mul]
  have he : a * ((m : ℝ) ^ 8 * (2 * fillingFrequency p a hard)) =
      k ^ (-8 / 3 : ℝ) * a ^ (8 / 3 : ℝ) := by
    rw [h8, fillingFrequency, fillingCoefficient]
    change a * (a ^ (2 : ℕ) * (2 * (k ^ (-8 / 3 : ℝ) / 2 * a ^ (-1 / 3 : ℝ)))) = _
    calc
      _ = k ^ (-8 / 3 : ℝ) * (a ^ (3 : ℕ) * a ^ (-1 / 3 : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast a 3, ← Real.rpow_add (x := a) hm,
          show (↑(3 : ℕ) + -1 / 3 : ℝ) = 8 / 3 by norm_num]
  change k * (a * ((m : ℝ) ^ 8 * (2 * fillingFrequency p a hard))) ^ (3 / 8 : ℝ) = a
  rw [he, Real.mul_rpow (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hm.le _),
    ← Real.rpow_mul hk.le, ← Real.rpow_mul hm.le,
    show (-8 / 3 * (3 / 8) : ℝ) = -1 by norm_num,
    show (8 / 3 * (3 / 8) : ℝ) = 1 by norm_num, Real.rpow_neg_one, Real.rpow_one,
    ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

/-- Exact canonical reads and strict support margins for the residual seed. -/
structure Reads (m : ℕ) (hard : Bool) : Prop where
  size : (seedSize m hard : ℝ) + 3 < (scale m) ^ 5
  momentum : ∑ i, seedMomenta p c m hard i = 0
  support : ∀ i, let h := frequency c (seedMomenta p c m hard i)
    (h ∈ Set.Ioo ((scale m) ^ (-2 / 5 : ℝ)) ((scale m) ^ (-1 / 4 : ℝ)) ∧ h < scale m / 25) ∨
      (hard ∧ h ∈ Body.hardBand (scale m) ∧ (scale m) ^ (-1 / 4 : ℝ) < h)
  aboveLow : ∀ i, (scale m) ^ (-3 / 4 : ℝ) < frequency c (seedMomenta p c m hard i)
  aboveSecond : ∀ i, (31 / 30) * (scale m) ^ (-3 / 5 : ℝ) <
    frequency c (seedMomenta p c m hard i)
  low : Body.bandSum c (seedMomenta p c m hard) (Body.low (scale m)) = 0
  second : Body.num c (seedMomenta p c m hard) {h | Body.secondMarker (scale m) h} = 0
  hardCount : Body.num c (seedMomenta p c m hard) (Body.hardBand (scale m)) =
    if hard then 8 else 0
  hardSum : Body.bandSum c (seedMomenta p c m hard) (Body.hardBand (scale m)) =
    if hard then scale m else 0
  price : Body.price p c (scale m) hard (seedMomenta p c m hard) = scale m
  row : ∀ copy : Bool, (copy → hard) →
    Body.row p c (scale m) copy hard 0 (seedMomenta p c m hard) (seedSpins m hard)

private theorem reads {m : ℕ} (hm : 2 ≤ m) (hard : Bool) (hlarge : 25 < scale m)
    (hlo : (fillingCoefficient p hard)⁻¹ < (scale m) ^ (1 / 15 : ℝ))
    (hhi : fillingCoefficient p hard < (scale m) ^ (1 / 12 : ℝ))
    (hsec : (31 / 30 : ℝ) < (scale m) ^ (1 / 5 : ℝ)) : Reads p c m hard := by
  let a := scale m
  let f := fillingFrequency p a hard
  let k := seedMomenta p c m hard
  have h1 : 1 < a := by linarith
  have ha : 0 < a := zero_lt_one.trans h1
  have hf : f ∈ Set.Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) :=
    filling_interior p ha hard hlo hhi
  have hh : a / 8 ∈ Body.hardBand a := by
    change a / 25 < a / 8 ∧ a / 8 < a / 3
    constructor <;> linarith
  have hlower : a ^ (-3 / 4 : ℝ) < a ^ (-2 / 5 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  have hupper : a ^ (-1 / 4 : ℝ) < a / 25 :=
    (Real.rpow_le_one_of_one_le_of_nonpos h1.le (by norm_num)).trans_lt
      (by linarith)
  have hfillBelowHard : f < a / 25 := hf.2.trans hupper
  have hhardAboveFilling : a ^ (-1 / 4 : ℝ) < a / 8 := hupper.trans hh.1
  have hseedOrder : f < a / 8 := hf.2.trans hhardAboveFilling
  have hlowf : f ∉ Body.low a := fun h => h.2.not_gt (hlower.trans hf.1)
  have hlowh : a / 8 ∉ Body.low a := fun h => h.2.not_gt (hlower.trans (hf.1.trans hseedOrder))
  have hfillf : f ∈ Body.filling a := ⟨hf.1.le, hf.2.le⟩
  have hfillh : a / 8 ∉ Body.filling a := fun h => h.2.not_gt hhardAboveFilling
  have hhardf : f ∉ Body.hardBand a := fun h => (h.1.trans hfillBelowHard).false
  have hsecondGap := secondMarker_margin ha hsec
  have hsecf : f ∉ {h | Body.secondMarker a h} :=
    fun h => ((secondMarker_upper h).trans_lt (hsecondGap.trans hf.1)).false
  have hsech : a / 8 ∉ {h | Body.secondMarker a h} :=
    fun h => ((secondMarker_upper h).trans_lt (hsecondGap.trans (hf.1.trans hseedOrder))).false
  have hsize := seedSize_lt hm hard
  have hsum : ∑ j, k j = 0 := seedMomentum_sum p c m hard
  have sumAt (I : Set ℝ) : Body.bandSum c k I =
      (m : ℝ) ^ 8 * (if f ∈ I then 2 * f else 0) +
      (hardPairs hard : ℝ) * (if a / 8 ∈ I then 2 * (a / 8) else 0) :=
    seed_bandSum p c ha hard I
  have countAt (I : Set ℝ) : Body.num c k I =
      m ^ 8 * (if f ∈ I then 2 else 0) +
      hardPairs hard * (if a / 8 ∈ I then 2 else 0) :=
    seed_num p c ha hard I
  have hlow : Body.bandSum c k (Body.low a) = 0 := by
    simp only [sumAt, ite_eq_right hlowf, ite_eq_right hlowh, mul_zero, add_zero]
  have hfill : Body.bandSum c k (Body.filling a) = (m : ℝ) ^ 8 * (2 * f) := by
    simp only [sumAt, ite_eq_left hfillf, ite_eq_right hfillh, mul_zero, add_zero]
  have hhardCount : Body.num c k (Body.hardBand a) = if hard then 8 else 0 := by
    rw [countAt, ite_eq_right hhardf, ite_eq_left hh, mul_zero, zero_add]
    cases hard <;> norm_num [hardPairs]
  have hhardSum : Body.bandSum c k (Body.hardBand a) = if hard then a else 0 := by
    rw [sumAt, ite_eq_right hhardf, ite_eq_left hh, mul_zero, zero_add]
    cases hard with
    | false => simp [hardPairs]
    | true =>
      change 4 * (2 * (a / 8)) = a
      ring
  have hsecond : Body.num c k {h | Body.secondMarker a h} = 0 := by
    simp only [countAt, ite_eq_right hsecf, ite_eq_right hsech, mul_zero, add_zero]
  have hprice : Body.price p c a hard k = a := by
    unfold Body.price
    rw [hlow, hfill]
    have he : Body.charge p hard (a * ((m : ℝ) ^ 8 * (2 * f))) = a :=
      filling_charge p ha hard
    cases hard <;> simpa only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] using he
  have hsupport (j : Fin (seedSize m hard)) : let h := frequency c (k j)
      (h ∈ Set.Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) ∧ h < a / 25) ∨
        (hard ∧ h ∈ Body.hardBand a ∧ a ^ (-1 / 4 : ℝ) < h) := by
    obtain ⟨⟨i, z⟩, rfl⟩ := (seedIndex m hard).surjective j
    change _ ∨ _
    rw [frequency_onPair p c ha]
    cases i with
    | inl i => exact Or.inl ⟨hf, hfillBelowHard⟩
    | inr i =>
      have hhard : hard := by
        cases hard with
        | true => trivial
        | false => exact Fin.elim0 i
      exact Or.inr ⟨hhard, hh, hhardAboveFilling⟩
  have habove (i : Fin (seedSize m hard)) : a ^ (-2 / 5 : ℝ) < frequency c (k i) := by
    rcases hsupport i with ⟨hs, _⟩ | ⟨_, hs, _⟩
    · exact hs.1
    · exact hf.1.trans (hfillBelowHard.trans hs.1)
  refine ⟨hsize, hsum, hsupport, fun i => hlower.trans (habove i),
    fun i => hsecondGap.trans (habove i), hlow, hsecond, hhardCount, hhardSum, hprice, ?_⟩
  intro copy hadmissible
  change Body.row p c a copy hard 0 k _
  unfold Body.row
  simp only [hlow, hsecond, hhardCount, hhardSum, hprice, hsum, smul_zero, add_zero,
    norm_zero, ite_self, sub_zero, sub_self, abs_zero, true_or]
  refine ⟨Real.rpow_nonneg ha.le _, hsize.le, ?_, by positivity, ?_, ?_⟩
  · cases copy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
  · intro j
    rcases hsupport j with ⟨hj, _⟩ | ⟨_, hj, _⟩
    · exact Or.inr (Or.inl ⟨hj.1.le, hj.2.le⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl hj⟩)
  · cases hard with
    | false =>
      have hc : ¬copy := fun h => by simpa using hadmissible h
      simpa only [Bool.false_eq_true, ↓reduceIte, true_and] using
        (show ¬copy ∧ 0 ≤ a ^ (17 / 16 : ℝ) from ⟨hc, Real.rpow_nonneg ha.le _⟩)
    | true =>
      simp only [↓reduceIte, true_or, true_and, sub_self, abs_zero]
      exact ⟨by cases copy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity, Real.rpow_nonneg ha.le _⟩

/-- At every sufficiently large fourth-power scale the static seed and both
copies of the hard seed satisfy the canonical residual row tests. -/
theorem eventually_reads : ∀ᶠ m : ℕ in atTop, ∀ hard : Bool, Reads p c m hard := by
  have hs : Tendsto scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  have hb (s : ℝ) (hs' : 0 < s) (z : ℝ) :
      ∀ᶠ m in atTop, z < (scale m) ^ s :=
    ((tendsto_rpow_atTop hs').comp hs).eventually_gt_atTop z
  filter_upwards [eventually_ge_atTop (2 : ℕ), hs.eventually_gt_atTop (25 : ℝ),
    hb (1 / 15) (by norm_num) (fillingCoefficient p false)⁻¹,
    hb (1 / 12) (by norm_num) (fillingCoefficient p false),
    hb (1 / 15) (by norm_num) (fillingCoefficient p true)⁻¹,
    hb (1 / 12) (by norm_num) (fillingCoefficient p true),
    hb (1 / 5) (by norm_num) (31 / 30)] with m hm ha hlf huf hlt hut hsec hard
  cases hard
  · exact reads p c hm false ha hlf huf hsec
  · exact reads p c hm true ha hlt hut hsec

end QG.Scalar.Binding.CalibratedRowSeeds
