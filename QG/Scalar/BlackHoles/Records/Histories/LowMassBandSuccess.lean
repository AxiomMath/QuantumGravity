import QG.Scalar.BlackHoles.Records.Histories.LowMassHalving
import QG.Scalar.BlackHoles.Records.Histories.EnergyBalance
import QG.Scalar.BlackHoles.Barriers.RadialWaves.MonopoleComparison

/-! An octave with positive transmission gives a finite-history lower-tail
bound for first passage below half cap or into dimension one. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The one-quantum survival ratio supplies a lower bound on the probability
of a nonempty transmitted output. -/
theorem contactLaw_nonempty_ge_survival (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hjS : t.freq u ≤ s) (hD : 1 < D d R s) :
    let j := t.freq u
    let z := massLevel d R s * massLevel d R j
    Γ F (t.lineAt u).type (t.lineAt u).degree z * ((D d R (s - j) : ℝ) / D d R s) ≤
      1 - contactLaw t u s 0 := by
  let j := t.freq u
  let q := s / j
  let z := massLevel d R s * massLevel d R j
  let T := Γ F (t.lineAt u).type (t.lineAt u).degree z
  let w (n : ℕ) : ℝ := (multiplicity d R s j n : ℝ) / D d R s
  change j ≤ s at hjS
  have hj : 0 < j := (t.whole.1 (Set.mem_univ (t.index u))).2.1
  have hs : s ≠ 0 := (hj.trans_le hjS).ne'
  have he : ¬ exception t u s := fun h => hD.ne' h.2.2.2
  have hg := div_pos d.positive.2.1 hR
  have hz : 0 < z := mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)) hg)
    (mul_pos (Nat.cast_pos.mpr hj) hg)
  have hT := QG.Scalar.Barriers.transmission_bounds F (t.lineAt u).high hz
  have hq₀ : 0 ≤ 1 - T := sub_nonneg.mpr hT.2
  have hq₁ : 1 - T ≤ 1 := sub_le_self _ hT.1.le
  have hd : (D d R s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (dim_pos d R s)).ne'
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hnorm : ∑ n ∈ Finset.range (q + 1), w n = 1 := by
    simp only [w, q, ← Finset.sum_div]
    rw [multiplicity_sum d hR hj, div_self hd]
  have htail : ∑ n ∈ Finset.range q, w (n + 1) = (D d R (s - j) : ℝ) / D d R s := by
    have hsum := multiplicity_sum d hR (s := s) hj
    rw [Finset.sum_range_succ'] at hsum
    have hfirst : (multiplicity d R s j 0 : ℝ) = (D d R s : ℝ) - D d R (s - j) := by
      have hmono := dimension_mono d hR (Nat.sub_le s j)
      simp only [Driven.multiplicity, zero_mul, Nat.zero_le, ite_true, Nat.sub_zero, Nat.zero_add, one_mul,
        ite_eq_left hjS, Nat.cast_sub hmono]
    rw [hfirst] at hsum
    simp only [w, ← Finset.sum_div]
    congr 1
    linarith only [hsum]
  have hzero : contactLaw t u s 0 = ∑ n ∈ Finset.range (q + 1), w n * (1 - T) ^ n := by
    have hI : Finset.Icc 0 q = Finset.range (q + 1) := by
      ext n
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_range, Nat.lt_succ_iff]
    simp only [contactLaw, ite_eq_right hs, ite_eq_right he, j, q, w, z, T,
      show Finset.Icc 0 (s / t.freq u) = Finset.range (s / t.freq u + 1) from hI,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
  have hcomp : 1 - contactLaw t u s 0 =
      ∑ n ∈ Finset.range q, w (n + 1) * (1 - (1 - T) ^ (n + 1)) := by
    calc
      _ = (∑ n ∈ Finset.range (q + 1), w n) -
          ∑ n ∈ Finset.range (q + 1), w n * (1 - T) ^ n := by rw [hnorm, hzero]
      _ = ∑ n ∈ Finset.range (q + 1), w n * (1 - (1 - T) ^ n) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun n _ => by ring)
      _ = _ := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, sub_self, mul_zero, add_zero]
  change T * ((D d R (s - j) : ℝ) / D d R s) ≤ _
  rw [hcomp, ← htail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hpow : (1 - T) ^ (n + 1) ≤ 1 - T := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hq₀ (pow_le_one₀ hq₀ hq₁)
  calc
    _ = w (n + 1) * T := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hpow]) (hw _)

/-- A scalar monopole contact in the designated product octave succeeds
with at least this probability. -/
def lowMassOctaveSuccessFloor (d : Mesh) (a b : ℝ) : ℝ :=
  (16 * a ^ 2 / (1 + 16 * b ^ 2)) * (Real.exp (-(2 * d.rate * b)) / 2)

theorem lowMassOctaveSuccessFloor_pos_le (d : Mesh) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 < lowMassOctaveSuccessFloor d a b ∧ lowMassOctaveSuccessFloor d a b ≤ 1 := by
  have hdiv : 0 < 16 * a ^ 2 / (1 + 16 * b ^ 2) := div_pos (by positivity) (by positivity)
  have hdivle : 16 * a ^ 2 / (1 + 16 * b ^ 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by
      have h := pow_le_pow_left₀ ha.le hab 2
      linarith only [h])
  have he : Real.exp (-(2 * d.rate * b)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (by norm_num) d.positive.2.2.2.2.2.1.le) (ha.le.trans hab)))
  exact ⟨mul_pos hdiv (half_pos (Real.exp_pos _)),
    (mul_le_of_le_one_right hdiv.le (by linarith only [he])).trans hdivle⟩

theorem monopole_contactLaw_nonempty_ge_octave (hR : 0 < R) (u : t.Port)
    (hline : t.lineAt u = monopole) {s : ℕ} {a b : ℝ} (ha : 0 < a)
    (hjS : t.freq u ≤ s) (hD : 1 < D d R s)
    (haZ : a ≤ massLevel d R s * massLevel d R (t.freq u))
    (hZb : massLevel d R s * massLevel d R (t.freq u) ≤ b) :
    lowMassOctaveSuccessFloor d a b ≤ 1 - contactLaw t u s 0 := by
  let j := t.freq u
  let z := massLevel d R s * massLevel d R j
  have hz : 0 < z := ha.trans_le haZ
  have hγ : 16 * a ^ 2 / (1 + 16 * b ^ 2) ≤ Γ F (t.lineAt u).type (t.lineAt u).degree z := by
    rw [hline]
    calc
      _ ≤ 16 * a ^ 2 / (1 + 16 * z ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have h := pow_le_pow_left₀ hz.le hZb 2
        linarith only [h]
      _ ≤ 16 * z ^ 2 / (1 + 16 * z ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h := pow_le_pow_left₀ ha.le haZ 2
        linarith only [h]
      _ ≤ _ := QG.Scalar.Barriers.gamma_monopole_static F hz
  have hr : Real.exp (-(2 * d.rate * b)) / 2 ≤ (D d R (s - j) : ℝ) / D d R s := by
    refine (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by norm_num)).trans
      (dimensionRatio_survival_ge d hjS)
    have h := mul_le_mul_of_nonneg_left hZb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.positive.2.2.2.2.2.1.le)
    change -(2 * d.rate * b) ≤ -(2 * d.rate * massLevel d R s * massLevel d R j)
    nlinarith only [h]
  exact (mul_le_mul hγ hr (div_nonneg (Real.exp_nonneg _) (by norm_num)) (sq_nonneg _)).trans
    (contactLaw_nonempty_ge_survival t hR u hjS hD)

/-- One-step finite conditioning under the full path law. The factor f
has to be determined before this port. -/
private theorem octave_fullProbability_contact_expectation (hR : 0 < R) (u : t.Port)
    (f : Path t → ℝ)
    (hf : ∀ π π' : Path t, (∀ j : t.Port, j.val < u.val → π j = π' j) → f π = f π')
    (G : ℕ → Fin (s₀ + 1) → ℝ) :
    (∑ π : Path t, Driven.probability t π * (f π * G (prior t π u.val) (π u))) =
      ∑ π : Path t, Driven.probability t π *
        (f π * ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k) := by
  let left (π : Path t) := f π * G (prior t π u.val) (π u)
  let right (π : Path t) :=
    f π * ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k
  change (∑ π, Driven.probability t π * left π) = ∑ π, Driven.probability t π * right π
  rw [fullProbability_prefix_expectation t hR (Nat.succ_le_of_lt u.isLt) left (by
      intro π π' h
      have h' (j : t.Port) (hj : j.val < u.val) := h j (Nat.lt_succ_of_lt hj)
      dsimp only [left]
      rw [hf _ _ h', prior_eq_of_prefix_agrees t h', h u (Nat.lt_succ_self _)]),
    fullProbability_prefix_expectation t hR u.isLt.le right (by
      intro π π' h
      dsimp only [right]
      rw [hf _ _ h, prior_eq_of_prefix_agrees t h])]
  let L (π : Path t) := pathLaw t π (u.val + 1) * left π
  let P (π : Path t) := pathLaw t π u.val
  have hpos (m : ℕ) : 0 < continuationCount t m := by unfold continuationCount; positivity
  have hc : continuationCount t u.val = (s₀ + 1) * continuationCount t (u.val + 1) := by
    have he : t.slots * t.rounds - u.val = t.slots * t.rounds - (u.val + 1) + 1 := by
      have := u.isLt
      omega
    rw [continuationCount, continuationCount, he, pow_succ, mul_comm]
  apply (div_eq_div_iff (hpos _).ne' (hpos _).ne').mpr
  change (∑ π, L π) * continuationCount t u.val =
    (∑ π, P π * right π) * continuationCount t (u.val + 1)
  have hrec (π : Path t) : pathLaw t π (u.val + 1) =
      P π * contactLaw t u (prior t π u.val) (π u).val :=
    historyWeight_succ t (fun i s k => contactLaw t i s k.val) π u
  let shift (k : Fin (s₀ + 1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hshift (π : Path t) (k : Fin (s₀ + 1)) :
      L (shift k π) = (P π * f π) *
        (contactLaw t u (prior t π u.val) (π u + k).val * G (prior t π u.val) (π u + k)) := by
    have hsame (j : t.Port) (hj : j.val < u.val) : (shift k π) j = π j := by
      change π j + (Pi.single u k : Path t) j = π j
      rw [Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
    have hPu : P (shift k π) = P π := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j.val < u.val
      · have hp := prior_eq_of_prefix_agrees t (fun i hi => hsame i (hi.trans hj))
        simp only [ite_eq_left hj, hp, hsame j hj]
      · simp only [ite_eq_right hj]
    have hlast : (shift k π) u = π u + k := by
      change π u + (Pi.single u k : Path t) u = _
      rw [Pi.single_eq_same]
    dsimp only [L, left]
    rw [hrec, hPu, hf _ _ hsame, prior_eq_of_prefix_agrees t hsame, hlast]
    ring
  have hsum : (s₀ + 1 : ℝ) * (∑ π, L π) = ∑ π, P π * right π := by
    calc
      _ = ∑ _ : Fin (s₀ + 1), ∑ π, L π := by simp
      _ = ∑ k : Fin (s₀ + 1), ∑ π, L (shift k π) :=
        Finset.sum_congr rfl fun k _ => ((shift k).sum_comp L).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro π _
        simp only [hshift, ← Finset.mul_sum]
        have hsum := Equiv.sum_comp (Equiv.addLeft (π u))
          (fun k => contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k)
        change (∑ k, contactLaw t u (prior t π u.val) (π u + k).val *
          G (prior t π u.val) (π u + k)) = _ at hsum
        rw [hsum]
        simp only [right, mul_assoc]
  rw [hc, ← hsum]
  ring

/-- An active trial after exit is set to one, so the success lower bound
continues to hold after stopping. Inactive ports are set to zero. -/
def lowMassOctaveSuccess (S : Finset t.Port) (cap : ℕ) (u : t.Port)
    (s : ℕ) (k : Fin (s₀ + 1)) : ℝ :=
  if u ∈ S then if ¬ lowMassHalvingAlive d R cap s ∨ 0 < k.val then 1 else 0 else 0

private theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (1 : ℝ)]

private theorem octaveContact_exp_le (hR : 0 < R) (S : Finset t.Port) (cap : ℕ)
    (u : t.Port) {s : ℕ} (hs : s ≤ s₀) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hsuccess : u ∈ S → lowMassHalvingAlive d R cap s → p ≤ 1 - contactLaw t u s 0) :
    (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
      Real.exp (-lowMassOctaveSuccess t S cap u s k)) ≤
      Real.exp (-(if u ∈ S then p / 2 else 0)) := by
  by_cases hu : u ∈ S
  · by_cases hl : lowMassHalvingAlive d R cap s
    · have hq := hsuccess hu hl
      let w := Real.exp (-1)
      have hw : 0 ≤ 1 - w := by linarith only [exp_neg_one_le_half]
      have hval (k : Fin (s₀ + 1)) :
          Real.exp (-lowMassOctaveSuccess t S cap u s k) =
          w + if k = 0 then 1 - w else 0 := by
        by_cases hk : k = 0
        · subst k
          simp [lowMassOctaveSuccess, w, hu, hl]
        · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk (Fin.ext h))
          simp [lowMassOctaveSuccess, w, hu, hl, hk, hkpos]
      rw [ite_eq_left hu]
      change _ ≤ Real.exp (-(p / 2))
      calc
        _ = w + (1 - w) * contactLaw t u s 0 := by
          simp only [hval, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, contactLaw_sum t hR u hs,
            one_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Fin.val_zero, mul_comm (contactLaw t u s 0)]
        _ ≤ w + (1 - w) * (1 - p) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (by linarith only [hq]) hw)
        _ = 1 - p * (1 - w) := by ring
        _ ≤ 1 - p / 2 := by
          have hh := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - w by
            linarith only [exp_neg_one_le_half]) hp₀
          linarith only [hh]
        _ ≤ _ := by linarith only [Real.add_one_le_exp (-(p / 2))]
    · simp only [lowMassOctaveSuccess, ite_eq_left hu, hl, not_false_eq_true, true_or, ite_true,
        ← Finset.sum_mul, contactLaw_sum t hR u hs, one_mul]
      exact Real.exp_le_exp.mpr (by linarith only [hp₁])
  · simp only [lowMassOctaveSuccess, ite_eq_right hu, neg_zero, Real.exp_zero, mul_one,
      contactLaw_sum t hR u hs, le_rfl]

/-- Count trials by the actual port indices, including incomplete rounds. -/
def lowMassOctaveCount (S : Finset t.Port) (cap : ℕ) (π : Path t) (m : ℕ) : ℝ :=
  ∑ u : t.Port, if u.val < m then lowMassOctaveSuccess t S cap u (prior t π u.val) (π u) else 0

private theorem octave_sum_prefix_succ (f : t.Port → ℝ) (u : t.Port) :
    (∑ j : t.Port, if j.val < u.val + 1 then f j else 0) =
      (∑ j : t.Port, if j.val < u.val then f j else 0) + f u := by
  have h (j : t.Port) : (if j.val < u.val + 1 then f j else 0) =
      (if j.val < u.val then f j else 0) + (if j = u then f u else 0) := by
    by_cases hj : j = u
    · subst j
      simp
    · have hn : j.val ≠ u.val := fun h => hj (Fin.ext h)
      simp only [hj, ite_false, add_zero, show j.val < u.val + 1 ↔ j.val < u.val by omega]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem octaveCount_congr {S : Finset t.Port} {cap m : ℕ} {π π' : Path t}
    (hp : ∀ u : t.Port, u.val < m → π u = π' u) :
    lowMassOctaveCount t S cap π m = lowMassOctaveCount t S cap π' m := by
  unfold lowMassOctaveCount
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u.val < m
  · have hpre := prior_eq_of_prefix_agrees t (fun j hj => hp j (hj.trans hu))
    rw [ite_eq_left hu, ite_eq_left hu, hp u hu, hpre]
  · simp only [ite_eq_right hu]

/-- Lower-tail Laplace transform of the stopped success count. The cutoff
event is fixed at entry, and only the specified active ports are counted. -/
theorem lowMassSuccessCount_exp_le (hR : 0 < R) (S : Finset t.Port) {entry cap m : ℕ}
    (he : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hports : ∀ u ∈ S, entry ≤ u.val ∧ u.val < m)
    (hsuccess : ∀ u ∈ S, ∀ s ≤ cap, lowMassHalvingAlive d R cap s →
      p ≤ 1 - contactLaw t u s 0) :
    (∑ π : Path t, Driven.probability t π *
      (if prior t π entry ≤ cap then Real.exp (-lowMassOctaveCount t S cap π m) else 0)) ≤
      Real.exp (-(p / 2 * (S.card : ℝ))) *
        pathEventWeight t (fun π => prior t π entry ≤ cap) := by
  let q := p / 2
  let trials (n : ℕ) : ℝ := ∑ u : t.Port, if u.val < n then (if u ∈ S then (1 : ℝ) else 0) else 0
  let W (n : ℕ) (π : Path t) :=
    if prior t π entry ≤ cap then Real.exp (-lowMassOctaveCount t S cap π n) else 0
  let A (n : ℕ) := ∑ π : Path t, Driven.probability t π * W n π
  let B := pathEventWeight t (fun π => prior t π entry ≤ cap)
  have hentryCount (π : Path t) : lowMassOctaveCount t S cap π entry = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    split_ifs with hu
    · have hS : u ∉ S := fun h => hu.not_ge (hports u h).1
      simp [lowMassOctaveSuccess, hS]
    · rfl
  have hentryTrials : trials entry = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    split_ifs with hu hS
    · exact (hu.not_ge (hports u hS).1).elim
    · rfl
    · rfl
  have hAentry : A entry = B := by
    unfold A B pathEventWeight
    apply Finset.sum_congr rfl
    intro π _
    by_cases he' : prior t π entry ≤ cap <;> simp [W, he', hentryCount π]
  have hstep (u : t.Port) (hu : entry ≤ u.val) :
      A (u.val + 1) ≤ Real.exp (-(if u ∈ S then q else 0)) * A u.val := by
    let G (s : ℕ) (k : Fin (s₀ + 1)) := Real.exp (-lowMassOctaveSuccess t S cap u s k)
    have hW (π π' : Path t) (hp : ∀ j : t.Port, j.val < u.val → π j = π' j) :
        W u.val π = W u.val π' := by
      dsimp only [W]
      rw [prior_eq_of_prefix_agrees t (fun j hj => hp j (hj.trans_le hu)), octaveCount_congr t hp]
    have hsucc (π : Path t) : W (u.val + 1) π = W u.val π * G (prior t π u.val) (π u) := by
      have h : lowMassOctaveCount t S cap π (u.val + 1) = lowMassOctaveCount t S cap π u.val +
          lowMassOctaveSuccess t S cap u (prior t π u.val) (π u) := octave_sum_prefix_succ t _ u
      unfold W
      rw [h, neg_add, Real.exp_add]
      by_cases hπ : prior t π entry ≤ cap <;> simp [G, hπ]
    unfold A
    simp only [hsucc]
    rw [octave_fullProbability_contact_expectation t hR u _ hW G, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro π _
    by_cases hπ : prior t π entry ≤ cap
    · have hpre := (prior_antitone t π hu).trans hπ
      have hh := octaveContact_exp_le t hR S cap u (Nat.sub_le _ _) hp₀ hp₁
        (fun hS hl => hsuccess u hS _ hpre hl)
      have hn : 0 ≤ Driven.probability t π * W u.val π :=
        mul_nonneg (path_probability_nonneg t hR π) (by simp [W, hπ, Real.exp_nonneg])
      rw [← mul_assoc, mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left hh hn
    · simp [W, hπ]
  have hA (n : ℕ) (hn : n ≤ t.slots * t.rounds) (hen : entry ≤ n) :
      A n ≤ Real.exp (-(q * trials n)) * B := by
    induction n with
    | zero =>
        have h : entry = 0 := Nat.eq_zero_of_le_zero hen
        subst entry
        rw [hAentry, hentryTrials, mul_zero, neg_zero, Real.exp_zero, one_mul]
    | succ n ih =>
        by_cases hbase : entry = n + 1
        · subst entry
          rw [hAentry, hentryTrials, mul_zero, neg_zero, Real.exp_zero, one_mul]
        · have hpre : entry ≤ n := by omega
          let u : t.Port := ⟨n, hn⟩
          have ht : trials (u.val + 1) = trials u.val + (if u ∈ S then 1 else 0) :=
            octave_sum_prefix_succ t _ u
          have he' : q * (if u ∈ S then 1 else 0) = if u ∈ S then q else 0 := by
            by_cases hs : u ∈ S <;> simp [hs]
          change A (u.val + 1) ≤ Real.exp (-(q * trials (u.val + 1))) * B
          calc
            _ ≤ Real.exp (-(if u ∈ S then q else 0)) * A u.val := hstep u hpre
            _ ≤ Real.exp (-(if u ∈ S then q else 0)) * (Real.exp (-(q * trials u.val)) * B) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn) hpre) (Real.exp_pos _).le
            _ = _ := by rw [ht, mul_add, he', neg_add, Real.exp_add]; ring
  have htrials : trials m = S.card := by
    unfold trials
    have h (u : t.Port) : (if u.val < m then (if u ∈ S then (1 : ℝ) else 0) else 0) =
        if u ∈ S then 1 else 0 := by
      by_cases hS : u ∈ S
      · simp [hS, (hports u hS).2]
      · simp [hS]
    simp only [h]
    rw [← Finset.sum_filter]
    simp
  rw [← htrials]
  exact hA m hm he

/-- The stopped success count specialised to a fixed positive product octave. -/
theorem lowMassOctaveCount_exp_le (hR : 0 < R) (S : Finset t.Port) {entry cap m : ℕ}
    (he : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hports : ∀ u ∈ S, entry ≤ u.val ∧ u.val < m)
    (hoctave : ∀ u ∈ S, ∀ s ≤ cap, lowMassHalvingAlive d R cap s →
      t.lineAt u = monopole ∧ t.freq u ≤ s ∧
      a ≤ massLevel d R s * massLevel d R (t.freq u) ∧
      massLevel d R s * massLevel d R (t.freq u) ≤ b) :
    (∑ π : Path t, Driven.probability t π *
      (if prior t π entry ≤ cap then Real.exp (-lowMassOctaveCount t S cap π m) else 0)) ≤
      Real.exp (-(lowMassOctaveSuccessFloor d a b / 2 * (S.card : ℝ))) *
        pathEventWeight t (fun π => prior t π entry ≤ cap) := by
  obtain ⟨hp₀, hp₁⟩ := lowMassOctaveSuccessFloor_pos_le d ha hab
  refine lowMassSuccessCount_exp_le t hR S he hm hp₀.le hp₁ hports ?_
  intro u hu s hs hl
  obtain ⟨hline, hj, hz₁, hz₂⟩ := hoctave u hu s hs hl
  exact monopole_contactLaw_nonempty_ge_octave t hR u hline ha hj hl.2 hz₁ hz₂

/-- On a supported history still in the layer, every counted success
pays at least `μ` out of the energy lost since entry. -/
theorem lowMassOctaveCount_mul_le_halfCap (hR : 0 < R) (S : Finset t.Port)
    {entry cap m : ℕ} (he : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    {μ : ℝ} (hports : ∀ u ∈ S, entry ≤ u.val)
    (hprice : ∀ u ∈ S, μ ≤ price t u) (π : Path t)
    (hπ : Driven.probability t π ≠ 0) (hentry : prior t π entry ≤ cap)
    (halive : lowMassHalvingAlive d R cap (prior t π m)) :
    μ * lowMassOctaveCount t S cap π m ≤ massLevel d R cap / 2 := by
  have hprice_nonneg (u : t.Port) : 0 ≤ price t u :=
    mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le
  have hsum : μ * lowMassOctaveCount t S cap π m ≤
      prefixPayment t m (fun u => (π u).val) - prefixPayment t entry (fun u => (π u).val) := by
    rw [lowMassOctaveCount, Finset.mul_sum]
    unfold prefixPayment
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : u.val < m
    · by_cases hen : u.val < entry
      · have hS : u ∉ S := fun h => hen.not_ge (hports u h)
        simp [hu, hen, lowMassOctaveSuccess, hS]
      · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_right hen, sub_zero]
        have hpay : 0 ≤ price t u * ((π u).val : ℝ) :=
          mul_nonneg (hprice_nonneg u) (Nat.cast_nonneg _)
        by_cases hS : u ∈ S
        · have hl := (lowMassHalvingAlive_iff_all_prefixes t hR π he).mp halive
            u.val (hports u hS) hu.le
          by_cases hk : 0 < (π u).val
          · have hk₁ : (1 : ℝ) ≤ ((π u).val : ℝ) := by exact_mod_cast hk
            simpa [lowMassOctaveSuccess, hS, hl, hk] using
              (hprice u hS).trans (le_mul_of_one_le_right (hprice_nonneg u) hk₁)
          · simpa [lowMassOctaveSuccess, hS, hl, hk] using hpay
        · simpa [lowMassOctaveSuccess, hS] using hpay
    · have hen : ¬ u.val < entry := fun h => hu (h.trans_le he)
      simp [hu, hen]
  have hE : massLevel d R (prior t π entry) ≤ massLevel d R cap :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hentry) (div_pos d.positive.2.1 hR).le
  have hstart := prefixPayment_balance t π hπ (he.trans hm)
  have hend := prefixPayment_balance t π hπ hm
  linarith only [hsum, hstart, hend, hE, halive.1]

/-- First-passage failure under the full path law. Both the event and the
bound retain the entry cutoff. -/
theorem lowMassSuccess_event_le_exp (hR : 0 < R) (S : Finset t.Port) {entry cap m : ℕ}
    (he : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    {p μ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hμ : 0 < μ)
    (hports : ∀ u ∈ S, entry ≤ u.val ∧ u.val < m)
    (hprice : ∀ u ∈ S, μ ≤ price t u)
    (hsuccess : ∀ u ∈ S, ∀ s ≤ cap, lowMassHalvingAlive d R cap s →
      p ≤ 1 - contactLaw t u s 0) :
    pathEventWeight t (fun π => prior t π entry ≤ cap ∧ lowMassHalvingAlive d R cap (prior t π m)) ≤
      Real.exp (massLevel d R cap / (2 * μ) - p / 2 * (S.card : ℝ)) *
        pathEventWeight t (fun π => prior t π entry ≤ cap) := by
  let C := massLevel d R cap / (2 * μ)
  let A := ∑ π : Path t, Driven.probability t π *
    (if prior t π entry ≤ cap then Real.exp (-lowMassOctaveCount t S cap π m) else 0)
  calc
    _ ≤ Real.exp C * A := by
      unfold pathEventWeight A
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro π _
      by_cases hp : Driven.probability t π = 0
      · simp [hp]
      by_cases hen : prior t π entry ≤ cap
      · by_cases hl : lowMassHalvingAlive d R cap (prior t π m)
        · have hc := lowMassOctaveCount_mul_le_halfCap t hR S he hm
            (fun u hu => (hports u hu).1) hprice π hp hen hl
          have hn : lowMassOctaveCount t S cap π m ≤ C := by
            dsimp only [C]
            rw [div_mul_eq_div_div]
            exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm] using hc)
          have hexp : 1 ≤ Real.exp C * Real.exp (-lowMassOctaveCount t S cap π m) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by linarith only [hn])
          simp only [hen, hl, and_self, ite_true]
          rw [mul_left_comm]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (path_probability_nonneg t hR π)
        · simp only [hen, hl, and_false, ite_false, ite_true]
          exact mul_nonneg (Real.exp_pos _).le
            (mul_nonneg (path_probability_nonneg t hR π) (Real.exp_pos _).le)
      · simp [hen]
    _ ≤ Real.exp C *
        (Real.exp (-(p / 2 * (S.card : ℝ))) *
          pathEventWeight t (fun π => prior t π entry ≤ cap)) :=
      mul_le_mul_of_nonneg_left
        (lowMassSuccessCount_exp_le t hR S he hm hp₀ hp₁ hports hsuccess) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; rfl

/-- First-passage failure when the selected ports are in a product octave. -/
theorem lowMassOctave_event_le_exp (hR : 0 < R) (S : Finset t.Port) {entry cap m : ℕ}
    (he : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hμ : 0 < μ)
    (hports : ∀ u ∈ S, entry ≤ u.val ∧ u.val < m)
    (hprice : ∀ u ∈ S, μ ≤ price t u)
    (hoctave : ∀ u ∈ S, ∀ s ≤ cap, lowMassHalvingAlive d R cap s →
      t.lineAt u = monopole ∧ t.freq u ≤ s ∧
      a ≤ massLevel d R s * massLevel d R (t.freq u) ∧
      massLevel d R s * massLevel d R (t.freq u) ≤ b) :
    pathEventWeight t (fun π => prior t π entry ≤ cap ∧ lowMassHalvingAlive d R cap (prior t π m)) ≤
      Real.exp (massLevel d R cap / (2 * μ) - lowMassOctaveSuccessFloor d a b / 2 * (S.card : ℝ)) *
        pathEventWeight t (fun π => prior t π entry ≤ cap) := by
  obtain ⟨hp₀, hp₁⟩ := lowMassOctaveSuccessFloor_pos_le d ha hab
  refine lowMassSuccess_event_le_exp t hR S he hm hp₀.le hp₁ hμ hports hprice ?_
  intro u hu s hs hl
  obtain ⟨hline, hj, hz₁, hz₂⟩ := hoctave u hu s hs hl
  exact monopole_contactLaw_nonempty_ge_octave t hR u hline ha hj hl.2 hz₁ hz₂

/-- A cap-level slot check suffices throughout the surviving layer. With
the indicated trial budget, the failure exponent is at most `-p |S| / 4`. -/
theorem lowMassOctave_event_le_exp_of_slot_bounds (hR : 0 < R) (S : Finset t.Port)
    {entry cap m : ℕ} (he : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hμ : 0 < μ)
    (hports : ∀ u ∈ S, entry ≤ u.val ∧ u.val < m)
    (hslot : ∀ u ∈ S, t.lineAt u = monopole ∧ μ ≤ price t u ∧
      price t u ≤ massLevel d R cap / 2 ∧
      a ≤ massLevel d R cap / 2 * price t u ∧ massLevel d R cap * price t u ≤ b)
    (hbudget : massLevel d R cap / (2 * μ) ≤ lowMassOctaveSuccessFloor d a b / 4 * (S.card : ℝ)) :
    pathEventWeight t (fun π => prior t π entry ≤ cap ∧ lowMassHalvingAlive d R cap (prior t π m)) ≤
      Real.exp (-(lowMassOctaveSuccessFloor d a b / 4 * (S.card : ℝ))) *
        pathEventWeight t (fun π => prior t π entry ≤ cap) := by
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hmass : Monotone (massLevel d R) :=
    fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hg.le
  have hoctave (u : t.Port) (hu : u ∈ S) (s : ℕ) (hs : s ≤ cap)
      (hl : lowMassHalvingAlive d R cap s) :
      t.lineAt u = monopole ∧ t.freq u ≤ s ∧
      a ≤ massLevel d R s * massLevel d R (t.freq u) ∧
      massLevel d R s * massLevel d R (t.freq u) ≤ b := by
    obtain ⟨hline, hprice, hdebit, ha', hb'⟩ := hslot u hu
    have hfreq : t.freq u ≤ s := by
      have hpay : (t.freq u : ℝ) * gap d R ≤ (s : ℝ) * gap d R := hdebit.trans hl.1
      exact_mod_cast (le_of_mul_le_mul_right hpay hg)
    have hp := hμ.le.trans hprice
    exact ⟨hline, hfreq, ha'.trans (mul_le_mul_of_nonneg_right hl.1 hp),
      (mul_le_mul_of_nonneg_right (hmass hs) hp).trans hb'⟩
  have hw : 0 ≤ pathEventWeight t (fun π => prior t π entry ≤ cap) := by
    unfold pathEventWeight
    apply Finset.sum_nonneg
    intro π _
    split_ifs
    · exact path_probability_nonneg t hR π
    · rfl
  refine (lowMassOctave_event_le_exp t hR S he hm ha hab hμ hports
    (fun u hu => (hslot u hu).2.1) hoctave).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hbudget])) hw

end QG.Scalar.Records
