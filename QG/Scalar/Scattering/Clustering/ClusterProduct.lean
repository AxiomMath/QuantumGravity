import QG.Scalar.Scattering.Clustering.ClusterDomain

/-! Finite Fock products and their continuity in exponential count weights. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

section CountMass

variable {H : Hilbert} (S : Sectors H)

theorem countMass_nonneg {B : ℝ} (hB : 0 ≤ B) (u : H.E) :
    0 ≤ countMass S B u :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg hB _) (norm_nonneg _)

theorem countMass_mono_weight {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B)
    {u : H.E} (hu : CountEntire S u) : countMass S A u ≤ countMass S B u :=
  (hu A hA).tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hA) hAB n) (norm_nonneg _))
    (hu B (hA.trans hAB))

private theorem countMass_sum_comparison {u v w : H.E} (hu : CountEntire S u)
    (hv : CountEntire S v)
    (h : ∀ n, ‖orderedCount S n w‖ ≤ ‖orderedCount S n u‖ + ‖orderedCount S n v‖)
    (B : ℝ) (hB : 1 ≤ B) :
    Summable (fun n : ℕ => B^n * ‖orderedCount S n w‖) ∧
      countMass S B w ≤ countMass S B u + countMass S B v := by
  have hBound (n : ℕ) :
      B^n * ‖orderedCount S n w‖ ≤ B^n * ‖orderedCount S n u‖ + B^n * ‖orderedCount S n v‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h n) (pow_nonneg (zero_le_one.trans hB) n)
  have hSum := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (zero_le_one.trans hB) n) (norm_nonneg _))
    hBound ((hu B hB).add (hv B hB))
  refine ⟨hSum, (hSum.tsum_le_tsum hBound ((hu B hB).add (hv B hB))).trans_eq ?_⟩
  exact (hu B hB).tsum_add (hv B hB)

theorem countEntire_sub {u v : H.E} (hu : CountEntire S u) (hv : CountEntire S v) :
    CountEntire S (u-v) :=
  fun B hB => (countMass_sum_comparison S hu hv
    (fun n => by rw [map_sub]; exact norm_sub_le _ _) B hB).1

theorem countMass_add_le {B : ℝ} (hB : 1 ≤ B) {u v : H.E}
    (hu : CountEntire S u) (hv : CountEntire S v) :
    countMass S B (u+v) ≤ countMass S B u + countMass S B v :=
  (countMass_sum_comparison S hu hv (fun n => by rw [map_add]; exact norm_add_le _ _) B hB).2

theorem countMass_zero (B : ℝ) : countMass S B (0 : H.E) = 0 := by
  simp [countMass]

private theorem clusterVac_count (n : ℕ) (hn : n ≠ 0) : orderedCount S n S.vac = 0 :=
  orderedLow_vac S n (Nat.pos_of_ne_zero hn)

theorem countEntire_vac : CountEntire S S.vac := by
  intro B _
  exact (hasSum_sum_of_ne_finset_zero (s := {0})
    (fun n hn => by simp [clusterVac_count S n (by simpa using hn)])).summable

theorem countMass_vac (B : ℝ) : countMass S B S.vac = 1 := by
  unfold countMass
  rw [tsum_eq_single 0]
  · have hVac : orderedCount S 0 S.vac = S.vac := by
      rw [← orderedPower_zero S 0, orderedCount_power]
    simp [hVac, S.vac_norm]
  · intro n hn
    simp [clusterVac_count S n hn]

private theorem clusterMultiplies_unique {ħ : ℝ} {a b w z : H.E}
    (hw : Multiplies (S.fock ħ) a b w) (hz : Multiplies (S.fock ħ) a b z) : w = z :=
  S.ext fun n => (hw n).trans (hz n).symm

private theorem clusterPure_sub (a a' b b' : H.E) :
    orderedPure a b - orderedPure a' b' =
      orderedPure (a-a') b + orderedPure a' (b-b') := by
  apply orderedPure_ext
  intro x y
  simp only [inner_sub_right, inner_add_right, orderedPure_inner]
  ring

private theorem clusterMultiplies_sub_eq {ħ : ℝ} {a a' b b' w z p q : H.E}
    (hw : Multiplies (S.fock ħ) a b w) (hz : Multiplies (S.fock ħ) a' b' z)
    (hp : Multiplies (S.fock ħ) (a-a') b p) (hq : Multiplies (S.fock ħ) a' (b-b') q) :
    w-z = p+q := by
  apply S.ext
  intro n
  have hCount : orderedCount S n (w-z) = orderedCount S n (p+q) := by
    simp only [map_sub, map_add, (multiplies_iff_orderedCount S ħ _ _ _).mp hw n,
      (multiplies_iff_orderedCount S ħ _ _ _).mp hz n,
      (multiplies_iff_orderedCount S ħ _ _ _).mp hp n,
      (multiplies_iff_orderedCount S ħ _ _ _).mp hq n,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_sub, ← map_add, clusterPure_sub]
  refine (orderedCount_wave_same S n (w-z)).symm.trans ?_
  rw [hCount]
  exact orderedCount_wave_same S n (p+q)

private theorem clusterMultiplies_sub_bound {ħ B : ℝ} (hB : 1 ≤ B)
    {a a' b b' w z : H.E} (ha : CountEntire S a) (ha' : CountEntire S a')
    (hb : CountEntire S b) (hb' : CountEntire S b')
    (hw : Multiplies (S.fock ħ) a b w) (hz : Multiplies (S.fock ħ) a' b' z) :
    countMass S B (w-z) ≤
      countMass S (2*B) (a-a') * countMass S (2*B) b +
        countMass S (2*B) a' * countMass S (2*B) (b-b') := by
  obtain ⟨p, hp, hpE, hpB⟩ := exists_multiplies_countEntire S ħ (countEntire_sub S ha ha') hb
  obtain ⟨q, hq, hqE, hqB⟩ := exists_multiplies_countEntire S ħ ha' (countEntire_sub S hb hb')
  rw [clusterMultiplies_sub_eq S hw hz hp hq]
  exact (countMass_add_le S hB hpE hqE).trans (add_le_add (hpB B hB) (hqB B hB))

end CountMass

variable {c : Constants} {x : Realized c} (S : Sectors x.H)

/-- The wave-defined product of a list, when it exists, is unique. -/
theorem bosonProduct_unique (hF : x.F = S.fock c.hbar) {L : List x.H.E} {w z : x.H.E}
    (hw : BosonProduct x L w) (hz : BosonProduct x L z) : w = z := by
  induction L generalizing w z with
  | nil => exact hw.trans hz.symm
  | cons u L ih =>
    obtain ⟨a, ha, hw⟩ := hw
    obtain ⟨b, hb, hz⟩ := hz
    rw [← ih ha hb, hF] at hz
    rw [hF] at hw
    exact clusterMultiplies_unique S hw hz

private theorem clusterProduct_head_weight (k : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    2*B ≤ (2 : ℝ)^(k+1)*B := by
  rw [pow_succ, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

/-- A finite family of count-entire inputs has an actual Fock product with the
indicated exponential count bound. -/
theorem exists_bosonProduct_countEntire (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} (u : Fin k → x.H.E) (hu : ∀ i, CountEntire S (u i)) :
    ∃ w : x.H.E, BosonProduct x (List.ofFn u) w ∧ CountEntire S w ∧
      ∀ B : ℝ, 1 ≤ B → countMass S B w ≤ ∏ i, countMass S (2^k*B) (u i) := by
  induction k with
  | zero =>
    refine ⟨S.vac, ?_, countEntire_vac S, fun B _ => ?_⟩
    · simpa only [List.ofFn_zero, BosonProduct] using ho.symm
    · simp [countMass_vac]
  | succ k ih =>
    obtain ⟨a, ha, haE, haB⟩ := ih (fun i => u i.succ) (fun i => hu i.succ)
    obtain ⟨w, hw, hwE, hwB⟩ := exists_multiplies_countEntire S c.hbar (hu 0) haE
    refine ⟨w, ?_, hwE, fun B hB => ?_⟩
    · rw [List.ofFn_succ]
      exact ⟨a, ha, hF.symm ▸ hw⟩
    · rw [Fin.prod_univ_succ]
      have h2B : 1 ≤ 2*B := by linarith
      refine (hwB B hB).trans (mul_le_mul ?_ ?_ (countMass_nonneg S (by positivity) a)
        (countMass_nonneg S (by positivity) (u 0)))
      · exact countMass_mono_weight S h2B (clusterProduct_head_weight k hB) (hu 0)
      · simpa only [pow_succ, mul_assoc] using haB (2*B) h2B

/-- Any realization of the finite product has the same count bounds. -/
theorem bosonProduct_countEntire (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} {u : Fin k → x.H.E} (hu : ∀ i, CountEntire S (u i)) {w : x.H.E}
    (hw : BosonProduct x (List.ofFn u) w) : CountEntire S w ∧
      ∀ B : ℝ, 1 ≤ B → countMass S B w ≤ ∏ i, countMass S (2^k*B) (u i) := by
  obtain ⟨z, hz, hzE, hzB⟩ := exists_bosonProduct_countEntire S hF ho u hu
  rw [bosonProduct_unique S hF hw hz]
  exact ⟨hzE, hzB⟩

/-- The finite product is Lipschitz on families with a common weighted mass bound. -/
theorem bosonProduct_countMass_sub_le (hF : x.F = S.fock c.hbar) (ho : x.o = S.vac)
    {k : ℕ} {u v : Fin k → x.H.E} (hu : ∀ i, CountEntire S (u i))
    (hv : ∀ i, CountEntire S (v i)) {w z : x.H.E}
    (hw : BosonProduct x (List.ofFn u) w) (hz : BosonProduct x (List.ofFn v) z)
    {B R δ : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hU : ∀ i, countMass S (2^k*B) (u i) ≤ R)
    (hV : ∀ i, countMass S (2^k*B) (v i) ≤ R)
    (hDiff : ∀ i, countMass S (2^k*B) (u i-v i) ≤ δ) :
    countMass S B (w-z) ≤ k*δ*R^(k-1) := by
  induction k generalizing B w z with
  | zero =>
    rw [List.ofFn_zero] at hw hz
    change w = x.o at hw
    change z = x.o at hz
    simp [hw, hz, countMass_zero]
  | succ k ih =>
    rw [List.ofFn_succ] at hw hz
    obtain ⟨a, ha, hw⟩ := hw
    obtain ⟨b, hb, hz⟩ := hz
    rw [hF] at hw hz
    have h2B : 1 ≤ 2*B := by linarith
    have hW : 2*B ≤ (2 : ℝ)^(k+1)*B := clusterProduct_head_weight k hB
    have ⟨haE, haB⟩ := bosonProduct_countEntire S hF ho (fun i => hu i.succ) ha
    have ⟨hbE, _⟩ := bosonProduct_countEntire S hF ho (fun i => hv i.succ) hb
    have haMax : countMass S (2*B) a ≤ R^k := by
      refine (haB (2*B) h2B).trans ?_
      calc
        _ ≤ ∏ _ : Fin k, R := Finset.prod_le_prod₀
          (fun _ _ => countMass_nonneg S (by positivity) _)
          (fun i _ => by simpa only [pow_succ, mul_assoc] using hU i.succ)
        _ = _ := by simp
    have hTail : countMass S (2*B) (a-b) ≤ k*δ*R^(k-1) := by
      exact ih (fun i => hu i.succ) (fun i => hv i.succ) ha hb h2B
        (fun i => by simpa only [pow_succ, mul_assoc] using hU i.succ)
        (fun i => by simpa only [pow_succ, mul_assoc] using hV i.succ)
        (fun i => by simpa only [pow_succ, mul_assoc] using hDiff i.succ)
    have hHead := (countMass_mono_weight S h2B hW (countEntire_sub S (hu 0) (hv 0))).trans (hDiff 0)
    have hHeadV := (countMass_mono_weight S h2B hW (hv 0)).trans (hV 0)
    calc
      _ ≤ countMass S (2*B) (u 0-v 0) * countMass S (2*B) a +
            countMass S (2*B) (v 0) * countMass S (2*B) (a-b) :=
        clusterMultiplies_sub_bound S hB (hu 0) (hv 0) haE hbE hw hz
      _ ≤ δ * R^k + R * (k*δ*R^(k-1)) :=
        add_le_add
          (mul_le_mul hHead haMax (countMass_nonneg S (by positivity) a) hδ)
          (mul_le_mul hHeadV hTail (countMass_nonneg S (by positivity) (a-b)) hR)
      _ = _ := by
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.add_one_sub_one, Nat.cast_succ, pow_succ R k]
          ring

end QG.Scalar.Scattering
