import QG.Scalar.BlackHoles.Records.Histories.CanonicalThermalLipschitz
import QG.Scalar.BlackHoles.Records.Histories.HistoryEventMarginal
import QG.Scalar.BlackHoles.Records.Histories.ThermalContactLaw
import QG.Scalar.BlackHoles.Records.Histories.ThermalRound

/-! The numerical occupation law on a late suffix and its frozen thermal comparison. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The consecutive ports following a cut at (m). -/
def suffixPort {m n : ℕ} (h : m + n ≤ t.slots * t.rounds) (i : Fin n) : t.Port :=
  ⟨m + i.val, (Nat.add_lt_add_left i.isLt m).trans_le h⟩

/-- The exact conditional occupation weights, starting at level (s) and
debiting each actual digit before evaluating the next contact. -/
def suffixOccupationLaw : {n : ℕ} → (Fin n → t.Port) → ℕ →
    (Fin n → Fin (s₀ + 1)) → ℝ
  | 0, _, _, _ => 1
  | _ + 1, u, s, a =>
    contactLaw t (u 0) s (a 0).val *
      suffixOccupationLaw (Fin.tail u) (s - (a 0).val * t.freq (u 0)) (Fin.tail a)

/-- The product of geometric weights at the incoming level, restricted
coordinatewise to the actual finite path alphabet. -/
def frozenSuffixOccupationLaw {n : ℕ} (u : Fin n → t.Port) (s : ℕ)
    (a : Fin n → Fin (s₀ + 1)) : ℝ :=
  ∏ i, contactThermalWeight t (u i) s (a i).val

private theorem sum_suffix_cons {n : ℕ} {α : Type*} [Fintype α]
    (f : (Fin (n + 1) → α) → ℝ) : (∑ a, f a) = ∑ k : α, ∑ a : Fin n → α, f (Fin.cons k a) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem suffixOccupationLaw_cons {n : ℕ} (u : Fin (n + 1) → t.Port)
    (s : ℕ) (k : Fin (s₀ + 1)) (a : Fin n → Fin (s₀ + 1)) :
    suffixOccupationLaw t u s (Fin.cons k a) =
      contactLaw t (u 0) s k.val *
        suffixOccupationLaw t (Fin.tail u) (s - k.val * t.freq (u 0)) a := by
  simp [suffixOccupationLaw]

private theorem frozenSuffixOccupationLaw_cons {n : ℕ} (u : Fin (n + 1) → t.Port)
    (s : ℕ) (k : Fin (s₀ + 1)) (a : Fin n → Fin (s₀ + 1)) :
    frozenSuffixOccupationLaw t u s (Fin.cons k a) =
      contactThermalWeight t (u 0) s k.val *
        frozenSuffixOccupationLaw t (Fin.tail u) s a := by
  rw [frozenSuffixOccupationLaw, Fin.prod_univ_succ]
  simp [frozenSuffixOccupationLaw, Fin.tail]

theorem suffixOccupationLaw_nonneg (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port) (s : ℕ)
    (a : Fin n → Fin (s₀ + 1)) : 0 ≤ suffixOccupationLaw t u s a := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih =>
    exact mul_nonneg (contactLaw_nonneg t hR _ _ _) (ih (Fin.tail u) _ (Fin.tail a))

theorem suffixOccupationLaw_sum (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port) {s : ℕ}
    (hs : s ≤ s₀) : ∑ a, suffixOccupationLaw t u s a = 1 := by
  induction n generalizing s with
  | zero => simp [suffixOccupationLaw]
  | succ n ih =>
    rw [sum_suffix_cons]
    simp_rw [suffixOccupationLaw_cons, ← Finset.mul_sum, ih _ (Nat.sub_le _ _ |>.trans hs), mul_one]
    exact contactLaw_sum t hR _ hs

private def thermalParameter (u : t.Port) (s : ℕ) : ℝ :=
  thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)

private theorem thermalWeight_nonneg {u : t.Port} {s : ℕ} (hR : 0 < R) (hs : s ≠ 0) (k : ℕ) :
    0 ≤ contactThermalWeight t u s k := by
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  change 0 ≤ (1 - thermalParameter t u s) * thermalParameter t u s ^ k
  exact mul_nonneg (sub_nonneg.mpr hv₁.le) (pow_nonneg hv₀.le _)

private theorem thermalWeight_sum_le {u : t.Port} {s : ℕ} (hR : 0 < R) (hs : s ≠ 0) :
    (∑ k : Fin (s₀ + 1), contactThermalWeight t u s k.val) ≤ 1 := by
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  change 0 < thermalParameter t u s at hv₀
  change thermalParameter t u s < 1 at hv₁
  rw [Fin.sum_univ_eq_sum_range, ← (hasSum_geometricOccupationWeight hv₀.le hv₁).tsum_eq]
  exact (hasSum_geometricOccupationWeight hv₀.le hv₁).summable.sum_le_tsum _
    (fun k _ => thermalWeight_nonneg t hR hs k)

theorem frozenSuffixOccupationLaw_nonneg (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port)
    {s : ℕ} (hs : s ≠ 0) (a : Fin n → Fin (s₀ + 1)) :
    0 ≤ frozenSuffixOccupationLaw t u s a :=
  Finset.prod_nonneg fun _ _ => thermalWeight_nonneg t hR hs _

theorem frozenSuffixOccupationLaw_sum_le (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port)
    {s : ℕ} (hs : s ≠ 0) : (∑ a, frozenSuffixOccupationLaw t u s a) ≤ 1 := by
  induction n with
  | zero => simp [frozenSuffixOccupationLaw]
  | succ n ih =>
    rw [sum_suffix_cons]
    simp_rw [frozenSuffixOccupationLaw_cons, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (ih (Fin.tail u)) (thermalWeight_nonneg t hR hs k.val)).trans ?_
    simpa only [mul_one] using thermalWeight_sum_le t (u := u 0) hR hs

/-- Splitting the prefix product at the start of a consecutive block gives
the exact likelihood factor for the occupations on that block. -/
theorem pathLaw_eq_prefix_mul_suffix (π : Path t) {m n : ℕ} (h : m + n ≤ t.slots * t.rounds) :
    pathLaw t π (m + n) =
      pathLaw t π m *
        suffixOccupationLaw t (suffixPort t h) (prior t π m) (fun i => π (suffixPort t h i)) := by
  induction n generalizing m with
  | zero => simp [suffixOccupationLaw]
  | succ n ih =>
    have hm : m < t.slots * t.rounds := by omega
    let u : t.Port := ⟨m, hm⟩
    have h' : (m + 1) + n ≤ t.slots * t.rounds := by omega
    have he : m + (n + 1) = (m + 1) + n := by omega
    rw [he, ih h']
    have hu : suffixPort t h 0 = u := rfl
    have ht : Fin.tail (suffixPort t h) = suffixPort t h' := by
      funext i
      apply Fin.ext
      change m + (i.val + 1) = m + 1 + i.val
      omega
    have ha : Fin.tail (fun i => π (suffixPort t h i)) = fun i => π (suffixPort t h' i) := by
      exact congrArg (π ∘ ·) ht
    have hstep : pathLaw t π (m + 1) =
        pathLaw t π m * contactLaw t u (prior t π m) (π u).val :=
      historyWeight_succ t (fun u' s k => contactLaw t u' s k.val) π u
    have hprior : prior t π (m + 1) = prior t π m - (π u).val * t.freq u := prior_succ t π u
    simp only [suffixOccupationLaw, hu, ht, ha, hstep, hprior, mul_assoc]


/-- The geometric law varies in unhalved ℓ¹ by at most twice the change
in its mean. The finite sum uses the inherited alphabet cutoff. -/
theorem geometricOccupationWeight_fin_l1_le (N : ℕ) {p q : ℝ}
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hp₁ : p < 1) (hq₁ : q < 1) :
    (∑ k : Fin N, |geometricOccupationWeight p k.val - geometricOccupationWeight q k.val|) ≤
      2 * |p / (1 - p) - q / (1 - q)| := by
  have ordered {a b : ℝ} (ha₀ : 0 ≤ a) (hab : a ≤ b) (hb₁ : b < 1) :
      (∑ k : Fin N, |geometricOccupationWeight a k.val - geometricOccupationWeight b k.val|) ≤
        2 * (b / (1 - b) - a / (1 - a)) := by
    have hb₀ := ha₀.trans hab
    have ha₁ := hab.trans_lt hb₁
    have hpowers (k : ℕ) : 0 ≤ b ^ (k + 1) - a ^ (k + 1) :=
      sub_nonneg.mpr (pow_le_pow_left₀ ha₀ hab _)
    have hsum : HasSum (fun k : ℕ => b ^ (k + 1) - a ^ (k + 1))
        (b / (1 - b) - a / (1 - a)) := by
      simpa only [pow_succ', div_eq_mul_inv] using
        (((hasSum_geometric_of_lt_one hb₀ hb₁).mul_left b).sub
          ((hasSum_geometric_of_lt_one ha₀ ha₁).mul_left a))
    have hle : (∑ k : Fin N, (b ^ (k.val + 1) - a ^ (k.val + 1))) ≤
        b / (1 - b) - a / (1 - a) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => b ^ (k + 1) - a ^ (k + 1)), ← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun k _ => hpowers k)
    have hprev : (∑ k : Fin N, (b ^ k.val - a ^ k.val)) ≤
        b / (1 - b) - a / (1 - a) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => b ^ k - a ^ k)]
      cases N with
      | zero =>
        rw [← hsum.tsum_eq]
        simpa using tsum_nonneg hpowers
      | succ N =>
        rw [Finset.sum_range_succ']
        simp only [pow_zero, sub_self, add_zero, ← hsum.tsum_eq]
        exact hsum.summable.sum_le_tsum _ (fun k _ => hpowers k)
    calc
      _ ≤ ∑ k : Fin N, ((b ^ k.val - a ^ k.val) + (b ^ (k.val + 1) - a ^ (k.val + 1))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [show geometricOccupationWeight a k.val - geometricOccupationWeight b k.val =
            (b ^ (k.val + 1) - a ^ (k.val + 1)) + -(b ^ k.val - a ^ k.val) by
          simp only [geometricOccupationWeight, pow_succ]
          ring]
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_neg, abs_of_nonneg (hpowers _),
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha₀ hab _)), add_comm])
      _ ≤ _ := by rw [Finset.sum_add_distrib, two_mul]; exact add_le_add hprev hle
  rcases le_total p q with h | h
  · exact (ordered hp₀ h hq₁).trans
      (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  · calc
      _ = ∑ k : Fin N, |geometricOccupationWeight q k.val - geometricOccupationWeight p k.val| :=
        Finset.sum_congr rfl (fun _ _ => abs_sub_comm _ _)
      _ ≤ _ := (ordered hq₀ h hp₁).trans (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)

private theorem fraction_eq (s : ℕ) :
    massLevel d R s / R = (s : ℝ) * (d.δ / R ^ 2) := by
  simp only [massLevel, gap, div_eq_mul_inv, pow_two, mul_inv_rev]
  ring

private theorem suffix_guard (hR : 0 < R) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hlarge : Real.log 2 ≤ d.rate * (x₀ * R) ^ 2) {s : ℕ}
    (hs : x₀ ≤ massLevel d R s / R) : s ≠ 0 ∧ 1 < D d R s := by
  have hmass : x₀ * R ≤ massLevel d R s := (le_div_iff₀ hR).mp hs
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp only [massLevel, Nat.cast_zero, zero_mul] at hmass
    exact (mul_pos hx₀ hR).not_ge hmass
  · have hsq := pow_le_pow_left₀ (mul_pos hx₀ hR).le hmass 2
    have he : Real.log 2 ≤ d.rate * massLevel d R s ^ 2 :=
      hlarge.trans (mul_le_mul_of_nonneg_left hsq d.positive.2.2.2.2.2.1.le)
    have htwo : (2 : ℝ) ≤ Real.exp (d.rate * massLevel d R s ^ 2) := (Real.log_le_iff_le_exp (by norm_num)).mp he
    exact Nat.le_floor (by exact htwo : (↑(2 : ℕ) : ℝ) ≤ _)

private theorem fraction_displacement {s start consumed : ℕ}
    (hs : s ≤ start) (hspent : start ≤ s + consumed) :
    massLevel d R s / R ≤ massLevel d R start / R ∧
      massLevel d R start / R - massLevel d R s / R ≤ (consumed : ℝ) * (d.δ / R ^ 2) := by
  have hδR : 0 ≤ d.δ / R ^ 2 := div_nonneg d.positive.2.1.le (sq_nonneg _)
  rw [fraction_eq, fraction_eq]
  constructor
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hδR
  · rw [← sub_mul]
    apply mul_le_mul_of_nonneg_right _ hδR
    have h : (start : ℝ) ≤ (s : ℝ) + consumed := by exact_mod_cast hspent
    linarith

private theorem normalContact_fin_l1 (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀) (hs₀ : s ≠ 0) :
    (∑ k : Fin (s₀ + 1), |contactLaw t u s k.val - contactThermalWeight t u s k.val|) ≤
      ∑' k, |contactLaw t u s k - contactThermalWeight t u s k| := by
  have ha : Summable (contactLaw t u s) := by
    refine summable_of_ne_finset_zero (s := Finset.range (s₀ + 1)) fun k h => ?_
    exact contactLaw_eq_zero_of_alphabet_lt t u hs (by simpa using h)
  obtain ⟨hv₀, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs₀
  have hg : Summable (contactThermalWeight t u s) := summable_geometricOccupationWeight hv₀.le hv₁
  rw [Fin.sum_univ_eq_sum_range (fun k => |contactLaw t u s k - contactThermalWeight t u s k|)]
  exact (ha.sub hg).abs.sum_le_tsum _ (fun _ _ => abs_nonneg _)

private theorem thermalWeight_change (hR : 0 < R) {x₀ : ℝ}
    (L : ℕ → ℝ)
    (hL : ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x₀ ≤ x → x₀ ≤ y →
      |(-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) -
        (-(d.δ * ((j : ℝ) + 1)) * nThermal d F y i j)| ≤ L j * |x - y|)
    (u : t.Port) {s start : ℕ} (hs : s ≠ 0) (hstart : start ≠ 0)
    (hx : x₀ ≤ massLevel d R s / R) (hy : x₀ ≤ massLevel d R start / R) :
    (∑ k : Fin (s₀ + 1), |contactThermalWeight t u s k.val - contactThermalWeight t u start k.val|) ≤
      2 * (L (t.freq u - 1) / d.δ) * |massLevel d R s / R - massLevel d R start / R| := by
  obtain ⟨ha₀, ha₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  obtain ⟨hb₀, hb₁⟩ := contactThermalOutgoingParameter_bounds t hR u hstart
  have hδ := d.positive.2.1
  have hmenu := t.whole.mapsTo (Set.mem_univ (t.index u))
  have hj : 1 ≤ t.freq u := hmenu.2.1
  have hfreq : ((↑(t.freq u - 1 : ℕ) : ℝ) + 1) = (t.freq u : ℝ) := by
    rw [Nat.cast_sub hj, Nat.cast_one, sub_add_cancel]
  let x := massLevel d R s / R
  let y := massLevel d R start / R
  let a := nThermal d F x (t.lineAt u) (t.freq u - 1)
  let b := nThermal d F y (t.lineAt u) (t.freq u - 1)
  have hw := hL (t.lineAt u) hmenu.1 (t.freq u - 1) hx hy
  rw [hfreq] at hw
  have hν : d.δ ≤ d.δ * (t.freq u : ℝ) :=
    le_mul_of_one_le_right hδ.le (by exact_mod_cast hj)
  have hab : d.δ * |a - b| ≤ L (t.freq u - 1) * |x - y| := calc
    _ ≤ (d.δ * (t.freq u : ℝ)) * |a - b| := mul_le_mul_of_nonneg_right hν (abs_nonneg _)
    _ = |(-(d.δ * (t.freq u : ℝ))) * a - (-(d.δ * (t.freq u : ℝ))) * b| := by
      rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (hδ.le.trans hν)]
    _ ≤ _ := hw
  have hab' : |a - b| ≤ L (t.freq u - 1) / d.δ * |x - y| := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hδ).mpr (by linarith only [hab])
  have h := geometricOccupationWeight_fin_l1_le (s₀ + 1) ha₀.le hb₀.le ha₁ hb₁
  have h₁ := contactThermalOutgoingParameter_odds_eq_nThermal t hR u hs
  have h₂ := contactThermalOutgoingParameter_odds_eq_nThermal t hR u hstart
  exact h.trans (by simpa only [h₁, h₂, mul_assoc] using mul_le_mul_of_nonneg_left hab' zero_le_two)


private theorem finite_occupation_tail {N K : ℕ} {g C : ℝ} (hg₀ : 0 ≤ g)
    (hg₁ : g < 1) (hC : 0 ≤ C) (f : Fin N → ℝ) (hf : ∀ k, f k ≤ C * g ^ k.val) :
    (∑ k, if K < k.val then f k else 0) ≤ C * g ^ (K + 1) / (1 - g) := by
  have hle : (∑ k, if K < k.val then f k else 0) ≤
      ∑ k : Fin N, if K < k.val then C * g ^ k.val else 0 := by
    refine Finset.sum_le_sum fun k _ => ?_
    split
    · exact hf k
    · exact le_rfl
  refine hle.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => if K < k then C * g ^ k else 0), ← Finset.sum_filter]
  have he : ((Finset.range N).filter fun k => K < k) = Finset.Ico (K + 1) N := by
    ext k
    simp [and_comm]
  rw [he, Finset.sum_Ico_eq_sum_range]
  have hterm (i : ℕ) : C * g ^ (K + 1 + i) = (C * g ^ (K + 1)) * g ^ i := by
    rw [pow_add, mul_assoc]
  simp only [hterm, ← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((hasSum_geometric_of_lt_one hg₀ hg₁).summable.sum_le_tsum _
      (fun k _ => pow_nonneg hg₀ k) |>.trans_eq (hasSum_geometric_of_lt_one hg₀ hg₁).tsum_eq)
    (mul_nonneg hC (pow_nonneg hg₀ _))

private theorem contactLaw_tail_compact (hR : 0 < R) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (u : t.Port) {s K : ℕ} (hs : s ≠ 0) (he : ¬ exception t u s)
    (hx : x₀ ≤ massLevel d R s / R) :
    let g := Real.exp (-(d.rate * x₀ * d.δ))
    (∑ k : Fin (s₀ + 1), if K < k.val then contactLaw t u s k.val else 0) ≤
      2 * g ^ (K + 1) / (1 - g) := by
  let c := d.rate * x₀ * d.δ
  let g := Real.exp (-c)
  have hr := d.positive.2.2.2.2.2.1
  have hδ := d.positive.2.1
  have hc : 0 < c := mul_pos (mul_pos hr hx₀) hδ
  change _ ≤ 2 * g ^ (K + 1) / (1 - g)
  apply finite_occupation_tail (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)) zero_le_two
  intro k
  have hj : (1 : ℝ) ≤ (t.freq u : ℝ) :=
    Nat.one_le_cast.mpr (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  have hm : x₀ ≤ (s : ℝ) * (d.δ / R ^ 2) := (fraction_eq s) ▸ hx
  have hscaled : c * (k.val : ℝ) ≤ d.rate * massLevel d R s * massLevel d R (k.val * t.freq u) := calc
    _ ≤ (d.rate * ((s : ℝ) * (d.δ / R ^ 2)) * d.δ) * (k.val : ℝ) := by
      dsimp only [c]
      gcongr
    _ ≤ (d.rate * ((s : ℝ) * (d.δ / R ^ 2)) * d.δ) * (k.val : ℝ) * (t.freq u : ℝ) :=
      le_mul_of_one_le_right (by positivity) hj
    _ = _ := by simp only [massLevel, gap, Nat.cast_mul]; ring
  refine (contactLaw_le_survival t hR u hs he).trans ?_
  rw [show g ^ k.val = Real.exp (-(c * (k.val : ℝ))) by
    dsimp only [g]
    rw [← Real.exp_nat_mul]; congr 1; ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hscaled])) zero_le_two

/-- The excess probability of at least one suffix digit above the cutoff,
together with the unhalved distance between the two restricted suffix laws. -/
private theorem suffix_telescoping (hR : 0 < R) {start N K A : ℕ} (hstart : start ≠ 0)
    {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hdebit : ∀ u : t.Port, ∀ k : Fin (s₀ + 1), k.val ≤ K → k.val * t.freq u ≤ A)
    (hstep : ∀ (u : t.Port) (s m : ℕ), m ≤ N → s ≤ s₀ → s ≤ start → start ≤ s + m * A →
      (∑ k : Fin (s₀ + 1), |contactLaw t u s k.val - contactThermalWeight t u start k.val|) ≤ B ∧
      (∑ k : Fin (s₀ + 1), if K < k.val then contactLaw t u s k.val else 0) ≤ T)
    {n : ℕ} (u : Fin n → t.Port) {s m : ℕ} (hmn : m + n ≤ N)
    (hs₀ : s ≤ s₀) (hs : s ≤ start) (hspent : start ≤ s + m * A) :
    (∑ a, if ∃ i, K < (a i).val then suffixOccupationLaw t u s a else 0) ≤ (n : ℝ) * T ∧
    (∑ a, |suffixOccupationLaw t u s a - frozenSuffixOccupationLaw t u start a|) ≤
      (n : ℝ) * (B + 2 * T) := by
  induction n generalizing m s with
  | zero =>
    simp [suffixOccupationLaw, frozenSuffixOccupationLaw]
  | succ n ih =>
    let p (k : Fin (s₀ + 1)) := contactLaw t (u 0) s k.val
    let q (k : Fin (s₀ + 1)) := contactThermalWeight t (u 0) start k.val
    let level (k : Fin (s₀ + 1)) := s - k.val * t.freq (u 0)
    let P k := suffixOccupationLaw t (Fin.tail u) (level k)
    let Q := frozenSuffixOccupationLaw t (Fin.tail u) start
    have hp₀ k : 0 ≤ p k := contactLaw_nonneg t hR _ _ _
    have hp : ∑ k, p k = 1 := contactLaw_sum t hR _ hs₀
    have hP₀ k a : 0 ≤ P k a := suffixOccupationLaw_nonneg t hR _ _ _
    have hQ₀ a : 0 ≤ Q a := frozenSuffixOccupationLaw_nonneg t hR _ hstart _
    have hP k : ∑ a, P k a = 1 := suffixOccupationLaw_sum t hR _ ((Nat.sub_le _ _).trans hs₀)
    have hQ : (∑ a, Q a) ≤ 1 := frozenSuffixOccupationLaw_sum_le t hR _ hstart
    obtain ⟨hlocal, htail⟩ := hstep (u 0) s m (by omega) hs₀ hs hspent
    have hgood (k : Fin (s₀ + 1)) (hk : k.val ≤ K) :
        (∑ a, if ∃ i, K < (a i).val then P k a else 0) ≤ (n : ℝ) * T ∧
        (∑ a, |P k a - Q a|) ≤ (n : ℝ) * (B + 2 * T) := by
      have hde := hdebit (u 0) k hk
      have hbudget : (m + 1) * A = m * A + A := Nat.succ_mul ..
      apply ih (Fin.tail u) (m := m + 1) (by omega) ((Nat.sub_le _ _).trans hs₀)
        ((Nat.sub_le _ _).trans hs)
      omega
    have hbadDist k : (∑ a, |P k a - Q a|) ≤ 2 := calc
      _ ≤ ∑ a, (P k a + Q a) := Finset.sum_le_sum fun a _ => by
        simpa only [← sub_eq_add_neg, abs_of_nonneg (hP₀ k a), abs_neg, abs_of_nonneg (hQ₀ a)] using
          (abs_add_le (P k a) (-Q a))
      _ ≤ _ := by rw [Finset.sum_add_distrib, hP]; linarith
    constructor
    · rw [sum_suffix_cons]
      have hcons (k : Fin (s₀ + 1)) (a : Fin n → Fin (s₀ + 1)) :
          (∃ i : Fin (n + 1), K < (Fin.cons (α := fun _ => Fin (s₀ + 1)) k a i).val) ↔ K < k.val ∨ ∃ i, K < (a i).val := by
        simp [Fin.exists_fin_succ]
      simp only [hcons, suffixOccupationLaw_cons]
      calc
        _ ≤ ∑ k, ((if K < k.val then p k else 0) + p k * ((n : ℝ) * T)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : K < k.val
          · simp only [hk, true_or, ite_true, ← Finset.mul_sum]
            change p k * (∑ a, P k a) ≤ _
            rw [hP, mul_one]
            exact le_add_of_nonneg_right (mul_nonneg (hp₀ k) (mul_nonneg (Nat.cast_nonneg _) hT))
          · simp only [hk, false_or, ite_false, zero_add]
            change (∑ a, if ∃ i, K < (a i).val then p k * P k a else 0) ≤ _
            simpa only [Finset.mul_sum, mul_ite, mul_zero] using
              mul_le_mul_of_nonneg_left (hgood k (Nat.le_of_not_gt hk)).1 (hp₀ k)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul, Nat.cast_succ]
          linarith
    · rw [sum_suffix_cons]
      simp only [suffixOccupationLaw_cons, frozenSuffixOccupationLaw_cons]
      change (∑ k, ∑ a, |p k * P k a - q k * Q a|) ≤ _
      calc
        _ ≤ ∑ k, (p k * ((n : ℝ) * (B + 2 * T)) +
            (if K < k.val then p k else 0) * 2 + |p k - q k|) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hpoint a : |p k * P k a - q k * Q a| ≤
              p k * |P k a - Q a| + |p k - q k| * Q a := by
            rw [show p k * P k a - q k * Q a =
              p k * (P k a - Q a) + (p k - q k) * Q a by ring]
            exact (abs_add_le _ _).trans_eq (by
              rw [abs_mul, abs_mul, abs_of_nonneg (hp₀ k), abs_of_nonneg (hQ₀ a)])
          refine (Finset.sum_le_sum fun a _ => hpoint a).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          apply add_le_add _ (mul_le_of_le_one_right (abs_nonneg _) hQ)
          by_cases hk : K < k.val
          · simp only [ite_eq_left hk]
            rw [add_comm (p k * _) (p k * 2)]
            exact (mul_le_mul_of_nonneg_left (hbadDist k) (hp₀ k)).trans
              (le_add_of_nonneg_right (mul_nonneg (hp₀ k)
                (mul_nonneg (Nat.cast_nonneg _) (by positivity))))
          · simp only [ite_eq_right hk, zero_mul, add_zero]
            exact mul_le_mul_of_nonneg_left (hgood k (Nat.le_of_not_gt hk)).2 (hp₀ k)
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, hp, one_mul, Nat.cast_succ]
          change (n : ℝ) * (B + 2 * T) +
            (∑ k, if K < k.val then p k else 0) * 2 + (∑ k, |p k - q k|) ≤ _
          nlinarith only [hlocal, htail]


/-- The largest possible fraction lost before the first oversized digit. -/
def suffixFractionBudget (d : Mesh) (R : ℝ) (n K : ℕ) : ℝ :=
  (n : ℝ) * K * jMax d R * (d.δ / R ^ 2)

/-- Uniform in the allowed suffix and its incoming history. The probability
of an oversized occupation is bounded separately from the comparison defect. -/
theorem suffixOccupationLaw_compact_l1 (d : Mesh) (F : Barrier) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) (_hR : 0 < R)
        (_hlarge : Real.log 2 ≤ d.rate * (x₀ * R) ^ 2)
        {n K start : ℕ} (u : Fin n → t.Port) (_hstart : start ≤ s₀)
        (_hfloor : 2 * x₀ ≤ massLevel d R start / R)
        (_hbudget : suffixFractionBudget d R n K ≤ x₀),
        let g := Real.exp (-(d.rate * x₀ * d.δ))
        let T := 2 * g ^ (K + 1) / (1 - g)
        (∑ a, if ∃ i, K < (a i).val then suffixOccupationLaw t u start a else 0) ≤ (n : ℝ) * T ∧
        (∑ a, |suffixOccupationLaw t u start a - frozenSuffixOccupationLaw t u start a|) ≤
          (n : ℝ) * (C / R ^ 2 + L * suffixFractionBudget d R n K + 2 * T) := by
  obtain ⟨Cν, CR, cν, cR, hCν, hCR, _hcν, hcR, henv, hcontact⟩ :=
    contactLaw_thermal_l1_compact (d := d) hx₀
  obtain ⟨env, henvL, henv₀, hchange⟩ := thermalSummand_lipschitz_envelope d F hx₀
  let E (j : ℕ) := (d.δ * (j : ℝ)) ^ 2 * Real.exp (-cν * (d.δ * (j : ℝ)))
  let M := ∑' j, E j
  let C := Cν * M + CR / cR
  let L := 2 * ((∑' j, env j) / d.δ)
  have hδ := d.positive.2.1
  have hE₀ j : 0 ≤ E j := by dsimp only [E]; positivity
  have hM : 0 ≤ M := tsum_nonneg hE₀
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; exact mul_nonneg zero_le_two (div_nonneg (tsum_nonneg henv₀) hδ.le)
  refine ⟨C, L, hC, hL, ?_⟩
  intro R s₀ t hR hlarge n K start u hstart hfloor hbudget
  let A := K * jMax d R
  let Δ := suffixFractionBudget d R n K
  let g := Real.exp (-(d.rate * x₀ * d.δ))
  let T := 2 * g ^ (K + 1) / (1 - g)
  let B := C / R ^ 2 + L * Δ
  have hΔ : 0 ≤ Δ := by dsimp only [Δ, suffixFractionBudget]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hg₀ : 0 < g := Real.exp_pos _
  have hg₁ : g < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos (mul_pos d.positive.2.2.2.2.2.1 hx₀) hδ))
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hxf : x₀ ≤ massLevel d R start / R := by linarith
  have hstart' := (suffix_guard hR hx₀ hlarge hxf).1
  have hdebit (v : t.Port) (k : Fin (s₀ + 1)) (hk : k.val ≤ K) : k.val * t.freq v ≤ A :=
    Nat.mul_le_mul hk (t.whole.mapsTo (Set.mem_univ (t.index v))).2.2
  have hrem : Real.exp (-cR * R ^ 2) ≤ 1 / (cR * R ^ 2) := by
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (cR * R ^ 2)])
  have hstep (v : t.Port) (s m : ℕ) (hm : m ≤ n) (hs₀ : s ≤ s₀) (hs : s ≤ start)
      (hspent : start ≤ s + m * A) :
      (∑ k : Fin (s₀ + 1), |contactLaw t v s k.val - contactThermalWeight t v start k.val|) ≤ B ∧
      (∑ k : Fin (s₀ + 1), if K < k.val then contactLaw t v s k.val else 0) ≤ T := by
    obtain ⟨hle, hloss⟩ := fraction_displacement hs hspent
    have hmove : massLevel d R start / R - massLevel d R s / R ≤ Δ := by
      refine hloss.trans ?_
      have hN : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
      dsimp only [Δ, suffixFractionBudget, A]
      push_cast
      rw [← mul_assoc (m : ℝ) (K : ℝ) (jMax d R : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (by positivity)
    have hmin : x₀ ≤ massLevel d R s / R := by linarith only [hmove, hfloor, hbudget]
    obtain ⟨hspos, hD⟩ := suffix_guard hR hx₀ hlarge hmin
    have he : ¬ exception t v s := fun h => hD.ne' h.2.2.2
    refine ⟨?_, contactLaw_tail_compact t hR hx₀ v hspos he hmin⟩
    have hE : E (t.freq v) ≤ M := by
      simpa only [Finset.sum_singleton] using henv.sum_le_tsum {t.freq v} (fun j _ => hE₀ j)
    have henvBound : env (t.freq v - 1) ≤ ∑' j, env j := by
      simpa using henvL.sum_le_tsum {t.freq v - 1} (fun j _ => henv₀ j)
    have hround : (∑ k : Fin (s₀ + 1), |contactLaw t v s k.val - contactThermalWeight t v s k.val|) ≤
        C / R ^ 2 := calc
      _ ≤ Cν / R ^ 2 * E (t.freq v) + CR * Real.exp (-cR * R ^ 2) :=
        (normalContact_fin_l1 t hR v hs₀ hspos).trans (hcontact t hR v s hspos he hmin)
      _ ≤ Cν / R ^ 2 * M + CR * (1 / (cR * R ^ 2)) := by gcongr
      _ = _ := by dsimp only [C]; ring
    have hthermal : (∑ k : Fin (s₀ + 1), |contactThermalWeight t v s k.val -
        contactThermalWeight t v start k.val|) ≤ L * Δ := by
      refine (thermalWeight_change t hR env hchange v hspos hstart' hmin hxf).trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      dsimp only [L]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right henvBound hδ.le) zero_le_two)
        hmove (sub_nonneg.mpr hle) hL
    calc
      _ ≤ ∑ k : Fin (s₀ + 1), (|contactLaw t v s k.val - contactThermalWeight t v s k.val| +
          |contactThermalWeight t v s k.val - contactThermalWeight t v start k.val|) :=
        Finset.sum_le_sum fun k _ => abs_sub_le _ _ _
      _ ≤ B := by rw [Finset.sum_add_distrib]; exact add_le_add hround hthermal
  exact suffix_telescoping t hR hstart' hB hT hdebit hstep u
    (m := 0) (by simp) hstart le_rfl (by simp)


private def prefixCompletions (π : Path t) {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    {ρ : Path t // ∀ u : t.Port, u.val < m → ρ u = π u} ≃
      (Fin (t.slots * t.rounds - m) → Fin (s₀ + 1)) where
  toFun ρ i := ρ.val (suffixPort t (Nat.add_sub_of_le hm).le i)
  invFun a := ⟨fun u => if hu : u.val < m then π u else a ⟨u.val - m, by have := u.isLt; omega⟩,
    fun u hu => dite_eq_left hu⟩
  left_inv ρ := by
    apply Subtype.ext
    funext u
    dsimp only
    by_cases hu : u.val < m
    · exact (dite_eq_left hu).trans (ρ.property u hu).symm
    · rw [dite_eq_right hu]
      apply congrArg (fun v : t.Port => ρ.val v)
      apply Fin.ext
      change m + (u.val - m) = u.val
      omega
  right_inv a := by
    funext i
    change (if h : m + i.val < m then π _ else a ⟨m + i.val - m, _⟩) = a i
    rw [dite_eq_right (by omega)]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left m i.val)

/-- A full-history prefix cylinder has exactly the marginal prefix likelihood. -/
theorem suffix_prefix_event_eq_pathLaw (hR : 0 < R) (π : Path t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) :
    pathEventWeight t (fun ρ => ∀ u : t.Port, u.val < m → ρ u = π u) = pathLaw t π m := by
  let E (ρ : Path t) := ∀ u : t.Port, u.val < m → ρ u = π u
  have hE (ρ ρ' : Path t) (h : ∀ u : t.Port, u.val < m → ρ u = ρ' u) : E ρ ↔ E ρ' := by
    exact ⟨fun hp u hu => (h u hu).symm.trans (hp u hu), fun hp u hu => (h u hu).trans (hp u hu)⟩
  rw [pathEventWeight_eq_prefix t hR hm E hE]
  let : DecidablePred E := Classical.decPred E
  have hsum : (∑ ρ : Path t, if E ρ then pathLaw t ρ m else 0) =
      (Fintype.card {ρ : Path t // E ρ} : ℝ) * pathLaw t π m := by
    calc
      _ = ∑ ρ : Path t, if E ρ then pathLaw t π m else 0 := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases h : E ρ
        · simp only [ite_eq_left h, pathLaw_prefix_congr t h]
        · simp only [ite_eq_right h]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
  rw [hsum, Fintype.card_congr (prefixCompletions t π hm)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    continuationCount]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Given a positive prefix weight, conditioning the full numerical path law
on that prefix gives the adaptive suffix occupation law on every suffix word. -/
theorem suffixOccupationLaw_eq_conditional (hR : 0 < R) (π : Path t) {m n : ℕ}
    (h : m + n ≤ t.slots * t.rounds) (hπ : 0 < pathLaw t π m)
    (a : Fin n → Fin (s₀ + 1)) :
    pathEventWeight t (fun ρ => (∀ u : t.Port, u.val < m → ρ u = π u) ∧
      (∀ i, ρ (suffixPort t h i) = a i)) /
      pathEventWeight t (fun ρ => ∀ u : t.Port, u.val < m → ρ u = π u) =
        suffixOccupationLaw t (suffixPort t h) (prior t π m) a := by
  let ρ : Path t := fun u =>
    if hu : u.val < m then π u else
      if hv : u.val < m + n then a ⟨u.val - m, by omega⟩ else 0
  have hpre (u : t.Port) (hu : u.val < m) : ρ u = π u := dite_eq_left hu
  have hpost (i : Fin n) : ρ (suffixPort t h i) = a i := by
    have hi := i.isLt
    change (if hp : m + i.val < m then π _ else if hs : m + i.val < m + n then
      a ⟨m + i.val - m, _⟩ else 0) = a i
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left m i.val)
  have hE (τ : Path t) :
      (∀ u : t.Port, u.val < m + n → τ u = ρ u) ↔
      (∀ u : t.Port, u.val < m → τ u = π u) ∧ (∀ i, τ (suffixPort t h i) = a i) := by
    constructor
    · intro ha
      exact ⟨fun u hu => (ha u (by omega)).trans (hpre u hu),
        fun i => (ha (suffixPort t h i) (Nat.add_lt_add_left i.isLt _)).trans (hpost i)⟩
    · rintro ⟨ha, hb⟩ u hu
      by_cases hp : u.val < m
      · exact (ha u hp).trans (hpre u hp).symm
      · let i : Fin n := ⟨u.val - m, by omega⟩
        have he : suffixPort t h i = u := by
          apply Fin.ext
          change m + (u.val - m) = u.val
          omega
        exact he ▸ (hb i).trans (hpost i).symm
  have hevent : (fun τ : Path t => (∀ u : t.Port, u.val < m → τ u = π u) ∧
      (∀ i, τ (suffixPort t h i) = a i)) =
      fun τ : Path t => ∀ u : t.Port, u.val < m + n → τ u = ρ u :=
    funext fun τ => propext (hE τ).symm
  rw [hevent, suffix_prefix_event_eq_pathLaw t hR ρ h,
    suffix_prefix_event_eq_pathLaw t hR π (by omega : m ≤ t.slots * t.rounds),
    pathLaw_eq_prefix_mul_suffix t ρ h, pathLaw_prefix_congr t hpre, prior_eq_of_prefix_agrees t hpre,
    show (fun i => ρ (suffixPort t h i)) = a from funext hpost,
    mul_div_cancel_left₀ _ hπ.ne']

/-- An explicit frozen product on a block of full periods ending at the
specified cut. The prefix starts at `cut - k * t.slots`. -/
def thermalSuffixPort (cut k : ℕ) (hcut : cut ≤ t.slots * t.rounds)
    (hk : k * t.slots ≤ cut) : Fin (k * t.slots) → t.Port :=
  suffixPort t (show cut - k * t.slots + k * t.slots ≤ t.slots * t.rounds by omega)

/-- The unrestricted geometric law has unit mass. Its omission from the
finite comparison is bounded by the same unhalved finite defect. -/
theorem frozenSuffix_missing_mass_le (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port) {s : ℕ}
    (hs : s ≤ s₀) :
    1 - (∑ a, frozenSuffixOccupationLaw t u s a) ≤
      ∑ a, |suffixOccupationLaw t u s a - frozenSuffixOccupationLaw t u s a| := by
  rw [← suffixOccupationLaw_sum t hR u hs, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => le_abs_self _


open Filter Real
open scoped Topology

/-- For the log-squared cutoff the one-port geometric tail bound decays
faster than any fixed inverse power. -/
theorem suffixOccupation_tail_eventually {c P : ℝ} (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop,
      (exp (-c)) ^ (⌊(log R) ^ 2⌋₊ + 1) ≤ R ^ (-P) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (P / c))] with R hR hlog
  have hp := zero_lt_one.trans_le hR
  have hlog₀ := log_nonneg hR
  have hcut := Nat.lt_floor_add_one ((log R) ^ 2)
  have hscale : P ≤ c * log R := by
    have h := (div_le_iff₀ hc).mp hlog
    linarith only [h]
  rw [← exp_nat_mul, rpow_def_of_pos hp]
  apply exp_le_exp.mpr
  have h : c * (↑⌊(log R) ^ 2⌋₊ + 1) ≥ P * log R := by
    calc
      _ ≥ c * (log R) ^ 2 := mul_le_mul_of_nonneg_left hcut.le hc.le
      _ = (c * log R) * log R := by ring
      _ ≥ _ := mul_le_mul_of_nonneg_right hscale hlog₀
  push_cast
  linarith only [h]

/-- The short suffix of floor(R^(4/5)) full periods, uniformly over all
starts at or above twice the mass floor and all cuts admitting the suffix. -/
theorem thermalSuffixOccupation_eventually_l1 (d : Mesh) (F : Barrier) {x₀ ε : ℝ}
    (hx₀ : 0 < x₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀) (cut : ℕ)
        (hcut : cut ≤ t.slots * t.rounds)
        (hk : ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut)
        {start : ℕ}, start ≤ s₀ → 2 * x₀ ≤ massLevel d R start / R →
        let u := thermalSuffixPort t cut ⌊R ^ (4 / 5 : ℝ)⌋₊ hcut hk
        (∑ a, |suffixOccupationLaw t u start a - frozenSuffixOccupationLaw t u start a|) ≤
          C * R ^ (-2 / 5 + ε) := by
  obtain ⟨C, L, hC, hL, hmain⟩ := suffixOccupationLaw_compact_l1 d F hx₀
  let η := min (ε / 8) (1 / 20)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hη₁ : η ≤ 1 / 20 := min_le_right _ _
  let H := (d.list.card : ℝ) / d.δ
  let c := d.rate * x₀ * d.δ
  let G := 2 / (1 - exp (-c))
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hc : 0 < c := mul_pos (mul_pos hr hx₀) hδ
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hG : 0 ≤ G := div_nonneg zero_le_two (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hc.le)))
  have hsmall := (isLittleO_log_rpow_rpow_atTop 2 hη).tendsto_div_nhds_zero
  refine ⟨(C + 2 * G) * H + L * H * H, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (H / x₀),
    eventually_ge_atTop (log 2 / (d.rate * x₀ ^ 2)),
    hsmall.eventually (eventually_lt_nhds zero_lt_one),
    suffixOccupation_tail_eventually (P := 2) hc] with R hR hRΔ hRlog hlog htail
  intro s₀ t cut hcut hk start hstart hfloor
  have hR₀ := zero_lt_one.trans_le hR
  have hR₂ := sq_pos_of_pos hR₀
  have hlarge : log 2 ≤ d.rate * (x₀ * R) ^ 2 := by
    have h := (div_le_iff₀ (mul_pos hr (sq_pos_of_pos hx₀))).mp hRlog
    calc
      _ ≤ R * (d.rate * x₀ ^ 2) := h
      _ ≤ R ^ 2 * (d.rate * x₀ ^ 2) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hR)])
          (by positivity)
      _ = _ := by ring
  have hlog' : (log R) ^ 2 ≤ R ^ η := by
    change log R ^ (2 : ℝ) / R ^ η < 1 at hlog
    rw [rpow_two] at hlog
    exact ((div_lt_iff₀ (rpow_pos_of_pos hR₀ _)).mp hlog).le.trans_eq (one_mul _)
  let k := ⌊R ^ (4 / 5 : ℝ)⌋₊
  let N := k * t.slots
  let K := ⌊(log R) ^ 2⌋₊
  let Δ := suffixFractionBudget d R N K
  have hN : (N : ℝ) ≤ H * R ^ (4 / 5 + η) := by
    have hJ : (jMax d R : ℝ) ≤ R ^ η / d.δ :=
      (Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le)).trans (div_le_div_of_nonneg_right hlog' hδ.le)
    have hk' : (k : ℝ) ≤ R ^ (4 / 5 : ℝ) := Nat.floor_le (rpow_nonneg hR₀.le _)
    dsimp only [N]
    rw [thermalSlots_card]
    push_cast
    calc
      _ ≤ R ^ (4 / 5 : ℝ) * ((d.list.card : ℝ) * (R ^ η / d.δ)) :=
        mul_le_mul hk' (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = _ := by rw [rpow_add hR₀]; dsimp only [H]; ring
  have hK : (K : ℝ) ≤ R ^ η := (Nat.floor_le (sq_nonneg _)).trans hlog'
  have hJ : (jMax d R : ℝ) * d.δ ≤ R ^ η :=
    ((le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le))).trans hlog'
  have hΔ : Δ ≤ H * R ^ (-6 / 5 + 3 * η) := by
    calc
      _ = (N : ℝ) * K * ((jMax d R : ℝ) * d.δ) / R ^ 2 := by
        dsimp only [Δ, suffixFractionBudget]
        ring
      _ ≤ (H * R ^ (4 / 5 + η)) * R ^ η * R ^ η / R ^ 2 := by gcongr
      _ = _ := by
        rw [mul_assoc H, ← rpow_add hR₀, mul_assoc H, ← rpow_add hR₀,
          mul_div_assoc, ← rpow_two, ← rpow_sub hR₀]
        congr 2
        ring
  have hguard : Δ ≤ x₀ := calc
    _ ≤ H * R ^ (-1 : ℝ) := hΔ.trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hR (by linarith only [hη₁])) hH)
    _ = H / R := by rw [rpow_neg_one, div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ hR₀).mpr (by
      have h := (div_le_iff₀ hx₀).mp hRΔ
      linarith only [h])
  obtain ⟨_, hbound⟩ := hmain t hR₀ hlarge (thermalSuffixPort t cut k hcut hk) hstart hfloor hguard
  have hT : 2 * exp (-c) ^ (K + 1) / (1 - exp (-c)) ≤ G / R ^ 2 := by
    have hgeom : exp (-c) ^ (K + 1) ≤ (R ^ 2)⁻¹ := by
      rwa [rpow_neg hR₀.le, rpow_two] at htail
    calc
      _ = G * exp (-c) ^ (K + 1) := by dsimp only [G]; ring
      _ ≤ G * (R ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hgeom hG
      _ = _ := (div_eq_mul_inv _ _).symm
  have hfirst : (N : ℝ) / R ^ 2 ≤ H * R ^ (-2 / 5 + ε) := calc
    _ ≤ H * R ^ (4 / 5 + η) / R ^ 2 := div_le_div_of_nonneg_right hN hR₂.le
    _ = H * R ^ (-6 / 5 + η) := by
      rw [mul_div_assoc, ← rpow_two, ← rpow_sub hR₀]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hR (by linarith only [hε, hη₁])) hH
  have hsecond : (N : ℝ) * Δ ≤ H * H * R ^ (-2 / 5 + ε) := calc
    _ ≤ (H * R ^ (4 / 5 + η)) * (H * R ^ (-6 / 5 + 3 * η)) :=
      mul_le_mul hN hΔ (by dsimp only [Δ, suffixFractionBudget]; positivity) (by positivity)
    _ = H * H * R ^ (-2 / 5 + 4 * η) := by
      rw [mul_mul_mul_comm, ← rpow_add hR₀]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hR (by linarith only [hε, hηε])) (by positivity)
  refine hbound.trans ?_
  calc
    _ ≤ (N : ℝ) * (C / R ^ 2 + L * Δ + 2 * (G / R ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hT zero_le_two) _)
        (Nat.cast_nonneg _)
    _ = (C + 2 * G) * ((N : ℝ) / R ^ 2) + L * ((N : ℝ) * Δ) := by ring
    _ ≤ (C + 2 * G) * (H * R ^ (-2 / 5 + ε)) + L * (H * H * R ^ (-2 / 5 + ε)) :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst (by positivity)) (mul_le_mul_of_nonneg_left hsecond hL)
    _ = _ := by ring


/-- The numerical suffix law extended by zero outside the actual alphabet. -/
def naturalSuffixOccupationLaw {n : ℕ} (u : Fin n → t.Port) (s : ℕ) (a : Fin n → ℕ) : ℝ :=
  if ha : ∀ i, a i < s₀ + 1 then suffixOccupationLaw t u s (fun i => ⟨a i, ha i⟩) else 0

/-- The independent geometric product with every natural occupation allowed. -/
def naturalFrozenSuffixOccupationLaw {n : ℕ} (u : Fin n → t.Port) (s : ℕ) (a : Fin n → ℕ) : ℝ :=
  ∏ i, contactThermalWeight t (u i) s (a i)

theorem naturalFrozenSuffixOccupationLaw_hasSum (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port)
    {s : ℕ} (hs : s ≠ 0) : HasSum (naturalFrozenSuffixOccupationLaw t u s) 1 := by
  induction n with
  | zero =>
    convert hasSum_fintype (naturalFrozenSuffixOccupationLaw t u s) using 1
    simp [naturalFrozenSuffixOccupationLaw]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    apply e.hasSum_iff.mp
    obtain ⟨hq₀, hq₁⟩ := contactThermalOutgoingParameter_bounds t hR (u 0) hs
    have hg : HasSum (contactThermalWeight t (u 0) s) 1 := hasSum_geometricOccupationWeight hq₀.le hq₁
    have ht := ih (Fin.tail u)
    have hft₀ (a : Fin n → ℕ) : 0 ≤ naturalFrozenSuffixOccupationLaw t (Fin.tail u) s a :=
      Finset.prod_nonneg fun _ _ => thermalWeight_nonneg t hR hs _
    have hmul := hg.mul ht (hg.summable.mul_of_nonneg ht.summable
      (thermalWeight_nonneg t hR hs) hft₀)
    rw [one_mul] at hmul
    convert hmul using 1
    funext ka
    simp [e, naturalFrozenSuffixOccupationLaw, Fin.prod_univ_succ, Fin.tail]

/-- The exact unrestricted unhalved defect is the finite defect plus the
omitted geometric mass, since the numerical suffix has zero weight there. -/
theorem naturalSuffixOccupation_l1_eq (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port)
    {s : ℕ} (hs : s ≠ 0) :
    (∑' a, |naturalSuffixOccupationLaw t u s a - naturalFrozenSuffixOccupationLaw t u s a|) =
      (∑ a, |suffixOccupationLaw t u s a - frozenSuffixOccupationLaw t u s a|) +
        (1 - ∑ a, frozenSuffixOccupationLaw t u s a) := by
  let valid : Set (Fin n → ℕ) := {a | ∀ i, a i < s₀ + 1}
  let e : (Fin n → Fin (s₀ + 1)) ≃ valid :=
    { toFun := fun a => ⟨fun i => (a i).val, fun i => (a i).isLt⟩
      invFun := fun a i => ⟨a.val i, a.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let P := naturalSuffixOccupationLaw t u s
  let Q := naturalFrozenSuffixOccupationLaw t u s
  have hP : Summable P := by
    refine summable_of_ne_finset_zero (s := Finset.univ.image fun a => (e a).val) fun a ha => ?_
    have hn : a ∉ valid := by
      intro hva
      exact ha (Finset.mem_image.mpr ⟨e.symm ⟨a, hva⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply _)⟩)
    exact dite_eq_right hn
  have hQ := naturalFrozenSuffixOccupationLaw_hasSum t hR u hs
  have hQ₀ (a : Fin n → ℕ) : 0 ≤ Q a :=
    Finset.prod_nonneg fun _ _ => thermalWeight_nonneg t hR hs _
  have hgood : (∑' a : valid, Q a.val) = ∑ a, frozenSuffixOccupationLaw t u s a := by
    rw [← e.tsum_eq (fun a => Q a.val), tsum_fintype]
    rfl
  have hfinite : (∑' a : valid, |P a.val - Q a.val|) =
      ∑ a, |suffixOccupationLaw t u s a - frozenSuffixOccupationLaw t u s a| := by
    rw [← e.tsum_eq (fun a => |P a.val - Q a.val|), tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : ∀ i, (a i).val < s₀ + 1 := fun i => (a i).isLt
    change |(if ha : ∀ i, (a i).val < s₀ + 1 then suffixOccupationLaw t u s
      (fun i => ⟨(a i).val, ha i⟩) else 0) - frozenSuffixOccupationLaw t u s a| = _
    rw [dite_eq_left h]
  have houtside : (∑' a : ↑(validᶜ), |P a.val - Q a.val|) = ∑' a : ↑(validᶜ), Q a.val := by
    refine tsum_congr fun a => ?_
    have hz : P a.val = 0 := dite_eq_right a.property
    rw [hz, zero_sub, abs_neg, abs_of_nonneg (hQ₀ _)]
  have hmass := hQ.summable.tsum_subtype_add_tsum_subtype_compl valid
  rw [hgood, hQ.tsum_eq] at hmass
  rw [← (hP.sub hQ.summable).abs.tsum_subtype_add_tsum_subtype_compl valid, hfinite, houtside]
  linarith

theorem naturalSuffixOccupation_l1_le_twice (hR : 0 < R) {n : ℕ} (u : Fin n → t.Port)
    {s : ℕ} (hs₀ : s ≤ s₀) (hs : s ≠ 0) :
    (∑' a, |naturalSuffixOccupationLaw t u s a - naturalFrozenSuffixOccupationLaw t u s a|) ≤
      2 * ∑ a, |suffixOccupationLaw t u s a - frozenSuffixOccupationLaw t u s a| := by
  rw [naturalSuffixOccupation_l1_eq t hR u hs, two_mul]
  exact add_le_add_right (frozenSuffix_missing_mass_le t hR u hs₀) _

/-- The short-suffix comparison on the unrestricted natural alphabet, with
the compact incoming-mass guard kept as a hypothesis. -/
theorem naturalThermalSuffixOccupation_eventually_l1 (d : Mesh) (F : Barrier) {x₀ ε : ℝ}
    (hx₀ : 0 < x₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀) (cut : ℕ)
        (hcut : cut ≤ t.slots * t.rounds)
        (hk : ⌊R ^ (4 / 5 : ℝ)⌋₊ * t.slots ≤ cut)
        {start : ℕ}, start ≤ s₀ → 2 * x₀ ≤ massLevel d R start / R →
        let u := thermalSuffixPort t cut ⌊R ^ (4 / 5 : ℝ)⌋₊ hcut hk
        (∑' a, |naturalSuffixOccupationLaw t u start a - naturalFrozenSuffixOccupationLaw t u start a|) ≤
          C * R ^ (-2 / 5 + ε) := by
  obtain ⟨C, hC, hrate⟩ := thermalSuffixOccupation_eventually_l1 d F hx₀ hε
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrate] with R hR hrateR
  intro s₀ t cut hcut hk start hs₀ hs
  have hstart : start ≠ 0 := by
    rintro rfl
    simp only [massLevel, Nat.cast_zero, zero_mul, zero_div] at hs
    linarith
  refine (naturalSuffixOccupation_l1_le_twice t hR _ hs₀ hstart).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hrateR t cut hcut hk hs₀ hs) zero_le_two


/-- The contact thermal weight is the geometric law with the occupation mean, including at
the old level used for freezing. -/
theorem contactThermalWeight_eq_geometric_mean (hR : 0 < R) (u : t.Port)
    {s : ℕ} (hs : s ≠ 0) (k : ℕ) :
    let μ := nThermal d F (massLevel d R s / R) (t.lineAt u) (t.freq u - 1)
    contactThermalWeight t u s k = geometricOccupationWeight (μ / (1 + μ)) k := by
  obtain ⟨_, hv₁⟩ := contactThermalOutgoingParameter_bounds t hR u hs
  have hm := contactThermalOutgoingParameter_odds_eq_nThermal t hR u hs
  let v := thermalParameter t u s
  change v < 1 at hv₁
  change v / (1 - v) = _ at hm
  change geometricOccupationWeight v k = geometricOccupationWeight (_ / (1 + _)) k
  have hv : 1 - v ≠ 0 := (sub_pos.mpr hv₁).ne'
  rw [← hm, show 1 + v / (1 - v) = 1 / (1 - v) by field_simp [hv]; ring]
  rw [div_div_div_cancel_right₀ (sub_pos.mpr hv₁).ne', div_one]

/-- Every suffix prefix below the occupation cutoff stays within its debit
budget. This is a pathwise statement at the actual numerical parent level. -/
theorem suffixPath_mass_budget (path : Path t) {m n K : ℕ}
    (h : m + n ≤ t.slots * t.rounds)
    (hgood : ∀ i : Fin n, (path (suffixPort t h i)).val ≤ K) :
    massLevel d R (prior t path (m + n)) / R ≤ massLevel d R (prior t path m) / R ∧
    massLevel d R (prior t path m) / R - massLevel d R (prior t path (m + n)) / R ≤
      suffixFractionBudget d R n K := by
  have hspent : prior t path m ≤ prior t path (m + n) + n * (K * jMax d R) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : m + n < t.slots * t.rounds := by omega
      let u : t.Port := ⟨m + n, hn⟩
      have hu : suffixPort t h (Fin.last n) = u := rfl
      have hk : (path u).val ≤ K := hu ▸ hgood (Fin.last n)
      have hf : t.freq u ≤ jMax d R := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.2
      have hd : (path u).val * t.freq u ≤ K * jMax d R := Nat.mul_le_mul hk hf
      have hb := ih (Nat.le_of_lt hn) fun i => hgood i.castSucc
      have hstep : prior t path (m + (n + 1)) = prior t path (m + n) - (path u).val * t.freq u :=
        prior_succ t path u
      rw [hstep, Nat.succ_mul]
      omega
  obtain ⟨hle, hdebit⟩ := fraction_displacement
    (prior_antitone t path (Nat.le_add_right m n)) hspent
  refine ⟨hle, hdebit.trans_eq ?_⟩
  simp only [suffixFractionBudget, Nat.cast_mul]
  ring

end QG.Scalar.Records
