import QG.Scalar.BlackHoles.Records.Histories.ThermalFrozenRoundCovariance
import QG.Scalar.BlackHoles.Records.Histories.ThermalRate

/-! Freezing the conditional covariance of a stopped round at its incoming mass. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The normalized mass at a slot boundary of a round, with boundary zero
at the round's starting prefix. -/
def thermalRoundMass (r : Fin t.rounds) (π : Path t) (i : ℕ) : ℝ :=
  massLevel d R (prior t π (t.slots * r.val + i)) / R

/-- A contact is active until the mass drops below the positive floor. -/
def thermalRoundAbove (a : ℝ) (_ : t.Port) (s : ℕ) : Prop :=
  a ≤ massLevel d R s / R

private theorem thermalRoundAbove_ordinary_uniform (d : Mesh) {a : ℝ} (ha : 0 < a) :
    ∃ R₀ > 0, ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), R₀ ≤ R →
      ∀ u s, thermalRoundAbove t a u s → s ≠ 0 ∧ ¬ exception t u s := by
  let R₀ := max a⁻¹ ((d.rate * a)⁻¹)
  have hrate := d.positive.2.2.2.2.2.1
  refine ⟨R₀, (inv_pos.mpr ha).trans_le (le_max_left _ _), ?_⟩
  intro F R s₀ t hR u s hl
  have hRpos := ((inv_pos.mpr ha).trans_le (le_max_left _ _)).trans_le hR
  have hmass : a * R ≤ massLevel d R s := (le_div_iff₀ hRpos).mp hl
  have h₁ : 1 ≤ massLevel d R s := by
    calc
      _ = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ a * R := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hR) ha.le
      _ ≤ _ := hmass
  have h₂ : 1 ≤ d.rate * massLevel d R s := by
    calc
      _ = (d.rate * a) * (d.rate * a)⁻¹ := (mul_inv_cancel₀ (mul_pos hrate ha).ne').symm
      _ ≤ (d.rate * a) * R := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR)
        (mul_nonneg hrate.le ha.le)
      _ = d.rate * (a * R) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hrate.le
  have hex : (2 : ℝ) ≤ Real.exp (d.rate * massLevel d R s ^ 2) := by
    have h := mul_le_mul h₂ h₁ zero_le_one ((zero_le_one.trans h₂))
    rw [one_mul, mul_assoc, ← pow_two] at h
    linarith [Real.add_one_le_exp (d.rate * massLevel d R s ^ 2)]
  have hD : 2 ≤ D d R s := Nat.le_floor (by exact_mod_cast hex)
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz, zeroLevel] at hD
    omega
  · intro he
    rw [he.2.2.2] at hD
    omega

/-- The stopped round debit in unscaled coordinates. The contact that first
crosses the floor is counted, and subsequent contacts are suppressed. -/
def thermalRoundStoppedDebit (a : ℝ) (r : Fin t.rounds) (π : Path t) : ℝ :=
  ∑ i : Fin t.slots,
    let u := thermalRoundPort t r i
    if thermalRoundAbove t a u (prior t π u.val) then d.δ * ((π u).val * t.freq u : ℕ) else 0

private theorem thermalRoundStoppedDebit_nonneg (a : ℝ) (r : Fin t.rounds) (π : Path t) :
    0 ≤ thermalRoundStoppedDebit t a r π := by
  refine Finset.sum_nonneg fun i _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg d.positive.2.1.le (Nat.cast_nonneg _)
  · exact le_rfl

private theorem contactMeanDebit_exp_decay (d : Mesh) {q : ℝ} (hq : 0 < q) :
    ∃ C ≥ 0, ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
    ∀ (u : t.Port) (s : ℕ), s ≠ 0 → ¬ exception t u s →
      q ≤ d.rate * massLevel d R s / R →
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * (d.δ * (k.val * t.freq u : ℕ))) ≤
        C * Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) := by
  let c := q / 2
  let ρ := Real.exp (-c * d.δ)
  have hc : 0 < c := half_pos hq
  have hδ := d.positive.2.1
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hδ)
  refine ⟨(2 / c) * (1 - ρ)⁻¹, by positivity [sub_pos.mpr hρ₁], ?_⟩
  intro F R s₀ t hR u s hs he hqlevel
  let ν := d.δ * (t.freq u : ℝ)
  have hf : 1 ≤ t.freq u := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
  have hνδ : d.δ ≤ ν := by
    conv_lhs => rw [← mul_one d.δ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hf) hδ.le
  have hν : 0 < ν := hδ.trans_le hνδ
  have hMassExp (k : ℕ) : -d.rate * massLevel d R s * massLevel d R (k * t.freq u) =
      -(d.rate * massLevel d R s / R) * (ν * k) := by
    dsimp only [ν, massLevel, gap]
    push_cast
    ring
  have hAtom (k : ℕ) :
      contactLaw t u s k * (ν * k) ≤ (2 / c) * Real.exp (-c * (ν * k)) := by
    have hk : 0 ≤ ν * k := by positivity
    have h := contactLaw_le_survival t hR u hs he (k := k)
    rw [hMassExp] at h
    have hb : Real.exp (-(d.rate * massLevel d R s / R) * (ν * k)) ≤
        Real.exp (-q * (ν * k)) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hqlevel) hk)
    have hlin : ν * k ≤ c⁻¹ * Real.exp (c * (ν * k)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc]
      linarith [Real.add_one_le_exp (c * (ν * k))]
    calc
      _ ≤ (2 * Real.exp (-q * (ν * k))) * (ν * k) :=
        mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hb (by norm_num))) hk
      _ ≤ (2 * Real.exp (-q * (ν * k))) * (c⁻¹ * Real.exp (c * (ν * k))) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = _ := by
        rw [show (2 * Real.exp (-q * (ν * k))) * (c⁻¹ * Real.exp (c * (ν * k))) =
          (2 / c) * (Real.exp (-q * (ν * k)) * Real.exp (c * (ν * k))) by ring, ← Real.exp_add]
        dsimp only [c]
        congr 2
        ring
  let B := (2 / c) * Real.exp (-c * ν)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsum := (hasSum_geometric_of_lt_one hρ.le hρ₁).mul_left B
  calc
    _ = ∑ k : Fin (s₀ + 1), contactLaw t u s k.val * (ν * k.val) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [ν, Nat.cast_mul]
      ring
    _ = ∑ k : Fin s₀, contactLaw t u s (k.val + 1) * (ν * (k.val + 1 : ℕ)) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, Fin.val_succ, zero_add]
    _ ≤ ∑ k : Fin s₀, B * ρ ^ k.val := by
      refine Finset.sum_le_sum fun k _ => (hAtom (k.val + 1)).trans ?_
      rw [show -c * (ν * ((k.val + 1 : ℕ) : ℝ)) = -c * ν + -c * ν * (k.val : ℝ) by
        push_cast; ring, Real.exp_add]
      rw [← mul_assoc]
      change B * Real.exp (-c * ν * (k.val : ℝ)) ≤ B * (Real.exp (-c * d.δ)) ^ k.val
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left hνδ hc.le
        have hl := mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg (α := ℝ) k.val)
        nlinarith only [hl])) hB
    _ ≤ ∑' k : ℕ, B * ρ ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => B * ρ ^ k)]
      exact hsum.summable.sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by rw [hsum.tsum_eq]; dsimp only [B, c, ν]; ring

/-- The expected stopped debit is bounded uniformly over radii and rounds,
also after weighting by any nonnegative test of the preceding prefix. -/
theorem thermalRoundStoppedDebit_weighted_bound (d : Mesh) {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ 0, ∃ R₀ > 0, ∀ {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), R₀ ≤ R →
      ∀ (r : Fin t.rounds) (w : Path t → ℝ), (∀ π, 0 ≤ w π) →
      (∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') →
      (∑ π : Path t, probability t π * (w π * thermalRoundStoppedDebit t a r π)) ≤
        C * ∑ π : Path t, probability t π * w π := by
  have hrate := d.positive.2.2.2.2.2.1
  let q := d.rate * a
  have hq : 0 < q := mul_pos hrate ha
  obtain ⟨D, hD, hpoint⟩ := contactMeanDebit_exp_decay d hq
  obtain ⟨R₀, hR₀, hord⟩ := thermalRoundAbove_ordinary_uniform d ha
  let ρ := Real.exp (-(q / 2) * d.δ)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ₁ : ρ < 1 := Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hq)) d.positive.2.1)
  let C := (d.list.card : ℝ) * ((D * ρ) * (1 - ρ)⁻¹)
  refine ⟨C, by dsimp only [C]; positivity [sub_pos.mpr hρ₁], R₀, hR₀, ?_⟩
  intro F R s₀ t hR r w hw₀ hw
  have hRpos := hR₀.trans_le hR
  let E := ∑ π : Path t, probability t π * w π
  have hE : 0 ≤ E := Finset.sum_nonneg fun π _ => mul_nonneg (path_probability_nonneg t hRpos π) (hw₀ π)
  let M (j : ℕ) := (D * ρ) * ρ ^ j
  have hM := (hasSum_geometric_of_lt_one hρ.le hρ₁).mul_left (D * ρ)
  simp only [thermalRoundStoppedDebit, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin t.slots, E * M (t.j i - 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let u := thermalRoundPort t r i
      let Y (s : ℕ) (k : Fin (s₀ + 1)) :=
        if thermalRoundAbove t a u s then d.δ * (k.val * t.freq u : ℕ) else 0
      change (∑ π : Path t, probability t π * (w π * Y (prior t π u.val) (π u))) ≤ _
      have hu : t.slots * r.val ≤ u.val := by
        simp only [u, thermalRoundPort_val]
        exact Nat.le_add_left _ _
      rw [pathProbability_contact_expectation t hRpos u w
        (fun π π' h => hw π π' fun j hj => h j (hj.trans_le hu)) Y]
      simp only [E, Finset.sum_mul, ← mul_assoc]
      refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (path_probability_nonneg t hRpos π) (hw₀ π))
      let s := prior t π u.val
      by_cases hl : thermalRoundAbove t a u s
      · obtain ⟨hs, he⟩ := hord t hR u s hl
        have hq' : q ≤ d.rate * massLevel d R s / R := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hl hrate.le
        have h := hpoint t hRpos u s hs he hq'
        have hfreq : t.freq u = t.j i := by simp only [u, Schedule.freq, thermalRoundPort_index]
        have hi : 1 ≤ t.j i := (t.whole.mapsTo (Set.mem_univ i)).2.1
        have hExp : Real.exp (-(q / 2) * (d.δ * (t.freq u : ℝ))) = ρ ^ (t.j i) := by
          dsimp only [ρ]
          rw [← Real.exp_nat_mul, hfreq]
          congr 1
          ring
        rw [hExp, ← Nat.sub_add_cancel hi, pow_succ', ← mul_assoc] at h
        simpa only [s, Y, ite_eq_left hl] using h
      · have hM₀ : 0 ≤ M (t.j i - 1) := by dsimp only [M]; positivity
        simpa only [s, Y, ite_eq_right hl, mul_zero, Finset.sum_const_zero] using hM₀
    _ ≤ E * ((d.list.card : ℝ) * ∑' j, M j) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (thermalSlots_sum_le t M hM.summable (fun _ => by dsimp only [M]; positivity)) hE
    _ = _ := by
      rw [← Finset.mul_sum]
      change E * (↑d.list.card * ∑' j, M j) = C * E
      rw [hM.tsum_eq]
      dsimp only [C]
      ring


theorem thermalRoundMass_antitone (hR : 0 < R) (r : Fin t.rounds) (π : Path t) :
    Antitone (thermalRoundMass t r π) := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (prior_antitone t π (Nat.add_le_add_left hij _)))
      (div_pos d.positive.2.1 hR).le) hR.le

private theorem thermalRoundMass_step (hR : 0 < R) (r : Fin t.rounds) (π : Path t)
    (hπ : probability t π ≠ 0) (i : Fin t.slots) :
    let u := thermalRoundPort t r i
    thermalRoundMass t r π (i.val + 1) = thermalRoundMass t r π i.val -
      (d.δ * ((π u).val * t.freq u : ℕ)) / R ^ 2 := by
  let u := thermalRoundPort t r i
  change thermalRoundMass t r π (i.val + 1) = thermalRoundMass t r π i.val -
    (d.δ * ((π u).val * t.freq u : ℕ)) / R ^ 2
  have hb : t.slots * r.val + i.val = u.val := by simp only [u, thermalRoundPort_val, Nat.add_comm]
  have ha : t.slots * r.val + (i.val + 1) = u.val + 1 := by rw [← Nat.add_assoc, hb]
  have hpos : contactLaw t u (prior t π u.val) (π u).val ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hπ u (Finset.mem_univ u)
  have hsup := contactLaw_support t u hpos
  simp only [thermalRoundMass, ha, hb, prior_succ t π u, massLevel, gap, Nat.cast_sub hsup]
  field_simp [hR.ne']

private theorem thermalRoundAbove_eq (a : ℝ) (r : Fin t.rounds) (π : Path t) (i : Fin t.slots) :
    thermalRoundAbove t a (thermalRoundPort t r i) (prior t π (thermalRoundPort t r i).val) ↔
      a ≤ thermalRoundMass t r π i.val := by
  simp only [thermalRoundAbove, thermalRoundMass, thermalRoundPort_val, Nat.add_comm]

/-- If the stopped debit is smaller than the reserve above the floor, no
slot exits, and every intermediate mass differs from its starting value by
at most that debit in normalized units. -/
theorem thermalRoundMass_control_of_stoppedDebit (hR : 0 < R) (r : Fin t.rounds) (π : Path t)
    (hπ : probability t π ≠ 0) {a ξ : ℝ}
    (hstart : a + ξ ≤ thermalRoundMass t r π 0)
    (hbudget : thermalRoundStoppedDebit t a r π / R ^ 2 < ξ) :
    ∀ m ≤ t.slots, a ≤ thermalRoundMass t r π m ∧
      |thermalRoundMass t r π m - thermalRoundMass t r π 0| ≤
        thermalRoundStoppedDebit t a r π / R ^ 2 := by
  let debit (i : Fin t.slots) :=
    let u := thermalRoundPort t r i
    if thermalRoundAbove t a u (prior t π u.val) then d.δ * ((π u).val * t.freq u : ℕ) else 0
  let C (m : ℕ) := ∑ j ∈ Finset.range m, if hj : j < t.slots then debit ⟨j, hj⟩ else 0
  have hC : C t.slots = thermalRoundStoppedDebit t a r π := by
    dsimp only [C, thermalRoundStoppedDebit, debit]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dite_eq_left i.isLt]
  have hdebit (i : Fin t.slots) : 0 ≤ debit i := by
    dsimp only [debit]
    split_ifs
    · exact mul_nonneg d.positive.2.1.le (Nat.cast_nonneg _)
    · exact le_rfl
  have hCle (m : ℕ) (hm : m ≤ t.slots) : C m ≤ thermalRoundStoppedDebit t a r π := by
    rw [← hC]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hm)
      (fun j _ _ => by split_ifs; exact hdebit _; exact le_rfl)
  have hCFloor (m : ℕ) (hm : m ≤ t.slots) :
      a ≤ thermalRoundMass t r π 0 - C m / R ^ 2 := by
    have h := (div_le_div_of_nonneg_right (hCle m hm) (sq_nonneg R)).trans_lt hbudget
    linarith only [hstart, h]
  have hIdentity (m : ℕ) (hm : m ≤ t.slots) :
      thermalRoundMass t r π m = thermalRoundMass t r π 0 - C m / R ^ 2 := by
    induction m with
    | zero => simp [C]
    | succ m ih =>
      have hm' : m < t.slots := hm
      let i : Fin t.slots := ⟨m, hm'⟩
      have he := ih hm'.le
      have hgood : a ≤ thermalRoundMass t r π i.val := by
        change a ≤ thermalRoundMass t r π m
        rw [he]
        exact hCFloor m hm'.le
      have hactive := (thermalRoundAbove_eq t a r π i).mpr hgood
      have hCs : C (m + 1) = C m + debit i := by
        dsimp only [C, i]
        rw [Finset.sum_range_succ, dite_eq_left hm']
      rw [hCs]
      change thermalRoundMass t r π (i.val + 1) = thermalRoundMass t r π 0 - (C i.val + debit i) / R ^ 2
      rw [thermalRoundMass_step t hR r π hπ i]
      change thermalRoundMass t r π m - _ = _
      rw [he]
      dsimp only [debit]
      rw [ite_eq_left hactive, add_div]
      ring
  intro m hm
  refine ⟨(hIdentity m hm) ▸ hCFloor m hm, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (thermalRoundMass_antitone t hR r π (Nat.zero_le _))), hIdentity m hm]
  calc
    _ = C m / R ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hCle m hm) (sq_nonneg R)


/-- When all slot masses are close to the common starting mass, the sum of
the modal covariance errors is uniformly small. The finite head uses compact
uniform continuity and the remaining frequencies use a geometric majorant. -/
theorem thermalRoundModalCovariance_uniformChange (d : Mesh) (F : Barrier)
    {a b : ℝ} (ha : 0 < a) (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀) {x : ℝ}, x ∈ Icc a b →
      ∀ y : Fin t.slots → ℝ, (∀ i, y i ∈ Icc a b ∧ |y i - x| < η) →
      ∑ i : Fin t.slots, |thermalProjectedCovarianceModal d F A B (y i) (t.line i) (t.j i - 1) -
        thermalProjectedCovarianceModal d F A B x (t.line i) (t.j i - 1)| ≤ ε := by
  obtain ⟨D, hD, ρ, hρ, hDom⟩ := thermalProjectedCovarianceModal_decay d ha A B
  let K := (d.list.card : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let G (J : ℕ) := (K * (2 * D * ρ * (1 - ρ)⁻¹)) * ρ ^ J
  have hGt : Tendsto G atTop (𝓝 0) := by
    simpa only [G, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul (K * (2 * D * ρ * (1 - ρ)⁻¹))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hGt.eventually (gt_mem_nhds (half_pos hε)))
  let θ := (ε / 2) / (1 + K * J)
  have hden : 0 < 1 + K * (J : ℝ) := by positivity
  have hθ : 0 < θ := div_pos (half_pos hε) hden
  let modes := d.list ×ˢ Finset.range J
  let M (p : ModeIndex × ℕ) (x : ℝ) := thermalProjectedCovarianceModal d F A B x p.1 p.2
  have hMode (p : ModeIndex × ℕ) :
      ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |y - x| < η → |M p y - M p x| < θ := by
    have hc := (thermalProjectedCovarianceModal_continuousOn d F A B p.1 p.2).mono
      (show Icc a b ⊆ Ioi 0 from fun _ hx => ha.trans_le hx.1)
    obtain ⟨η₀, hη₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hc) θ hθ
    have hnear : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η < η₀ := (nhdsWithin_le_nhds (s := Ioi 0))
      (gt_mem_nhds hη₀)
    filter_upwards [hnear] with η hη x hx y hy hdist
    simpa only [M, Real.dist_eq] using hmod y hy x hx
      (show dist y x < η₀ by rw [Real.dist_eq]; exact hdist.trans hη)
  have hAll := (eventually_all_finset modes).mpr (fun p _ => hMode p)
  have hηpos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < η := eventually_mem_nhdsWithin
  obtain ⟨η, hη, hmod⟩ := (hηpos.and hAll).exists
  refine ⟨η, hη, ?_⟩
  intro R s₀ t x hx y hy
  let H (j : ℕ) := if j < J then θ else 0
  let T (j : ℕ) := if J ≤ j then 2 * D * ρ ^ (j + 1) else 0
  have hH₀ (j : ℕ) : 0 ≤ H j := by dsimp only [H]; split_ifs <;> positivity
  have hT₀ (j : ℕ) : 0 ≤ T j := by dsimp only [T]; split_ifs <;> positivity [hρ.1]
  have hHsupp (j : ℕ) (hj : j ∉ Finset.range J) : H j = 0 :=
    ite_eq_right (fun h => hj (Finset.mem_range.mpr h))
  have hHs : Summable H := summable_of_ne_finset_zero hHsupp
  have hHsum : ∑' j, H j = (J : ℝ) * θ := by
    rw [tsum_eq_sum hHsupp]
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_left (Finset.mem_range.mp hj))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hg := hasSum_geometric_of_lt_one hρ.1.le hρ.2
  have hTs : Summable T := ((hg.mul_left (2 * D * ρ)).summable).of_nonneg_of_le hT₀ fun j => by
    dsimp only [T]
    split_ifs
    · rw [pow_succ']; ring_nf; exact le_rfl
    · positivity [hρ.1]
  have hTsum : ∑' j, T j = (2 * D * ρ ^ (J + 1)) * (1 - ρ)⁻¹ := by
    rw [← hTs.sum_add_tsum_nat_add J]
    have hpre : (∑ j ∈ Finset.range J, T j) = 0 :=
      Finset.sum_eq_zero fun j hj => ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj))
    rw [hpre, zero_add]
    have htail (j : ℕ) : T (j + J) = (2 * D * ρ ^ (J + 1)) * ρ ^ j := by
      dsimp only [T]
      rw [ite_eq_left (Nat.le_add_left _ _), show j + J + 1 = J + 1 + j by omega, pow_add]
      ring
    simp_rw [htail]
    exact (hg.mul_left (2 * D * ρ ^ (J + 1))).tsum_eq
  have hHbudget : K * ((J : ℝ) * θ) ≤ ε / 2 := by
    rw [← mul_assoc]
    calc
      _ ≤ (1 + K * J) * θ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hθ.le
      _ = _ := mul_div_cancel₀ _ hden.ne'
  have hTbudget : K * (∑' j, T j) < ε / 2 := by
    rw [hTsum]
    have h := hJ J le_rfl
    convert h using 1
    dsimp only [G]
    rw [pow_succ]
    ring
  have hSlot (i : Fin t.slots) :
      |M (t.line i, t.j i - 1) (y i) - M (t.line i, t.j i - 1) x| ≤ H (t.j i - 1) + T (t.j i - 1) := by
    let j := t.j i - 1
    by_cases hj : j < J
    · have hi : (t.line i, j) ∈ modes :=
        Finset.mem_product.mpr ⟨(t.whole.mapsTo (Set.mem_univ i)).1, Finset.mem_range.mpr hj⟩
      have h := hmod (t.line i, j) hi x hx (y i) (hy i).1 (hy i).2
      exact h.le.trans (le_add_of_nonneg_right (hT₀ j)) |> fun hb => by
        rwa [show H j = θ from ite_eq_left hj]
    · have hY := hDom F (t.line i) j (hy i).1.1
      have hX := hDom F (t.line i) j hx.1
      change |M (t.line i, j) (y i) - M (t.line i, j) x| ≤ H j + T j
      rw [show T j = 2 * D * ρ ^ (j + 1) from ite_eq_left (Nat.le_of_not_gt hj)]
      calc
        _ ≤ M (t.line i, j) (y i) + M (t.line i, j) x := by
          have hY₀ : 0 ≤ M (t.line i, j) (y i) := hY.1
          have hX₀ : 0 ≤ M (t.line i, j) x := hX.1
          simpa only [abs_of_nonneg hY₀, abs_of_nonneg hX₀] using abs_sub (M (t.line i, j) (y i)) (M (t.line i, j) x)
        _ ≤ D * ρ ^ (j + 1) + D * ρ ^ (j + 1) := add_le_add hY.2 hX.2
        _ = 2 * D * ρ ^ (j + 1) := by ring
        _ ≤ _ := le_add_of_nonneg_left (hH₀ j)
  refine (Finset.sum_le_sum fun i _ => hSlot i).trans ?_
  rw [Finset.sum_add_distrib]
  have hHS := thermalSlots_sum_le t H hHs hH₀
  have hTS := thermalSlots_sum_le t T hTs hT₀
  rw [hHsum] at hHS
  exact (add_le_add hHS hTS).trans (by linarith only [hHbudget, hTbudget])


private theorem thermalRound_abs_weighted_difference_le {ι : Type*} [Fintype ι]
    (w X Y : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |(∑ i, w i * X i) - ∑ i, w i * Y i| ≤ ∑ i, w i * |X i - Y i| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]

/-- The conditional covariance of the actual stopped round martingale,
projected in direction (A,B), agrees with the full thermal covariance frozen
at the preceding prefix's mass. The error is uniform over the round, radius,
and nonnegative tests of that prefix supported on the smaller mass band. -/
theorem thermalRoundCenteredProjection_startCovariance_uniform (d : Mesh) (F : Barrier)
    {a b B₀ : ℝ} (ha : 0 < a) (hab : a < b) (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), R₀ ≤ R →
      ∀ (r : Fin t.rounds) (w : Path t → ℝ), (∀ π, 0 ≤ w π) →
      (∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') →
      (∀ π, w π ≠ 0 → thermalRoundMass t r π 0 ∈ Icc b B₀) →
      |(∑ π : Path t, probability t π * (w π *
          thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π ^ 2)) -
        (∑ π : Path t, probability t π * (w π *
          (τ₀ d * thermalProjectedCovarianceRate d F A B (thermalRoundMass t r π 0))))| ≤
        ε * ∑ π : Path t, probability t π * w π := by
  let e := ε / 4
  have he : 0 < e := div_pos hε (by norm_num)
  obtain ⟨R₁, hR₁, hParent⟩ := thermalRoundCenteredProjection_thermal_uniform d ha A B he
  obtain ⟨R₂, _, hOrd⟩ := thermalRoundAbove_ordinary_uniform d ha
  obtain ⟨L, hL, R₃, _, hDebit⟩ := thermalRoundStoppedDebit_weighted_bound d ha
  obtain ⟨η, hη, hChange⟩ := thermalRoundModalCovariance_uniformChange d F (b := B₀) ha A B he
  let ξ := min η (b - a)
  have hξ : 0 < ξ := lt_min hη (sub_pos.mpr hab)
  obtain ⟨D, hD, ρ, hρ, hModal⟩ := thermalProjectedCovarianceModal_decay d ha A B
  obtain ⟨T, _, σ, hσ, hTrunc⟩ := thermalProjectedCovarianceRate_truncation d ha A B
  let C := (d.list.card : ℝ) * ((D * ρ) * (1 - ρ)⁻¹)
  have hC : 0 ≤ C := by dsimp only [C]; positivity [hρ.1, sub_pos.mpr hρ.2]
  let δ := (2 * C) / ξ
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hdec : Tendsto (fun R : ℝ => (δ * L) / R ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hpow).const_mul (δ * L)
  have htrunc : Tendsto (fun R : ℝ => T * σ ^ jMax d R) atTop (𝓝 0) := by
    have ht := jMax_geometric_rapid d hσ.1 hσ.2 0
    simp only [Real.rpow_zero, one_mul] at ht
    simpa only [mul_zero] using ht.const_mul T
  have hev : ∀ᶠ R : ℝ in atTop, R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R ∧
      (δ * L) / R ^ 2 < e ∧ T * σ ^ jMax d R < e := by
    filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop R₂, eventually_ge_atTop R₃,
      hdec.eventually (gt_mem_nhds he), htrunc.eventually (gt_mem_nhds he)] with R h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hev
  refine ⟨max R₁ R₀, hR₁.trans_le (le_max_left _ _), ?_⟩
  intro R s₀ t hR r w hw₀ hw hBand
  obtain ⟨h₁, h₂, h₃, hBad, hTail⟩ := hR₀ R ((le_max_right _ _).trans hR)
  have hRpos := hR₁.trans_le h₁
  let W (π : Path t) := probability t π * w π
  have hW (π : Path t) : 0 ≤ W π := mul_nonneg (path_probability_nonneg t hRpos π) (hw₀ π)
  let E := ∑ π : Path t, W π
  have hE : 0 ≤ E := Finset.sum_nonneg fun π _ => hW π
  let V (i : Fin t.slots) (x : ℝ) := thermalProjectedCovarianceModal d F A B x (t.line i) (t.j i - 1)
  let x (π : Path t) (i : ℕ) := thermalRoundMass t r π i
  let X (π : Path t) := ∑ i : Fin t.slots, if a ≤ x π i.val then V i (x π i.val) else 0
  let Y (π : Path t) := ∑ i : Fin t.slots, V i (x π 0)
  let Z (π : Path t) := τ₀ d * thermalProjectedCovarianceRate d F A B (x π 0)
  let S (π : Path t) := thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π ^ 2
  let Q (π : Path t) := thermalRoundStoppedDebit t a r π
  have hLive (u : t.Port) (s : ℕ) (hs : thermalRoundAbove t a u s) :
      s ≠ 0 ∧ ¬ exception t u s ∧ a ≤ massLevel d R s / R :=
    ⟨(hOrd t h₂ u s hs).1, (hOrd t h₂ u s hs).2, hs⟩
  have hSX : |(∑ π : Path t, W π * S π) - ∑ π : Path t, W π * X π| ≤ e * E := by
    have h := hParent t h₁ r (thermalRoundAbove t a) hLive w hw₀ hw
    simpa only [W, S, X, V, E, x, thermalRoundAbove, thermalRoundMass, Schedule.lineAt, Schedule.freq,
      thermalRoundPort_index, thermalRoundPort_val, Nat.add_comm, mul_assoc] using h
  have hSum (y : Fin t.slots → ℝ) (keep : Fin t.slots → Prop)
      (hy : ∀ i, keep i → a ≤ y i) :
      0 ≤ (∑ i : Fin t.slots, if keep i then V i (y i) else 0) ∧
        (∑ i : Fin t.slots, if keep i then V i (y i) else 0) ≤ C := by
    let M (j : ℕ) := (D * ρ) * ρ ^ j
    have hM₀ (j : ℕ) : 0 ≤ M j := by dsimp only [M]; positivity [hρ.1]
    have hM := (hasSum_geometric_of_lt_one hρ.1.le hρ.2).mul_left (D * ρ)
    have hloc (i : Fin t.slots) : 0 ≤ (if keep i then V i (y i) else 0) ∧
        (if keep i then V i (y i) else 0) ≤ M (t.j i - 1) := by
      by_cases hk : keep i
      · have h := hModal F (t.line i) (t.j i - 1) (hy i hk)
        rw [ite_eq_left hk]
        refine ⟨h.1, h.2.trans_eq ?_⟩
        dsimp only [M]
        rw [pow_succ', ← mul_assoc]
      · simp only [ite_eq_right hk, le_rfl, hM₀, and_self]
    refine ⟨Finset.sum_nonneg fun i _ => (hloc i).1, ?_⟩
    refine ((Finset.sum_le_sum fun i _ => (hloc i).2).trans
      (thermalSlots_sum_le t M hM.summable hM₀)).trans_eq ?_
    rw [hM.tsum_eq]
  have hXYpoint (π : Path t) :
      W π * |X π - Y π| ≤ W π * (e + δ * Q π / R ^ 2) := by
    by_cases hWzero : W π = 0
    · simp only [hWzero, zero_mul, le_rfl]
    have hπ : probability t π ≠ 0 := (mul_ne_zero_iff.mp hWzero).1
    have hπw : w π ≠ 0 := (mul_ne_zero_iff.mp hWzero).2
    have hXstart := hBand π hπw
    have hXband : x π 0 ∈ Icc a B₀ := ⟨hab.le.trans hXstart.1, hXstart.2⟩
    have hreserve : a + ξ ≤ x π 0 := by
      have hξa : ξ ≤ b - a := min_le_right _ _
      linarith only [hξa, hXstart.1]
    have hQ₀ : 0 ≤ Q π := thermalRoundStoppedDebit_nonneg t a r π
    have hsmall₀ : 0 ≤ δ * Q π / R ^ 2 := by positivity
    apply mul_le_mul_of_nonneg_left _ (hW π)
    by_cases hsmall : Q π / R ^ 2 < ξ
    · have h := thermalRoundMass_control_of_stoppedDebit t hRpos r π hπ hreserve hsmall
      have hgood (i : Fin t.slots) : x π i.val ∈ Icc a B₀ ∧ |x π i.val - x π 0| < η := by
        refine ⟨⟨(h i.val i.isLt.le).1, ?_⟩, ?_⟩
        · exact (thermalRoundMass_antitone t hRpos r π (Nat.zero_le _)).trans hXband.2
        · exact ((h i.val i.isLt.le).2.trans_lt hsmall).trans_le (min_le_left _ _)
      have hXs : X π = ∑ i : Fin t.slots, V i (x π i.val) :=
        Finset.sum_congr rfl fun i _ => ite_eq_left (hgood i).1.1
      rw [hXs]
      dsimp only [Y]
      rw [← Finset.sum_sub_distrib]
      exact ((Finset.abs_sum_le_sum_abs _ _).trans
        (hChange t hXband (fun i : Fin t.slots => x π i.val) hgood)).trans (le_add_of_nonneg_right hsmall₀)
    · have hX := hSum (fun i : Fin t.slots => x π i.val) (fun i => a ≤ x π i.val) (fun _ h => h)
      have hY := hSum (fun _ : Fin t.slots => x π 0) (fun _ => True) (fun _ _ => hXband.1)
      have hY' : 0 ≤ Y π ∧ Y π ≤ C := by simpa only [Y, ite_true] using hY
      have hX' : 0 ≤ X π ∧ X π ≤ C := hX
      have hbad : ξ ≤ Q π / R ^ 2 := le_of_not_gt hsmall
      have hδξ : δ * ξ = 2 * C := div_mul_cancel₀ _ hξ.ne'
      have h2C : 2 * C ≤ δ * Q π / R ^ 2 := by
        simpa only [hδξ, ← mul_div_assoc] using mul_le_mul_of_nonneg_left hbad hδ
      calc
        _ ≤ X π + Y π := by
          simpa only [abs_of_nonneg hX'.1, abs_of_nonneg hY'.1] using abs_sub (X π) (Y π)
        _ ≤ 2 * C := by linarith only [hX'.2, hY'.2]
        _ ≤ _ := h2C.trans (le_add_of_nonneg_left he.le)
  have hWeightedDebit : (∑ π : Path t, W π * Q π) ≤ L * E := by
    simpa only [W, Q, E, mul_assoc] using hDebit t h₃ r w hw₀ hw
  have hXY : |(∑ π : Path t, W π * X π) - ∑ π : Path t, W π * Y π| ≤ (e + e) * E := by
    refine (thermalRound_abs_weighted_difference_le W X Y hW).trans ?_
    calc
      _ ≤ ∑ π : Path t, W π * (e + δ * Q π / R ^ 2) := Finset.sum_le_sum fun π _ => hXYpoint π
      _ = e * E + (δ / R ^ 2) * ∑ π : Path t, W π * Q π := by
        dsimp only [E]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun π _ => by ring
      _ ≤ e * E + ((δ * L) / R ^ 2) * E := by
        have h := mul_le_mul_of_nonneg_left hWeightedDebit (div_nonneg hδ (sq_nonneg R))
        rw [show δ / R ^ 2 * (L * E) = (δ * L) / R ^ 2 * E by ring] at h
        exact add_le_add le_rfl h
      _ ≤ (e + e) * E := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hBad.le hE)
  have hYZ : |(∑ π : Path t, W π * Y π) - ∑ π : Path t, W π * Z π| ≤ e * E := by
    refine (thermalRound_abs_weighted_difference_le W Y Z hW).trans ?_
    rw [show e * E = ∑ π : Path t, W π * e by dsimp only [E]; rw [← Finset.sum_mul, mul_comm e]]
    refine Finset.sum_le_sum fun π _ => ?_
    by_cases hWzero : W π = 0
    · simp only [hWzero, zero_mul, le_rfl]
    have hπw : w π ≠ 0 := (mul_ne_zero_iff.mp hWzero).2
    have hYeq : Y π = ∑ a' ∈ d.list, ∑ j ∈ Finset.range (jMax d R),
          thermalProjectedCovarianceModal d F A B (x π 0) a' j :=
      thermalSlots_sum t (thermalProjectedCovarianceModal d F A B (x π 0))
    have h := hTrunc F (hab.le.trans (hBand π hπw).1) (jMax d R)
    apply mul_le_mul_of_nonneg_left _ (hW π)
    rw [abs_sub_comm, hYeq]
    exact h.trans hTail.le
  have h1 := (abs_sub_le (∑ π : Path t, W π * S π) (∑ π : Path t, W π * X π)
    (∑ π : Path t, W π * Z π)).trans
      (add_le_add hSX ((abs_sub_le (∑ π : Path t, W π * X π) (∑ π : Path t, W π * Y π)
        (∑ π : Path t, W π * Z π)).trans (add_le_add hXY hYZ)))
  have hResult : |(∑ π : Path t, W π * S π) - ∑ π : Path t, W π * Z π| ≤ ε * E :=
    h1.trans_eq (by dsimp only [e]; ring)
  simpa only [W, S, Z, E, x, mul_assoc] using hResult


/-- The indicator of the actual history through the boundary preceding the
round. It fixes the occupations of precisely the ports before that boundary. -/
def thermalRoundPrefixIndicator (r : Fin t.rounds) (π₀ π : Path t) : ℝ :=
  if ∀ j : t.Port, j.val < t.slots * r.val → π j = π₀ j then 1 else 0

/-- Conditional on the actual preceding prefix of a positive-weight path,
the stopped projected martingale sum has mean zero and variance approaching
the full thermal covariance at that prefix's normalized mass. -/
theorem thermalRoundCenteredProjection_prefixCovariance_uniform (d : Mesh) (F : Barrier)
    {a b B₀ : ℝ} (ha : 0 < a) (hab : a < b) (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), R₀ ≤ R →
      ∀ (r : Fin t.rounds) (π₀ : Path t), probability t π₀ ≠ 0 →
      thermalRoundMass t r π₀ 0 ∈ Icc b B₀ →
      let W (π : Path t) := probability t π * thermalRoundPrefixIndicator t r π₀ π
      let total := ∑ π : Path t, W π
      let Y (π : Path t) := thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π
      0 < total ∧ (∑ π : Path t, W π * Y π) / total = 0 ∧
        |(∑ π : Path t, W π * Y π ^ 2) / total -
          τ₀ d * thermalProjectedCovarianceRate d F A B (thermalRoundMass t r π₀ 0)| ≤ ε := by
  obtain ⟨R₀, hR₀, hfreeze⟩ := thermalRoundCenteredProjection_startCovariance_uniform d F ha hab A B hε
  refine ⟨R₀, hR₀, ?_⟩
  intro R s₀ t hR r π₀ hπ₀ hband
  let w := thermalRoundPrefixIndicator t r π₀
  let W (π : Path t) := probability t π * w π
  let total := ∑ π : Path t, W π
  let Y (π : Path t) := thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π
  let Z (π : Path t) := τ₀ d * thermalProjectedCovarianceRate d F A B (thermalRoundMass t r π 0)
  have hRpos := hR₀.trans_le hR
  have hw₀ (π : Path t) : 0 ≤ w π := by
    dsimp only [w, thermalRoundPrefixIndicator]
    split_ifs <;> norm_num
  have hw (π π' : Path t) (h : ∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) : w π = w π' := by
    have he : (∀ j : t.Port, j.val < t.slots * r.val → π j = π₀ j) ↔
        (∀ j : t.Port, j.val < t.slots * r.val → π' j = π₀ j) :=
      ⟨fun hp j hj => (h j hj).symm.trans (hp j hj), fun hp j hj => (h j hj).trans (hp j hj)⟩
    dsimp only [w, thermalRoundPrefixIndicator]
    exact if_congr he rfl rfl
  have hMass (π : Path t) (hπ : w π ≠ 0) : thermalRoundMass t r π 0 = thermalRoundMass t r π₀ 0 := by
    have hPrefix : ∀ j : t.Port, j.val < t.slots * r.val → π j = π₀ j := by
      by_contra hn
      exact hπ (ite_eq_right hn)
    simp only [thermalRoundMass, Nat.add_zero, prior_eq_of_prefix_agrees t hPrefix]
  have hW₀ (π : Path t) : 0 ≤ W π := mul_nonneg (path_probability_nonneg t hRpos π) (hw₀ π)
  have hW₁ : W π₀ = probability t π₀ := by
    simp only [W, w, thermalRoundPrefixIndicator, implies_true, ite_true, mul_one]
  have hTotal : 0 < total :=
    (lt_of_le_of_ne (hW₀ π₀) (by rw [hW₁]; exact hπ₀.symm)).trans_le
      (Finset.single_le_sum (fun π _ => hW₀ π) (Finset.mem_univ π₀))
  have hMean : (∑ π : Path t, W π * Y π) = 0 := by
    simpa only [W, Y, mul_assoc] using
      thermalRoundCenteredProjection_weighted_mean_zero t hRpos A B (thermalRoundAbove t a)
        r Finset.univ w hw
  have hvar := hfreeze t hR r w hw₀ hw (fun π hπ => hMass π hπ ▸ hband)
  have hZconst : (∑ π : Path t, W π * Z π) = total * Z π₀ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hp : w π = 0
    · simp only [W, hp, mul_zero, zero_mul]
    · simp only [Z, hMass π hp]
  change 0 < total ∧ (∑ π : Path t, W π * Y π) / total = 0 ∧
    |(∑ π : Path t, W π * Y π ^ 2) / total - Z π₀| ≤ ε
  refine ⟨hTotal, by rw [hMean, zero_div], ?_⟩
  have hvar' : |(∑ π : Path t, W π * Y π ^ 2) - ∑ π : Path t, W π * Z π| ≤ ε * total := by
    simpa only [W, Y, Z, total, mul_assoc] using hvar
  rw [hZconst] at hvar'
  rw [show (∑ π : Path t, W π * Y π ^ 2) / total - Z π₀ =
      ((∑ π : Path t, W π * Y π ^ 2) - total * Z π₀) / total by
      rw [sub_div, mul_comm total, mul_div_cancel_right₀ _ hTotal.ne'],
    abs_div, abs_of_nonneg hTotal.le]
  exact (div_le_iff₀ hTotal).mpr hvar'

end QG.Scalar.Records
