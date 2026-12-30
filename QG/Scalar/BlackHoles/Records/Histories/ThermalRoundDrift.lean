import QG.Scalar.BlackHoles.Records.Histories.ThermalRoundStart
import QG.Scalar.BlackHoles.Records.Histories.ThermalEntropyQuadrature

/-! Predictable projected drift and restoration of the stopped round covariance. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem pow_mul_exp_neg_le {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (n : ℕ) :
    y ^ n * Real.exp (-(c * y)) ≤ (n.factorial : ℝ) / c ^ n := by
  have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp (c * y) (by positivity) n)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-(c * y)))
  rw [mul_pow, mul_assoc, mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    at h'
  exact (le_div_iff₀ (pow_pos hc _)).mpr (by simpa only [mul_comm] using h')

private theorem exp_scaled_le {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    Real.exp (-(c * R ^ 2)) ≤ c⁻¹ / R ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_div, mul_comm] using
    pow_mul_exp_neg_le hc (sq_nonneg R) 1

private theorem level_le_scale {M : ℝ} (hR : 0 < R) {s : ℕ}
    (hM : massLevel d R s / R ≤ M) : (s : ℝ) ≤ (M / d.δ) * R ^ 2 := by
  rw [show M / d.δ * R ^ 2 = M * R ^ 2 / d.δ by ring]
  apply (le_div_iff₀ d.positive.2.1).mpr
  have he : massLevel d R s / R = (s : ℝ) * d.δ / R ^ 2 := by
    unfold massLevel gap
    ring
  rw [he] at hM
  calc
    _ ≤ M * R ^ 2 := (div_le_iff₀ (sq_pos_of_pos hR)).mp hM
    _ = _ := by ring

private theorem log_alphabet_le {M : ℝ} (hR₁ : 1 ≤ R) (hM : 0 ≤ M)
    (hcap : massLevel d R s₀ / R ≤ M) :
    Real.log (s₀ + 1 : ℝ) ≤ Real.log (1 + M / d.δ) + 2 * Real.log R := by
  have hR := zero_lt_one.trans_le hR₁
  have hδ := d.positive.2.1
  have hR₂ := sq_pos_of_pos hR
  have hR₂₁ : 1 ≤ R ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR₁ 2
  have h : (s₀ + 1 : ℝ) ≤ (1 + M / d.δ) * R ^ 2 :=
    (add_le_add (level_le_scale hR hcap) hR₂₁).trans_eq (by ring)
  refine (Real.log_le_log (by positivity) h).trans_eq ?_
  rw [Real.log_mul (by positivity : (1 + M / d.δ) ≠ 0) hR₂.ne', Real.log_pow]
  norm_num

private theorem frequency_le_log_sq (u : t.Port) :
    d.δ * (t.freq u : ℝ) ≤ (Real.log R) ^ 2 := by
  have hδ := d.positive.2.1
  have hu := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.2
  have hj : (jMax d R : ℝ) ≤ (Real.log R) ^ 2 / d.δ := by
    unfold jMax
    exact Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le)
  calc
    _ ≤ (jMax d R : ℝ) * d.δ := by
      rw [mul_comm d.δ]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hδ.le
    _ ≤ _ := (le_div_iff₀ hδ).mp hj

theorem contact_ordinary_eventually (d : Mesh) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ {F s₀} (t : Schedule F d R s₀) u s,
      thermalRoundAbove t a u s → s ≠ 0 ∧ ¬ exception t u s := by
  have hr := d.positive.2.2.2.2.2.1
  filter_upwards [eventually_ge_atTop (max a⁻¹ (d.rate * a)⁻¹)] with R hR F s₀ t u s hs
  have hp := (inv_pos.mpr ha).trans_le ((le_max_left _ _).trans hR)
  have hm : a * R ≤ massLevel d R s := (le_div_iff₀ hp).mp hs
  have h₁ : 1 ≤ massLevel d R s := by
    calc
      _ = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ a * R := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hR) ha.le
      _ ≤ _ := hm
  have h₂ : 1 ≤ d.rate * massLevel d R s := by
    calc
      _ = (d.rate * a) * (d.rate * a)⁻¹ := (mul_inv_cancel₀ (mul_pos hr ha).ne').symm
      _ ≤ (d.rate * a) * R :=
        mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR) (by positivity)
      _ = d.rate * (a * R) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hr.le
  have hd : 2 ≤ D d R s := by
    apply Nat.le_floor
    have h := mul_le_mul h₂ h₁ zero_le_one (zero_le_one.trans h₂)
    rw [one_mul, mul_assoc, ← pow_two] at h
    change (2 : ℝ) ≤ Real.exp (d.rate * massLevel d R s ^ 2)
    linarith only [h, Real.add_one_le_exp (d.rate * massLevel d R s ^ 2)]
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz, zeroLevel] at hd
    omega
  · intro he
    rw [he.2.2.2] at hd
    omega

theorem contact_debit_mean_error (d : Mesh) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K ≥ 0, ∀ {F R s₀} (t : Schedule F d R s₀), 1 ≤ R →
      massLevel d R s₀ / R ≤ M → ∀ (u : t.Port) (s : ℕ), s ≤ s₀ →
      s ≠ 0 → ¬ exception t u s → a ≤ massLevel d R s / R →
      |(∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactLevelIncrement t d.δ u s k) -
        frozenThermalContact t (massLevel d R s / R) u| ≤ K / R ^ 2 := by
  obtain ⟨C, hC, hb⟩ := contactLaw_mean_occupation_thermal_uniform (d := d) ha
  have hr := d.positive.2.2.2.2.2.1
  have hδ := d.positive.2.1
  let c := d.rate * a ^ 2
  let e := d.rate * a / 2
  let T := (1 - Real.exp (-(2 * d.rate * a * d.δ)))⁻¹
  have hc : 0 < c := by dsimp only [c]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have hT : 0 ≤ T := inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))))
  refine ⟨4 * (M / d.δ) * (6 / c ^ 3) + C * (6 / e ^ 3) + T * (2 / c ^ 2),
    by positivity, ?_⟩
  intro F R s₀ t hR₁ hcap u s hss hs hx hMass
  have hR := zero_lt_one.trans_le hR₁
  have hR₂ := sq_pos_of_pos hR
  let ν := d.δ * (t.freq u : ℝ)
  let E := massLevel d R s
  have hν : 0 ≤ ν := by dsimp only [ν]; positivity
  have hνR : ν ≤ R ^ 2 := (frequency_le_log_sq t u).trans
    (pow_le_pow_left₀ (Real.log_nonneg hR₁)
      ((Real.log_le_sub_one_of_pos hR).trans (sub_le_self _ zero_le_one)) 2)
  have hsR : ((s / t.freq u : ℕ) : ℝ) ≤ (M / d.δ) * R ^ 2 :=
    (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans hss)).trans (level_le_scale hR hcap)
  have hm : a * R ≤ E := (le_div_iff₀ hR).mp hMass
  have hex : c * R ^ 2 ≤ d.rate * E ^ 2 := by
    dsimp only [c]
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ha.le hR.le) hm 2) hr.le
  have hx₁ := Real.exp_le_exp.mpr (neg_le_neg hex)
  have hx₂ : Real.exp (-(2 * d.rate * E ^ 2)) ≤ Real.exp (-(c * R ^ 2)) :=
    Real.exp_le_exp.mpr (by linarith only [hex, mul_nonneg hr.le (sq_nonneg E)])
  have hmean :
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactLevelIncrement t d.δ u s k) =
        -ν * ∑ k : Fin (s₀ + 1), (k.val : ℝ) * contactLaw t u s k.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ν, contactLevelIncrement, Nat.cast_mul]
    ring
  have hω : massLevel d R (t.freq u) = ν / R := by unfold massLevel gap ν; ring
  rw [hmean, frozenThermalContact, ← mul_sub, abs_mul, abs_neg, abs_of_nonneg hν]
  have h₃ : (R ^ 2) ^ 2 * Real.exp (-(c * R ^ 2)) ≤ (6 / c ^ 3) / R ^ 2 := by
    apply (le_div_iff₀ hR₂).mpr
    convert pow_mul_exp_neg_le hc hR₂.le 3 using 1
    · ring
    · norm_num
  have h₂ : R ^ 2 * Real.exp (-(c * R ^ 2)) ≤ (2 / c ^ 2) / R ^ 2 := by
    apply (le_div_iff₀ hR₂).mpr
    convert pow_mul_exp_neg_le hc hR₂.le 2 using 1
    · ring
    · norm_num
  have hcurv : ν ^ 3 * Real.exp (-(e * ν)) ≤ 6 / e ^ 3 := by
    convert pow_mul_exp_neg_le he hν 3 using 1; norm_num
  calc
    _ ≤ ν * (4 * (s / t.freq u : ℕ) * Real.exp (-(d.rate * E ^ 2)) +
        C * (ν / R) ^ 2 * Real.exp (-(d.rate * a * ν / 2)) +
        Real.exp (-(2 * d.rate * E ^ 2)) * T) := by
      apply mul_le_mul_of_nonneg_left _ hν
      rw [div_eq_mul_inv]
      simpa only [E, ν, hω, ← div_eq_mul_inv, T] using hb t hR u s hss hs hx hMass
    _ ≤ R ^ 2 * (4 * ((M / d.δ) * R ^ 2) * Real.exp (-(c * R ^ 2))) +
        ν * (C * (ν / R) ^ 2 * Real.exp (-(d.rate * a * ν / 2))) +
        R ^ 2 * (Real.exp (-(c * R ^ 2)) * T) := by
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add
        (mul_le_mul hνR (mul_le_mul (mul_le_mul_of_nonneg_left hsR (by norm_num))
          hx₁ (Real.exp_nonneg _) (by positivity)) (by positivity) hR₂.le) le_rfl)
        (mul_le_mul hνR (mul_le_mul_of_nonneg_right hx₂ hT) (by positivity) hR₂.le)
    _ = (4 * (M / d.δ)) * ((R ^ 2) ^ 2 * Real.exp (-(c * R ^ 2))) +
        (C / R ^ 2) * (ν ^ 3 * Real.exp (-(e * ν))) +
        T * (R ^ 2 * Real.exp (-(c * R ^ 2))) := by
      rw [show d.rate * a * ν / 2 = e * ν by unfold e; ring]
      ring
    _ ≤ _ := by
      convert add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃
        (show 0 ≤ 4 * (M / d.δ) by positivity))
        (mul_le_mul_of_nonneg_left hcurv (div_nonneg hC hR₂.le)))
        (mul_le_mul_of_nonneg_left h₂ hT) using 1; ring

private theorem contact_entropy_mean_error (d : Mesh) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ K ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F s₀} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
      ∀ u s, s ≤ s₀ → s ≠ 0 → ¬ exception t u s → a ≤ massLevel d R s / R →
      |(∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactSurprisalIncrement t u s k) -
        thermalEntropyContact t (massLevel d R s / R) u| ≤ K * (1 + Real.log R) / R ^ 2 := by
  obtain ⟨Cν, CR, cν, cR, hCν, hCR, hcν, hcR, _, hTV⟩ :=
    contactLaw_thermal_l1_compact (d := d) ha
  have hr := d.positive.2.2.2.2.2.1
  have hδ := d.positive.2.1
  let C := 1 + (Cν * (2 / cν ^ 2) + CR * cR⁻¹)
  let c := d.rate * a ^ 2
  let T := 2 / (1 - Real.exp (-(d.rate * a * d.δ)))
  let L := 4 + Real.log (1 + M / d.δ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hT : 0 ≤ T := div_nonneg (by norm_num) (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have hlogM : 0 ≤ Real.log (1 + M / d.δ) :=
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg hM hδ.le))
  have hL : 0 ≤ L := add_nonneg (by norm_num) hlogM
  refine ⟨C * L + T * c⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 C)] with R hR F s₀ t hcap u s hss hs he hm
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have hp := zero_lt_one.trans_le hR₁
  have hR₂ := sq_pos_of_pos hp
  have hCR₂ : C ≤ R ^ 2 :=
    ((le_max_right _ _).trans hR).trans (by
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hR₁ hp.le)
  let ν := d.δ * (t.freq u : ℝ)
  let η := C / R ^ 2
  have hη : 0 < η := div_pos (zero_lt_one.trans_le hC) hR₂
  have hν : 0 ≤ ν := by dsimp only [ν]; positivity
  have hdist : (∑' k, |contactLaw t u s k - contactThermalWeight t u s k|) ≤ η := by
    have hνexp : ν ^ 2 * Real.exp (-cν * ν) ≤ 2 / cν ^ 2 := by
      convert pow_mul_exp_neg_le hcν hν 2 using 1 <;> norm_num [neg_mul]
    calc
      _ ≤ Cν / R ^ 2 * (ν ^ 2 * Real.exp (-cν * ν)) + CR * Real.exp (-cR * R ^ 2) :=
        hTV t hp u s hs he hm
      _ ≤ Cν / R ^ 2 * (2 / cν ^ 2) + CR * (cR⁻¹ / R ^ 2) := add_le_add
        (mul_le_mul_of_nonneg_left hνexp (div_nonneg hCν hR₂.le))
        (mul_le_mul_of_nonneg_left (by simpa [neg_mul] using exp_scaled_le hcR hp) hCR)
      _ = (C - 1) / R ^ 2 := by unfold C; ring
      _ ≤ η := div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hR₂.le
  have hlogη : Real.log η = Real.log C - 2 * Real.log R := by
    dsimp only [η]
    rw [Real.log_div (zero_lt_one.trans_le hC).ne' hR₂.ne', Real.log_pow]
    norm_num
  have hcapa := log_alphabet_le hR₁ hM hcap
  have hlogR := Real.log_nonneg hR₁
  have hmod : 2 + Real.log (s₀ + 1 : ℝ) - Real.log η ≤ (1 + Real.log R) * L := by
    rw [hlogη]
    dsimp only [L]
    nlinarith only [hcapa, Real.log_nonneg hC, mul_nonneg hlogR hlogM]
  have hent := contactLaw_entropy_thermal_error t hp u hss hs he hη.le
    ((div_le_one hR₂).mpr hCR₂) hdist
  have hex := contactThermalEntropy_excess_le t hp u hss hs hr le_rfl ha hm
  have hfinite :
      (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactSurprisalIncrement t u s k) =
        ∑ k : Fin (s₀ + 1), entropyWeight (contactLaw t u s k.val) := by
    simp only [contactSurprisalIncrement, entropyWeight, mul_neg, neg_mul]
  rw [hfinite, thermalEntropyContact, boson, ← contactThermalEntropy_eq_nThermal t hp u hs]
  refine hent.trans ((add_le_add (mul_le_mul_of_nonneg_left hmod hη.le)
    (hex.trans (mul_le_mul_of_nonneg_left (exp_scaled_le hc hp) hT))).trans ?_)
  calc
    _ ≤ η * ((1 + Real.log R) * L) + (1 + Real.log R) * (T * (c⁻¹ / R ^ 2)) :=
      add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (by linarith))
    _ = _ := by unfold η; ring


/-- Predictable drift of the actual stopped increments in projection `(A,B)`. -/
def thermalRoundPredictableProjection (A B : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (π : Path t) : ℝ :=
  ∑ i : Fin t.slots,
    let u := thermalRoundPort t r i
    let s := prior t π u.val
    if live u s then
      ∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactCovarianceIncrement t A B u s k
    else 0

/-- Raw stopped round projection, in unscaled coordinates. -/
def thermalRoundRawProjection (A B : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (π : Path t) : ℝ :=
  ∑ i : Fin t.slots,
    let u := thermalRoundPort t r i
    let s := prior t π u.val
    if live u s then contactCovarianceIncrement t A B u s (π u) else 0

theorem thermalRoundRawProjection_eq (A B : ℝ) (live : t.Port → ℕ → Prop)
    (r : Fin t.rounds) (π : Path t) :
    thermalRoundRawProjection t A B live r π =
      thermalRoundCenteredProjection t A B live r Finset.univ π +
        thermalRoundPredictableProjection t A B live r π := by
  simp only [thermalRoundRawProjection, thermalRoundPredictableProjection,
    thermalRoundCenteredProjection, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [thermalRoundCenteredContact, contactCentered]
  split_ifs <;> ring

/-- Full projected thermal mean over one period, evaluated at a common mass. -/
def thermalRoundDriftReference (d : Mesh) (F : Barrier) (A B x : ℝ) : ℝ :=
  A * (-(τ₀ d) * drift d F x) + B * (τ₀ d * production d F x)

private def thermalModalMean (d : Mesh) (F : Barrier) (A B x : ℝ) (i : ModeIndex) (j : ℕ) : ℝ :=
  A * (-(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j) + B * boson (nThermal d F x i j)

private theorem thermalModalMean_slot (A B x : ℝ) (r : Fin t.rounds) (i : Fin t.slots) :
    thermalModalMean d F A B x (t.line i) (t.j i - 1) =
      A * frozenThermalContact t x (thermalRoundPort t r i) +
        B * thermalEntropyContact t x (thermalRoundPort t r i) := by
  have hi := (t.whole.mapsTo (Set.mem_univ i)).2.1
  simp only [thermalModalMean, frozenThermalContact, thermalEntropyContact, Schedule.freq,
    Schedule.lineAt, thermalRoundPort_index, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel]

private theorem abs_proj_sub_le (A B x y u v : ℝ) :
    |(A * x + B * y) - (A * u + B * v)| ≤ |A| * |x - u| + |B| * |y - v| := by
  rw [show (A * x + B * y) - (A * u + B * v) = A * (x - u) + B * (y - v) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])

private theorem parent_mass_le (hR : 0 < R) (π : Path t) (m : ℕ) :
    massLevel d R (prior t π m) / R ≤ massLevel d R s₀ / R :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (div_pos d.positive.2.1 hR).le) hR.le

private theorem round_slots_le (hR : 1 ≤ R) :
    (t.slots : ℝ) ≤ ((d.list.card : ℝ) / d.δ) * (1 + Real.log R) ^ 2 := by
  have hδ := d.positive.2.1
  have hj : (jMax d R : ℝ) ≤ (Real.log R) ^ 2 / d.δ := by
    unfold jMax
    exact Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le)
  rw [thermalSlots_card, Nat.cast_mul]
  calc
    _ ≤ (d.list.card : ℝ) * ((1 + Real.log R) ^ 2 / d.δ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact hj.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Real.log_nonneg hR) (le_add_of_nonneg_left zero_le_one) 2) hδ.le)
    _ = _ := by ring

private def driftErrorScale (R : ℝ) : ℝ := (1 + Real.log R) ^ 3 / R ^ 2

private theorem driftErrorScale_nonneg {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ driftErrorScale R := by
  have h := Real.log_nonneg hR
  unfold driftErrorScale
  positivity

private theorem driftErrorScale_mul_tendsto :
    Tendsto (fun R : ℝ => R * driftErrorScale R) atTop (𝓝 0) := by
  have hconst : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
  have hpow (n : ℕ) : Tendsto (fun R : ℝ => Real.log R ^ n / R) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have h := ((hconst.add ((hpow 1).const_mul 3)).add ((hpow 2).const_mul 3)).add (hpow 3)
  simp only [pow_one, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  dsimp [driftErrorScale]
  field_simp [(zero_lt_one.trans_le hR).ne']
  ring

private theorem driftErrorScale_tendsto :
    Tendsto driftErrorScale atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds driftErrorScale_mul_tendsto
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR using driftErrorScale_nonneg hR
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact le_mul_of_one_le_left (driftErrorScale_nonneg hR) hR

private def stoppedThermalMean (A B a : ℝ) (r : Fin t.rounds) (π : Path t) : ℝ :=
  ∑ i : Fin t.slots,
    let x := thermalRoundMass t r π i.val
    if a ≤ x then thermalModalMean d F A B x (t.line i) (t.j i - 1) else 0

private def frozenThermalMean (A B x : ℝ) : ℝ :=
  ∑ i : Fin t.slots, thermalModalMean d F A B x (t.line i) (t.j i - 1)

private theorem round_predictable_comparison (d : Mesh) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (A B : ℝ) :
    ∃ K ≥ 0, ∀ᶠ R : ℝ in atTop,
      ∀ {F s₀} (t : Schedule F d R s₀), massLevel d R s₀ / R ≤ M →
        ∀ (r : Fin t.rounds) (π : Path t),
          |thermalRoundPredictableProjection t A B (thermalRoundAbove t a) r π -
            stoppedThermalMean t A B a r π| ≤ K * driftErrorScale R := by
  obtain ⟨Kd, hKd, hd⟩ := contact_debit_mean_error d ha hM
  obtain ⟨Ks, hKs, hs⟩ := contact_entropy_mean_error d ha hM
  have hδ := d.positive.2.1
  let K := |A| * Kd + |B| * Ks
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨((d.list.card : ℝ) / d.δ) * K, by positivity, ?_⟩
  filter_upwards [hs, contact_ordinary_eventually d ha, eventually_ge_atTop (1 : ℝ)]
    with R hent hord hR F s₀ t hcap r π
  let η := 1 + Real.log R
  have hη : 1 ≤ η := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hR₂ : 0 < R ^ 2 := sq_pos_of_pos (zero_lt_one.trans_le hR)
  have hslot (i : Fin t.slots) :
      let u := thermalRoundPort t r i
      let s := prior t π u.val
      let x := thermalRoundMass t r π i.val
      |(if thermalRoundAbove t a u s then
        ∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactCovarianceIncrement t A B u s k
        else 0) - (if a ≤ x then thermalModalMean d F A B x (t.line i) (t.j i - 1) else 0)|
        ≤ K * η / R ^ 2 := by
    dsimp only
    have hm : thermalRoundMass t r π i.val =
        massLevel d R (prior t π (thermalRoundPort t r i).val) / R := by
      simp only [thermalRoundMass, thermalRoundPort_val, Nat.add_comm]
    rw [hm]
    unfold thermalRoundAbove
    split_ifs with hl
    · let u := thermalRoundPort t r i
      let s := prior t π u.val
      obtain ⟨hs₀, he⟩ := hord t u s hl
      have hE := hd t hR hcap u s (Nat.sub_le _ _) hs₀ he hl
      have hS := hent t hcap u s (Nat.sub_le _ _) hs₀ he hl
      rw [thermalModalMean_slot t A B _ r i]
      have hlin :
          (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactCovarianceIncrement t A B u s k) =
            A * (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactLevelIncrement t d.δ u s k) +
            B * (∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactSurprisalIncrement t u s k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold contactCovarianceIncrement
        ring
      change |(∑ k : Fin (s₀ + 1), contactLaw t u s k.val * contactCovarianceIncrement t A B u s k) -
        (A * frozenThermalContact t (massLevel d R s / R) u +
          B * thermalEntropyContact t (massLevel d R s / R) u)| ≤ _
      rw [hlin]
      apply (abs_proj_sub_le A B _ _ _ _).trans
      refine (add_le_add (mul_le_mul_of_nonneg_left hE (abs_nonneg A))
        (mul_le_mul_of_nonneg_left hS (abs_nonneg B))).trans ?_
      calc
        _ ≤ |A| * (Kd * η / R ^ 2) + |B| * (Ks * η / R ^ 2) := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (le_mul_of_one_le_right hKd hη) hR₂.le) (abs_nonneg A))
            le_rfl
        _ = _ := by dsimp only [K]; ring
    · simp only [sub_self, abs_zero]
      positivity [zero_le_one.trans hη]
  unfold thermalRoundPredictableProjection stoppedThermalMean
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin t.slots, K * η / R ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hslot i)
    _ ≤ (((d.list.card : ℝ) / d.δ) * η ^ 2) * (K * η / R ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (round_slots_le t hR) (by positivity [zero_le_one.trans hη])
    _ = _ := by unfold driftErrorScale η; ring

private theorem round_thermal_freezing (d : Mesh) (F : Barrier) {a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hbM : b ≤ M) (A B : ℝ) :
    ∃ K ≥ 0, ∀ {R s₀} (t : Schedule F d R s₀), 0 < R →
      ∀ (r : Fin t.rounds) (π : Path t), probability t π ≠ 0 →
        thermalRoundMass t r π 0 ∈ Icc b M →
        |stoppedThermalMean t A B a r π - frozenThermalMean t A B (thermalRoundMass t r π 0)| ≤
          K * (thermalRoundStoppedDebit t a r π / R ^ 2) ∧
        |stoppedThermalMean t A B a r π - frozenThermalMean t A B (thermalRoundMass t r π 0)| ≤ K := by
  have haM := hab.le.trans hbM
  obtain ⟨Le, hLe, hLe₀, hLipE⟩ := thermalSummand_lipschitz_envelope d F ha
  obtain ⟨Ls, hLs, hLs₀, hLipS⟩ := thermalProduction_lipschitz_envelope d F ha haM
  obtain ⟨Me, hMe, hMeBound⟩ := drift_series_uniform (d := d) (F := F) ha
  obtain ⟨q, hq, hq₁, Ms, hMs, hMsBound, _⟩ := thermalProduction_geometric_tail d F ha haM
  let L (j : ℕ) := |A| * Le j + |B| * Ls j
  let N (j : ℕ) := |A| * Me j + |B| * (Ms * q ^ (j + 1))
  have hL : Summable L := (hLe.mul_left _).add (hLs.mul_left _)
  have hL₀ (j : ℕ) : 0 ≤ L j := by dsimp only [L]; positivity [hLe₀ j, hLs₀ j]
  have hN : Summable N := (hMe.mul_left _).add
    ((((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le hq₁)).mul_left Ms).mul_left _)
  have hN₀ (j : ℕ) : 0 ≤ N j := by
    have h := (norm_nonneg _).trans (hMeBound monopole j le_rfl)
    dsimp only [N]
    positivity
  have hmod (i : ModeIndex) (hi : i ∈ d.list) (j : ℕ) {x : ℝ} (hx : x ∈ Icc a M) :
      |thermalModalMean d F A B x i j| ≤ N j := by
    have hE := hMeBound i j hx.1
    rw [Real.norm_eq_abs] at hE
    have hS := hMsBound i hi j hx
    rw [Real.norm_eq_abs] at hS
    unfold thermalModalMean
    apply (abs_add_le _ _).trans
    rw [abs_mul A, abs_mul B]
    apply add_le_add (mul_le_mul_of_nonneg_left _ (abs_nonneg A))
      (mul_le_mul_of_nonneg_left hS (abs_nonneg B))
    rwa [show -(d.δ * ((j : ℝ) + 1)) * nThermal d F x i j =
      -(((j : ℝ) + 1) * d.δ * nThermal d F x i j) by ring, abs_neg]
  let U := (d.list.card : ℝ) * ∑' j, N j
  let V := (d.list.card : ℝ) * ∑' j, L j
  let K := max (max V (2 * U / (b - a))) (2 * U)
  have hU : 0 ≤ U := mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hN₀)
  have hK : 0 ≤ K := (by positivity : 0 ≤ 2 * U).trans (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  intro R s₀ t hR r π hπ hband
  let x := thermalRoundMass t r π 0
  let Z := thermalRoundStoppedDebit t a r π / R ^ 2
  let f (i : Fin t.slots) (y : ℝ) := thermalModalMean d F A B y (t.line i) (t.j i - 1)
  have hx : x ∈ Icc a M := ⟨hab.le.trans hband.1, hband.2⟩
  have hUpper (k : ℕ) : thermalRoundMass t r π k ≤ M :=
    (thermalRoundMass_antitone t hR r π (Nat.zero_le _)).trans hx.2
  have hline (i : Fin t.slots) : t.line i ∈ d.list :=
    (t.whole.mapsTo (Set.mem_univ i)).1
  have hT :
      |stoppedThermalMean t A B a r π - frozenThermalMean t A B x| ≤ 2 * U := by
    apply (abs_sub _ _).trans
    have hf : |frozenThermalMean t A B x| ≤ U :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
        hmod (t.line i) (hline i) _ hx).trans (thermalSlots_sum_le t N hN hN₀))
    have hs : |stoppedThermalMean t A B a r π| ≤ U := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply (Finset.sum_le_sum (g := fun i => N (t.j i - 1)) ?_).trans
        (thermalSlots_sum_le t N hN hN₀)
      intro i _
      dsimp only
      split_ifs with hi
      · exact hmod (t.line i) (hline i) _ ⟨hi, hUpper _⟩
      · simpa only [abs_zero] using hN₀ (t.j i - 1)
    exact (add_le_add hs hf).trans_eq (by ring)
  refine ⟨?_, hT.trans (le_max_right _ _)⟩
  by_cases hZ : Z < b - a
  · have hgood := thermalRoundMass_control_of_stoppedDebit t hR r π hπ
      (show a + (b - a) ≤ x by linarith only [hband.1]) hZ
    have hZ₀ : 0 ≤ Z := (abs_nonneg _).trans (hgood 0 (Nat.zero_le _)).2
    unfold stoppedThermalMean frozenThermalMean
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i : Fin t.slots, L (t.j i - 1) * Z := by
        refine Finset.sum_le_sum fun i _ => ?_
        let y := thermalRoundMass t r π i.val
        obtain ⟨hy, hxy⟩ := hgood i.val i.isLt.le
        rw [ite_eq_left hy]
        apply (abs_proj_sub_le A B _ _ _ _).trans
        exact (add_le_add (mul_le_mul_of_nonneg_left
          ((hLipE (t.line i) (hline i) _ hy hx.1).trans
            (mul_le_mul_of_nonneg_left hxy (hLe₀ _))) (abs_nonneg A))
          (mul_le_mul_of_nonneg_left
            ((hLipS (t.line i) (hline i) _ ⟨hy, hUpper _⟩ hx).trans
              (mul_le_mul_of_nonneg_left hxy (hLs₀ _))) (abs_nonneg B))).trans_eq
          (by dsimp only [L]; ring)
      _ ≤ V * Z := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (thermalSlots_sum_le t L hL hL₀) hZ₀
      _ ≤ K * Z := mul_le_mul_of_nonneg_right
        ((le_max_left V _).trans (le_max_left _ _)) hZ₀
  · have hr : 0 < b - a := sub_pos.mpr hab
    have hZ' := le_of_not_gt hZ
    refine hT.trans ?_
    have hmul : 2 * U / (b - a) * (b - a) = 2 * U := div_mul_cancel₀ _ hr.ne'
    rw [← hmul]
    have hn : 0 ≤ 2 * U / (b - a) := by positivity
    exact (mul_le_mul_of_nonneg_left hZ' hn).trans (mul_le_mul_of_nonneg_right
      ((le_max_right V _).trans (le_max_left _ _)) (hr.le.trans hZ'))

set_option maxHeartbeats 1000000 in
private theorem entropy_frozen_rapid (d : Mesh) (F : Barrier) {a M : ℝ} (ha : 0 < a)
    (haM : a ≤ M) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀} (t : Schedule F d R s₀) {x : ℝ}, x ∈ Icc a M →
      |(∑ i : Fin t.slots, boson (nThermal d F x (t.line i) (t.j i - 1))) -
         τ₀ d * production d F x| ≤ 1 / R ^ 2 := by
  obtain ⟨q, hq, hq₁, C, hC, hpoint, htail⟩ := thermalProduction_geometric_tail d F ha haM
  let K := (d.list.card : ℝ) * (C * q / (1 - q))
  have ht := ((jMax_geometric_rapid d hq hq₁ 2).const_mul K)
  rw [mul_zero] at ht
  have ht := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with R hsmall hR s₀ t x hx
  have hR₂ := sq_pos_of_pos (zero_lt_one.trans_le hR)
  let g (i : ModeIndex) (j : ℕ) := boson (nThermal d F x i j)
  have hline (i : ModeIndex) (hi : i ∈ d.list) :
      |(∑ j ∈ Finset.range (jMax d R), g i j) - ∑' j, g i j| ≤
        C * q ^ (jMax d R + 1) / (1 - q) := by
    have hs := production_summable d F (ha.trans_le hx.1) i
    have hn : Summable (fun j => ‖g i j‖) :=
      (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le hq₁)).mul_left C)
        |>.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hpoint i hi j hx)
    rw [← hs.sum_add_tsum_nat_add (jMax d R), sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs]
    have hshift : Summable (fun j : ℕ => ‖g i (j + jMax d R)‖) :=
      (summable_nat_add_iff (jMax d R)).mpr hn
    exact (norm_tsum_le_tsum_norm hshift).trans
      (by simpa only [Nat.add_comm] using htail i hi (jMax d R) hx)
  have hτ : τ₀ d ≠ 0 := by
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  have hp : τ₀ d * production d F x = ∑ i ∈ d.list, ∑' j, g i j := by
    unfold production
    rw [← mul_div_assoc, mul_comm (τ₀ d), mul_div_cancel_right₀ _ hτ]
  rw [thermalSlots_sum t g, hp, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => hline i hi)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ]
  calc
    _ = K * q ^ jMax d R := by unfold K; ring
    _ ≤ _ := by
      apply (le_div_iff₀ hR₂).mpr
      apply le_of_lt
      convert hsmall using 1
      · rw [Real.rpow_two]
        ring

private theorem round_frozen_cutoff (d : Mesh) (F : Barrier) {a M : ℝ} (ha : 0 < a)
    (haM : a ≤ M) (A B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀} (t : Schedule F d R s₀) (_r : Fin t.rounds) {x : ℝ},
      x ∈ Icc a M →
      |frozenThermalMean t A B x - thermalRoundDriftReference d F A B x| ≤
        (|A| + |B|) / R ^ 2 := by
  filter_upwards [frozenThermalRound_error_rapid d F ha 2 (ε := 1) one_pos,
    entropy_frozen_rapid d F ha haM, eventually_ge_atTop (1 : ℝ)]
    with R hE hS hR s₀ t r x hx
  have he := hE s₀ t r x hx.1
  rw [Real.rpow_two, mul_comm] at he
  have he' := (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hR))).mpr he.le
  have hsum : frozenThermalMean t A B x =
      A * (∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) +
      B * (∑ i : Fin t.slots, boson (nThermal d F x (t.line i) (t.j i - 1))) := by
    unfold frozenThermalMean
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [thermalModalMean_slot t A B x r i]
    simp only [thermalEntropyContact, Schedule.lineAt, Schedule.freq, thermalRoundPort_index]
  rw [hsum, thermalRoundDriftReference]
  exact (abs_proj_sub_le A B _ _ _ _).trans
    ((add_le_add (mul_le_mul_of_nonneg_left he' (abs_nonneg A))
      (mul_le_mul_of_nonneg_left (hS t hx) (abs_nonneg B))).trans_eq (by ring))


/-- Actual predictable drift minus the full thermal mean at the incoming mass,
in the unscaled projection `(A,B)`. -/
def thermalRoundDriftError (A B a : ℝ) (r : Fin t.rounds) (π : Path t) : ℝ :=
  thermalRoundPredictableProjection t A B (thermalRoundAbove t a) r π -
    thermalRoundDriftReference d F A B (thermalRoundMass t r π 0)

/-- Weighted first and second absolute moments of the round drift discrepancy
under the actual path probabilities. The constants are uniform in the schedule,
radius, round, and nonnegative tests of its preceding prefix in the smaller
mass band. The initial mass cap controls the finite entropy alphabet. -/
theorem thermalRoundDriftError_weighted (d : Mesh) (F : Barrier) {a b M : ℝ}
    (ha : 0 < a) (hab : a < b) (hbM : b ≤ M) (A B : ℝ) :
    ∃ K ≥ 0, ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∀ {s₀} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → ∀ (r : Fin t.rounds) (w : Path t → ℝ),
      (∀ π, 0 ≤ w π) →
      (∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') →
      (∀ π, w π ≠ 0 → thermalRoundMass t r π 0 ∈ Icc b M) →
      let total := ∑ π : Path t, probability t π * w π
      (∑ π : Path t, (probability t π * w π) * |thermalRoundDriftError t A B a r π|) ≤
        K * ((1 + Real.log R) ^ 3 / R ^ 2) * total ∧
      (∑ π : Path t, (probability t π * w π) * thermalRoundDriftError t A B a r π ^ 2) ≤
        K * ((1 + Real.log R) ^ 3 / R ^ 2) * total := by
  have haM := hab.le.trans hbM
  obtain ⟨C, hC, hCompare⟩ := round_predictable_comparison d ha (ha.le.trans haM) A B
  obtain ⟨D, hD, hFreeze⟩ := round_thermal_freezing d F ha hab hbM A B
  obtain ⟨L, hL, R₀, _, hDebit⟩ := thermalRoundStoppedDebit_weighted_bound d ha
  let T := |A| + |B|
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  let U := C + D + T
  let K := (1 + U) * (C + T + D * L)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hle : C + T + D * L ≤ K :=
    le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hU)
  have hle₂ : U * (C + T + D * L) ≤ K :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hCompare, round_frozen_cutoff d F ha haM A B, eventually_ge_atTop R₀,
    eventually_ge_atTop (1 : ℝ), driftErrorScale_tendsto.eventually (gt_mem_nhds one_pos)]
    with R hC' hT' hR₀ hR hsmall
  refine ⟨hR, ?_⟩
  intro s₀ t hcap r w hw₀ hw hband
  have hp := zero_lt_one.trans_le hR
  let W (π : Path t) := probability t π * w π
  let total := ∑ π, W π
  let E := thermalRoundDriftError t A B a r
  let Z (π : Path t) := thermalRoundStoppedDebit t a r π / R ^ 2
  let q := driftErrorScale R
  have hq : 0 ≤ q := driftErrorScale_nonneg hR
  have hW (π : Path t) : 0 ≤ W π := mul_nonneg (path_probability_nonneg t hp π) (hw₀ π)
  have ht : 0 ≤ total := Finset.sum_nonneg fun π _ => hW π
  have hRq : 1 / R ^ 2 ≤ q := by
    have hh : (1 : ℝ) ^ 3 ≤ (1 + Real.log R) ^ 3 :=
      pow_le_pow_left₀ zero_le_one (le_add_of_nonneg_right (Real.log_nonneg hR)) 3
    exact div_le_div_of_nonneg_right (by simpa only [one_pow] using hh) (sq_nonneg R)
  have hpoint (π : Path t) (hπ : W π ≠ 0) :
      |E π| ≤ (C + T) * q + D * Z π ∧ |E π| ≤ U := by
    have h₁ : probability t π ≠ 0 := fun h => hπ (by simp [W, h])
    have h₂ : w π ≠ 0 := fun h => hπ (by simp [W, h])
    obtain ⟨hf, hf'⟩ := hFreeze t hp r π h₁ (hband π h₂)
    have hband' := hband π h₂
    have hcut : |frozenThermalMean t A B (thermalRoundMass t r π 0) -
        thermalRoundDriftReference d F A B (thermalRoundMass t r π 0)| ≤ T * q :=
      (hT' t r ⟨hab.le.trans hband'.1, hband'.2⟩).trans
        (by rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hRq hT)
    have htri (y : ℝ)
        (hy : |stoppedThermalMean t A B a r π -
          frozenThermalMean t A B (thermalRoundMass t r π 0)| ≤ y) :
        |E π| ≤ C * q + y + T * q := by
      unfold E thermalRoundDriftError
      exact (abs_sub_le _ _ _).trans
        (add_le_add (hC' t hcap r π) ((abs_sub_le _ _ _).trans (add_le_add hy hcut))) |>.trans_eq
          (by ring)
    refine ⟨(htri _ hf).trans_eq (by ring), (htri _ hf').trans ?_⟩
    exact add_le_add (add_le_add (mul_le_of_le_one_right hC hsmall.le) le_rfl)
      (mul_le_of_le_one_right hT hsmall.le)
  have hZ : (∑ π, W π * Z π) ≤ L * q * total := by
    have h := hDebit t hR₀ r w hw₀ hw
    change (∑ π, probability t π * (w π * thermalRoundStoppedDebit t a r π)) ≤ L * total at h
    calc
      _ = (∑ π, probability t π * (w π * thermalRoundStoppedDebit t a r π)) / R ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun π _ => by unfold W Z; ring
      _ ≤ (L * total) / R ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg R)
      _ ≤ _ := by
        calc
          _ = 1 / R ^ 2 * (L * total) := by ring
          _ ≤ q * (L * total) := mul_le_mul_of_nonneg_right hRq (mul_nonneg hL ht)
          _ = _ := by ring
  have hFirst : (∑ π, W π * |E π|) ≤ (C + T + D * L) * q * total := by
    calc
      _ ≤ ∑ π, W π * ((C + T) * q + D * Z π) := by
        refine Finset.sum_le_sum fun π _ => ?_
        by_cases hπ : W π = 0
        · simp only [hπ, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hpoint π hπ).1 (hW π)
      _ = (C + T) * q * total + D * (∑ π, W π * Z π) := by
        simp only [total, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun π _ => by ring
      _ ≤ _ := (add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ hD)).trans_eq (by ring)
  change (∑ π, W π * |E π|) ≤ K * q * total ∧ (∑ π, W π * E π ^ 2) ≤ K * q * total
  refine ⟨hFirst.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hq) ht), ?_⟩
  calc
    _ ≤ ∑ π, U * (W π * |E π|) := by
      refine Finset.sum_le_sum fun π _ => ?_
      by_cases hπ : W π = 0
      · simp only [hπ, zero_mul, mul_zero, le_refl]
      · calc
          _ = |E π| * (W π * |E π|) := by rw [← sq_abs, pow_two]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hpoint π hπ).2 (mul_nonneg (hW π) (abs_nonneg _))
    _ = U * (∑ π, W π * |E π|) := by rw [Finset.mul_sum]
    _ ≤ U * ((C + T + D * L) * q * total) := mul_le_mul_of_nonneg_left hFirst hU
    _ = (U * (C + T + D * L)) * q * total := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle₂ hq) ht

/-- Over a quadratic number of rounds the accumulated absolute drift error,
tested at the preceding prefixes, vanishes on the fluctuation scale. -/
theorem thermalRoundDriftError_accumulated_sublinear (d : Mesh) (F : Barrier)
    {a b M H ε : ℝ} (ha : 0 < a) (hab : a < b) (hbM : b ≤ M) (hε : 0 < ε)
    (A B : ℝ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ H * R ^ 2 →
      ∀ w : Fin t.rounds → Path t → ℝ,
      (∀ r π, w r π ∈ Icc (0 : ℝ) 1) →
      (∀ r π π', (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w r π = w r π') →
      (∀ r π, w r π ≠ 0 → thermalRoundMass t r π 0 ∈ Icc b M) →
      (∑ r : Fin t.rounds, ∑ π : Path t,
        (probability t π * w r π) * |thermalRoundDriftError t A B a r π|) / R ≤ ε := by
  obtain ⟨K, hK, h⟩ := thermalRoundDriftError_weighted d F ha hab hbM A B
  have hlim := driftErrorScale_mul_tendsto.const_mul (H * K)
  rw [mul_zero] at hlim
  filter_upwards [h, hlim.eventually (gt_mem_nhds hε)] with R ⟨hR, hbound⟩ hsmall
  have hp := zero_lt_one.trans_le hR
  refine ⟨hp, ?_⟩
  intro s₀ t hcap hround w hw₀ hw hband
  have hq := driftErrorScale_nonneg hR
  have hr (r : Fin t.rounds) : (∑ π : Path t,
      (probability t π * w r π) * |thermalRoundDriftError t A B a r π|) ≤ K * driftErrorScale R := by
    have htotal : (∑ π : Path t, probability t π * w r π) ≤ 1 := by
      rw [← path_probability_sum t hp]
      exact Finset.sum_le_sum fun π _ => mul_le_of_le_one_right
        (path_probability_nonneg t hp π) (hw₀ r π).2
    exact ((hbound t hcap r (w r) (fun π => (hw₀ r π).1) (hw r) (hband r)).1.trans
      (mul_le_of_le_one_right (mul_nonneg hK hq) htotal))
  calc
    _ ≤ (∑ _ : Fin t.rounds, K * driftErrorScale R) / R :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => hr r) hp.le
    _ ≤ (H * R ^ 2) * (K * driftErrorScale R) / R := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hround (mul_nonneg hK hq)) hp.le
    _ = (H * K) * (R * driftErrorScale R) := by field_simp
    _ ≤ ε := hsmall.le


/-- Under a preceding-prefix test, subtracting the thermal mean from the
raw projection gives the same signed mean as the drift discrepancy. -/
theorem thermalRoundRawProjection_weighted_sub_reference (hR : 0 < R)
    (A B a : ℝ) (r : Fin t.rounds) (w : Path t → ℝ)
    (hw : ∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') :
    (∑ π : Path t, (probability t π * w π) *
      (thermalRoundRawProjection t A B (thermalRoundAbove t a) r π -
        thermalRoundDriftReference d F A B (thermalRoundMass t r π 0))) =
      ∑ π : Path t, (probability t π * w π) * thermalRoundDriftError t A B a r π := by
  have hzero := thermalRoundCenteredProjection_weighted_mean_zero t hR A B (thermalRoundAbove t a)
    r Finset.univ w hw
  simp only [thermalRoundRawProjection_eq, add_sub_assoc, thermalRoundDriftError,
    mul_add, Finset.sum_add_distrib, mul_assoc, hzero, zero_add]

private theorem abs_sq_change_le {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    |(x + y) ^ 2 - x ^ 2| ≤ η * x ^ 2 + (1 + η⁻¹) * y ^ 2 := by
  have hcross : 2 * (|x| * |y|) ≤ η * x ^ 2 + η⁻¹ * y ^ 2 := by
    apply le_of_mul_le_mul_left _ hη
    have h := sq_nonneg (η * |x| - |y|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at h
    calc
      _ ≤ η ^ 2 * x ^ 2 + y ^ 2 := by linarith only [h]
      _ = _ := by field_simp
  rw [show (x + y) ^ 2 - x ^ 2 = 2 * (x * y) + y ^ 2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul 2, abs_mul x y, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (sq_nonneg y)]
  calc
    _ ≤ (η * x ^ 2 + η⁻¹ * y ^ 2) + y ^ 2 := add_le_add hcross le_rfl
    _ = _ := by ring

/-- Restoring the predictable drift preserves the thermal covariance limit
for the raw stopped round, centered at the thermal mean of its incoming mass.
The comparison is uniform under nonnegative tests of the preceding prefix. -/
theorem thermalRoundRawProjection_weighted_covariance (d : Mesh) (F : Barrier) {a b M ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hbM : b ≤ M) (hε : 0 < ε) (A B : ℝ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → ∀ (r : Fin t.rounds) (w : Path t → ℝ),
      (∀ π, 0 ≤ w π) →
      (∀ π π' : Path t, (∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) → w π = w π') →
      (∀ π, w π ≠ 0 → thermalRoundMass t r π 0 ∈ Icc b M) →
      |(∑ π : Path t, (probability t π * w π) *
        (thermalRoundRawProjection t A B (thermalRoundAbove t a) r π -
          thermalRoundDriftReference d F A B (thermalRoundMass t r π 0)) ^ 2) -
        (∑ π : Path t, (probability t π * w π) *
          (τ₀ d * thermalProjectedCovarianceRate d F A B (thermalRoundMass t r π 0)))| ≤
        ε * (∑ π : Path t, probability t π * w π) := by
  have hr := d.positive.2.2.2.2.2.1
  obtain ⟨C, hC, ρ, _, hsecond⟩ :=
    thermalRoundCenteredProjection_tail_bound d (mul_pos hr ha) A B
  obtain ⟨K, hK, hDrift⟩ := thermalRoundDriftError_weighted d F ha hab hbM A B
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨R₀, _, hcov⟩ :=
    thermalRoundCenteredProjection_startCovariance_uniform d F ha hab A B hε₂
  let η := ε / (4 * (C + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hηC : η * C ≤ ε / 4 := by
    calc
      _ ≤ η * (C + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
      _ = _ := by dsimp only [η]; field_simp [ne_of_gt (by positivity : 0 < C + 1)]
  have hlim := driftErrorScale_tendsto.const_mul ((1 + η⁻¹) * K)
  rw [mul_zero] at hlim
  filter_upwards [hDrift, hlim.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)),
    eventually_ge_atTop R₀, contact_ordinary_eventually d ha]
    with R ⟨hR, hbound⟩ hsmall hR₀ hord
  have hp := zero_lt_one.trans_le hR
  refine ⟨hp, ?_⟩
  intro s₀ t hcap r w hw₀ hw hband
  let W (π : Path t) := probability t π * w π
  let total := ∑ π, W π
  let X := thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ
  let Y := thermalRoundDriftError t A B a r
  let Z (π : Path t) := τ₀ d * thermalProjectedCovarianceRate d F A B (thermalRoundMass t r π 0)
  have hW (π : Path t) : 0 ≤ W π := mul_nonneg (path_probability_nonneg t hp π) (hw₀ π)
  have ht : 0 ≤ total := Finset.sum_nonneg fun π _ => hW π
  have hX : (∑ π, W π * X π ^ 2) ≤ C * total := by
    have h := hsecond t hp r 0 (thermalRoundAbove t a) (fun u s hu => by
      obtain ⟨hs, he⟩ := hord t u s hu
      exact ⟨hs, he, by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hu hr.le⟩) w hw₀ hw
    simpa only [X, W, total, mul_assoc, Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _),
      pow_zero, mul_one] using h
  have hY := (hbound t hcap r w hw₀ hw hband).2
  have hZ : |(∑ π, W π * X π ^ 2) - ∑ π, W π * Z π| ≤ ε / 2 * total := by
    simpa only [W, X, Z, total, mul_assoc] using hcov t hR₀ r w hw₀ hw hband
  have hxy :
      |(∑ π, W π * (X π + Y π) ^ 2) - ∑ π, W π * X π ^ 2| ≤ ε / 2 * total := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ π, W π * (η * X π ^ 2 + (1 + η⁻¹) * Y π ^ 2) := by
        refine Finset.sum_le_sum fun π _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hW π)]
        exact mul_le_mul_of_nonneg_left (abs_sq_change_le hη _ _) (hW π)
      _ = η * (∑ π, W π * X π ^ 2) + (1 + η⁻¹) * (∑ π, W π * Y π ^ 2) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun π _ => by ring
      _ ≤ η * (C * total) + (1 + η⁻¹) * (K * driftErrorScale R * total) :=
        add_le_add (mul_le_mul_of_nonneg_left hX hη.le)
          (mul_le_mul_of_nonneg_left hY (by positivity))
      _ ≤ _ := by
        rw [← mul_assoc η, ← mul_assoc (1 + η⁻¹), ← mul_assoc (1 + η⁻¹), ← add_mul]
        exact mul_le_mul_of_nonneg_right ((add_le_add hηC hsmall.le).trans_eq (by ring)) ht
  change |(∑ π, W π * _) - ∑ π, W π * Z π| ≤ ε * total
  simp only [thermalRoundRawProjection_eq, add_sub_assoc]
  simpa only [X, Y, thermalRoundDriftError] using
    (abs_sub_le (∑ π, W π * (X π + Y π) ^ 2) (∑ π, W π * X π ^ 2) (∑ π, W π * Z π)).trans
      ((add_le_add hxy hZ).trans_eq (by ring))


/-- Mean and variance of the actual stopped round conditional on a
positive-weight preceding prefix. The variance is centered at its own
conditional mean. -/
theorem thermalRoundRawProjection_prefixMoments (d : Mesh) (F : Barrier) {a b M ε : ℝ}
    (ha : 0 < a) (hab : a < b) (hbM : b ≤ M) (hε : 0 < ε) (A B : ℝ) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧ ∀ {s₀} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → ∀ (r : Fin t.rounds) (π₀ : Path t),
      probability t π₀ ≠ 0 → thermalRoundMass t r π₀ 0 ∈ Icc b M →
      let W (π : Path t) := probability t π * thermalRoundPrefixIndicator t r π₀ π
      let total := ∑ π : Path t, W π
      let X := thermalRoundRawProjection t A B (thermalRoundAbove t a) r
      let μ := (∑ π : Path t, W π * X π) / total
      0 < total ∧ |μ - thermalRoundDriftReference d F A B (thermalRoundMass t r π₀ 0)| ≤ ε ∧
        |(∑ π : Path t, W π * (X π - μ) ^ 2) / total -
          τ₀ d * thermalProjectedCovarianceRate d F A B (thermalRoundMass t r π₀ 0)| ≤ ε := by
  let e := min 1 (ε / 2)
  have he : 0 < e := lt_min one_pos (half_pos hε)
  obtain ⟨K, _, h⟩ := thermalRoundDriftError_weighted d F ha hab hbM A B
  have hlim := driftErrorScale_tendsto.const_mul K
  rw [mul_zero] at hlim
  filter_upwards [h, hlim.eventually (gt_mem_nhds he),
    thermalRoundRawProjection_weighted_covariance d F ha hab hbM (half_pos hε) A B]
    with R ⟨_, hDrift⟩ hsmall ⟨hR, hCov⟩
  refine ⟨hR, ?_⟩
  intro s₀ t hcap r π₀ hπ₀ hband
  let w := thermalRoundPrefixIndicator t r π₀
  let W (π : Path t) := probability t π * w π
  let total := ∑ π, W π
  let X := thermalRoundRawProjection t A B (thermalRoundAbove t a) r
  let μ := (∑ π, W π * X π) / total
  let z (π : Path t) := thermalRoundDriftReference d F A B (thermalRoundMass t r π 0)
  let V (π : Path t) := τ₀ d * thermalProjectedCovarianceRate d F A B (thermalRoundMass t r π 0)
  let Y := thermalRoundDriftError t A B a r
  have hw₀ (π : Path t) : 0 ≤ w π := by
    dsimp only [w, thermalRoundPrefixIndicator]
    split_ifs <;> norm_num
  have hw (π π' : Path t) (hp : ∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) :
      w π = w π' := by
    have heq : (∀ j : t.Port, j.val < t.slots * r.val → π j = π₀ j) ↔
        (∀ j : t.Port, j.val < t.slots * r.val → π' j = π₀ j) :=
      ⟨fun h j hj => (hp j hj).symm.trans (h j hj), fun h j hj => (hp j hj).trans (h j hj)⟩
    exact if_congr heq rfl rfl
  have hm (π : Path t) (hπ : w π ≠ 0) : thermalRoundMass t r π 0 = thermalRoundMass t r π₀ 0 := by
    have hp : ∀ j : t.Port, j.val < t.slots * r.val → π j = π₀ j := by
      by_contra hn
      exact hπ (ite_eq_right hn)
    simp only [thermalRoundMass, Nat.add_zero, prior_eq_of_prefix_agrees t hp]
  have hW (π : Path t) : 0 ≤ W π := mul_nonneg (path_probability_nonneg t hR π) (hw₀ π)
  have htotal : 0 < total := by
    have hWπ₀ : W π₀ = probability t π₀ := by simp [W, w, thermalRoundPrefixIndicator]
    exact (lt_of_le_of_ne (hW π₀) (by rw [hWπ₀]; exact hπ₀.symm)).trans_le
      (Finset.single_le_sum (fun π _ => hW π) (Finset.mem_univ π₀))
  have hconstant (g : ℝ → ℝ) (f : Path t → ℝ → ℝ) :
      (∑ π, W π * f π (g (thermalRoundMass t r π 0))) =
        ∑ π, W π * f π (g (thermalRoundMass t r π₀ 0)) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : w π = 0
    · simp only [W, hπ, mul_zero, zero_mul]
    · rw [hm π hπ]
  have hmean : (∑ π, W π * (X π - z π₀)) = ∑ π, W π * Y π := by
    rw [← hconstant _ (fun π v => X π - v)]
    exact thermalRoundRawProjection_weighted_sub_reference t hR A B a r w hw
  have hmean' : (∑ π, W π * (X π - z π₀)) / total = μ - z π₀ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div, μ]
    rw [show (∑ π, W π) * z π₀ / total = z π₀ by
      rw [show (∑ π, W π) = total from rfl, mul_comm, mul_div_cancel_right₀ _ htotal.ne']]
  have hband' (π : Path t) (hπ : w π ≠ 0) : thermalRoundMass t r π 0 ∈ Icc b M := hm π hπ ▸ hband
  have hmBound : |μ - z π₀| ≤ e := by
    rw [← hmean', hmean, abs_div, abs_of_pos htotal]
    apply (div_le_iff₀ htotal).mpr
    calc
      _ ≤ ∑ π, W π * |Y π| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun π _ => by rw [abs_mul, abs_of_nonneg (hW π)]
      _ ≤ K * driftErrorScale R * total := (hDrift t hcap r w hw₀ hw hband').1
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall.le htotal.le
  have hvBound : |(∑ π, W π * (X π - z π₀) ^ 2) / total - V π₀| ≤ ε / 2 := by
    have hCov' := hCov t hcap r w hw₀ hw hband'
    change |(∑ π, W π * (X π - z π) ^ 2) - ∑ π, W π * V π| ≤ ε / 2 * total at hCov'
    rw [hconstant (thermalRoundDriftReference d F A B) (fun π v => (X π - v) ^ 2),
      hconstant (fun x => τ₀ d * thermalProjectedCovarianceRate d F A B x) (fun _ v => v),
      ← Finset.sum_mul] at hCov'
    rw [show (∑ π, W π * (X π - z π₀) ^ 2) / total - V π₀ =
      ((∑ π, W π * (X π - z π₀) ^ 2) - total * V π₀) / total by
      rw [sub_div, mul_comm total, mul_div_cancel_right₀ _ htotal.ne'],
      abs_div, abs_of_pos htotal]
    exact (div_le_iff₀ htotal).mpr hCov'
  have hactual : (∑ π, W π * (X π - μ) ^ 2) / total =
      (∑ π, W π * (X π - z π₀) ^ 2) / total - (μ - z π₀) ^ 2 := by
    have hcenter : (∑ π, W π * (X π - z π₀)) = (μ - z π₀) * total :=
      (div_eq_iff htotal.ne').mp hmean'
    calc
      _ = ((∑ π, W π * (X π - z π₀) ^ 2) -
          2 * (μ - z π₀) * (∑ π, W π * (X π - z π₀)) + total * (μ - z π₀) ^ 2) / total := by
        congr 1
        simp only [total, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun π _ => by ring
      _ = _ := by rw [hcenter]; field_simp; ring
  refine ⟨htotal, hmBound.trans ((min_le_right _ _).trans (by linarith only [hε])), ?_⟩
  change |(∑ π, W π * (X π - μ) ^ 2) / total - V π₀| ≤ ε
  rw [hactual, sub_right_comm]
  have hsquare : |(μ - z π₀) ^ 2| ≤ ε / 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc
      _ ≤ |μ - z π₀| * 1 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hmBound.trans (min_le_left _ _)) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hmBound.trans (min_le_right _ _)
  exact (abs_sub _ _).trans ((add_le_add hvBound hsquare).trans_eq (by ring))

end QG.Scalar.Records
