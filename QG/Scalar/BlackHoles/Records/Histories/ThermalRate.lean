import QG.Scalar.BlackHoles.Records.Histories.ThermalRound

/-! Rapid decay of the frequency tail at the exact frozen-round cutoff. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven QG.Scalar.Barriers

variable (d : Mesh) (F : Barrier)

/-- The exact calendar cutoff eventually exceeds each fixed multiple of
the logarithm, including its rounding error. -/
theorem eventually_jMax_ge_mul_log (K : ℝ) :
    ∀ᶠ R : ℝ in atTop, K * Real.log R ≤ (jMax d R : ℝ) := by
  have hδ : 0 < d.δ := d.positive.2.1
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 ((K + 1) * d.δ))]
    with R hlog
  have hlog1 : 1 ≤ Real.log R := (le_max_left _ _).trans hlog
  have hlog2 : (K + 1) * d.δ ≤ Real.log R := (le_max_right _ _).trans hlog
  have hsq : (K + 1) * Real.log R ≤ Real.log R ^ 2 / d.δ := by
    apply (le_div_iff₀ hδ).mpr
    calc
      _ = ((K + 1) * d.δ) * Real.log R := by ring
      _ ≤ Real.log R * Real.log R :=
        mul_le_mul_of_nonneg_right hlog2 (zero_le_one.trans hlog1)
      _ = _ := by ring
  have hfloor := Nat.lt_floor_add_one (Real.log R ^ 2 / d.δ)
  change Real.log R ^ 2 / d.δ < (jMax d R : ℝ) + 1 at hfloor
  linarith

/-- A geometric tail on the actual calendar cutoff beats every fixed real
power of the mass parameter. -/
theorem jMax_geometric_rapid {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (p : ℝ) :
    Tendsto (fun R : ℝ => R ^ p * q ^ jMax d R) atTop (𝓝 0) := by
  let k := -Real.log q
  let K := (p + 1) / k
  have hk : 0 < k := neg_pos.mpr (Real.log_neg hq hq₁)
  have hK : K * k = p + 1 := div_mul_cancel₀ _ hk.ne'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp Real.tendsto_log_atTop)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hq.le _)
  · filter_upwards [eventually_jMax_ge_mul_log d K, eventually_gt_atTop (0 : ℝ)]
      with R hcal hR
    have hmul : (p + 1) * Real.log R ≤ k * (jMax d R : ℝ) := by
      calc
        _ = k * (K * Real.log R) := by rw [← hK]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcal hk.le
    change R ^ p * q ^ jMax d R ≤ Real.exp (-Real.log R)
    rw [Real.rpow_def_of_pos hR, ← Real.rpow_natCast, Real.rpow_def_of_pos hq,
      ← Real.exp_add, Real.exp_le_exp]
    dsimp only [k] at hmul
    linarith

/-- The thermal drift with only the frequencies actually present in one
frozen round of the schedule. -/
def frozenRoundDrift (R x : ℝ) : ℝ :=
  (∑ i ∈ d.list, ∑ j ∈ Finset.range (jMax d R),
    ((j : ℝ) + 1) * d.δ * nThermal d F x i j) / τ₀ d

private theorem thermal_geometric_envelope {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (i : ModeIndex) (j : ℕ) :
    let q := Real.exp (-(d.rate * x₀ * d.δ))
    nThermal d F x i j ≤ q ^ (j + 1) * q ^ (j + 1) / (1 - q ^ 2) := by
  let q := Real.exp (-(d.rate * x₀ * d.δ))
  let k := ((j : ℝ) + 1) * d.δ
  let u := 2 * d.rate * x * k
  have hd : 0 < d.δ := d.positive.2.1
  have hr : 0 < d.rate := d.positive.2.2.2.2.2.1
  have hk : 0 < k := by unfold k; positivity
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hq₂ : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by decide))
  have hu : 0 < u := by unfold u; positivity [hx₀.trans_le hx]
  have hrate : Real.exp (-u) ≤ q ^ (j + 1) * q ^ (j + 1) := by
    rw [← pow_add, show q ^ (j + 1 + (j + 1)) =
      Real.exp ((j + 1 + (j + 1) : ℕ) * -(d.rate * x₀ * d.δ)) by rw [Real.exp_nat_mul]]
    apply Real.exp_le_exp.mpr
    have hweight := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
      (show 0 ≤ 2 * d.rate by positivity)) hk.le
    push_cast
    dsimp only [u, k] at *
    linarith
  have hbase : Real.exp (-u) ≤ q ^ 2 := hrate.trans (by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hq₀.le hq₁.le (by omega))
  have hexp : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden : (1 - q ^ 2) * Real.exp u ≤ Real.exp u - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg u)]
  have hΓ := (transmission_bounds F i.high (mul_pos (hx₀.trans_le hx) hk)).2
  change nThermal d F x i j ≤ q ^ (j + 1) * q ^ (j + 1) / (1 - q ^ 2)
  calc
    _ = Γ F i.type i.degree (x * k) / (Real.exp u - 1) := rfl
    _ ≤ 1 / (Real.exp u - 1) :=
      div_le_div_of_nonneg_right hΓ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)).le
    _ ≤ 1 / ((1 - q ^ 2) * Real.exp u) := one_div_le_one_div_of_le (by positivity) hden
    _ = Real.exp (-u) / (1 - q ^ 2) := by
      rw [Real.exp_neg]
      field_simp [hq₂.ne', (Real.exp_pos u).ne']
    _ ≤ _ := div_le_div_of_nonneg_right hrate hq₂.le

/-- The cutoff error is bounded by a single geometric envelope uniformly
over every mass above a fixed positive floor. -/
theorem frozenRoundDrift_error_geometric {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (R x : ℝ), x₀ ≤ x →
        0 ≤ drift d F x - frozenRoundDrift d F R x ∧
        drift d F x - frozenRoundDrift d F R x ≤ C * q ^ jMax d R := by
  let q := Real.exp (-(d.rate * x₀ * d.δ))
  let w (j : ℕ) := ((j : ℝ) + 1) * d.δ * q ^ (j + 1) / (1 - q ^ 2)
  have hd : 0 < d.δ := d.positive.2.1
  have hr : 0 < d.rate := d.positive.2.2.2.2.2.1
  have ht : 0 < τ₀ d := by
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hq₂ : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by decide))
  have hw₀ (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq₀]
  have hw : Summable w := by
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) * q ^ j) := by
      simpa only [add_mul, one_mul, pow_one] using
        (summable_pow_mul_geometric_of_norm_lt_one 1 hqnorm).add
          (summable_geometric_of_lt_one hq₀.le hq₁)
    convert hs.mul_right (d.δ * q / (1 - q ^ 2)) using 1
    funext j
    unfold w
    rw [pow_succ]
    ring
  refine ⟨q, hq₀, hq₁, (d.list.card : ℝ) * (∑' j, w j) / τ₀ d,
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg hw₀)) ht.le, ?_⟩
  intro R x hx
  let N := jMax d R
  let f (i : ModeIndex) (j : ℕ) := ((j : ℝ) + 1) * d.δ * nThermal d F x i j
  have hf (i : ModeIndex) : Summable (f i) := drift_summable d F (hx₀.trans_le hx) i
  have hf₀ (i : ModeIndex) (j : ℕ) : 0 ≤ f i j := by
    unfold f
    positivity [nThermal_pos d F (hx₀.trans_le hx) i j]
  have hsplit (i : ModeIndex) :
      (∑' j, f i j) - (∑ j ∈ Finset.range N, f i j) = ∑' j, f i (j + N) := by
    linarith [(hf i).sum_add_tsum_nat_add N]
  have hline (i : ModeIndex) :
      (∑' j, f i (j + N)) ≤ q ^ N * ∑' j, w j := by
    have hshift : Summable (fun j => w (j + N)) := (summable_nat_add_iff N).mpr hw
    have hcmp (j : ℕ) : f i (j + N) ≤ q ^ N * w (j + N) := by
      have hterm := thermal_geometric_envelope d F hx₀ hx i (j + N)
      dsimp only at hterm
      change nThermal d F x i (j + N) ≤
        q ^ (j + N + 1) * q ^ (j + N + 1) / (1 - q ^ 2) at hterm
      have hpow : q ^ (j + N + 1) ≤ q ^ N :=
        pow_le_pow_of_le_one hq₀.le hq₁.le (by omega)
      calc
        _ ≤ (((j + N : ℕ) : ℝ) + 1) * d.δ *
            (q ^ (j + N + 1) * q ^ (j + N + 1) / (1 - q ^ 2)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = q ^ (j + N + 1) * w (j + N) := by unfold w; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (hw₀ _)
    calc
      _ ≤ ∑' j, q ^ N * w (j + N) :=
        ((summable_nat_add_iff N).mpr (hf i)).tsum_le_tsum hcmp (hshift.mul_left _)
      _ = q ^ N * ∑' j, w (j + N) := tsum_mul_left
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq₀.le _)
        linarith [hw.sum_add_tsum_nat_add N,
          Finset.sum_nonneg (s := Finset.range N) (fun j _ => hw₀ j)]
  have he :
      drift d F x - frozenRoundDrift d F R x = (∑ i ∈ d.list, ∑' j, f i (j + N)) / τ₀ d := by
    unfold drift frozenRoundDrift
    change ((∑ i ∈ d.list, ∑' j, f i j) / τ₀ d) -
      ((∑ i ∈ d.list, ∑ j ∈ Finset.range N, f i j) / τ₀ d) = _
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [hsplit]
  rw [he]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => tsum_nonneg fun j => hf₀ i (j + N)) ht.le, ?_⟩
  calc
    _ ≤ (∑ _i ∈ d.list, q ^ N * ∑' j, w j) / τ₀ d :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hline i) ht.le
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (d.list.card : ℝ) * (q ^ N * ∑' j, w j) / τ₀ d =
        (d.list.card : ℝ) * (∑' j, w j) / τ₀ d * q ^ N
      ring

/-- Every fixed power times the frozen-round truncation error tends
uniformly to zero over the whole positive mass half-line above the floor. -/
theorem frozenRoundDrift_error_rapid {x₀ : ℝ} (hx₀ : 0 < x₀) (p : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x : ℝ, x₀ ≤ x →
      R ^ p * |drift d F x - frozenRoundDrift d F R x| < ε := by
  obtain ⟨q, hq₀, hq₁, C, _, hC⟩ := frozenRoundDrift_error_geometric d F hx₀
  have hlim := (jMax_geometric_rapid d hq₀ hq₁ p).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℝ)]
    with R hR hpos x hx
  rw [abs_of_nonneg (hC R x hx).1]
  calc
    _ ≤ R ^ p * (C * q ^ jMax d R) :=
      mul_le_mul_of_nonneg_left (hC R x hx).2 (Real.rpow_nonneg hpos.le _)
    _ = C * (R ^ p * q ^ jMax d R) := by ring
    _ < ε := hR

/-- The same rapid estimate on the actual scheduled contacts, with their
sign and clock normalization. The threshold is independent of the
schedule, starting level, round and frozen mass above the positive floor. -/
theorem frozenThermalRound_error_rapid {x₀ : ℝ} (hx₀ : 0 < x₀) (p : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (s₀ : ℕ) (t : Schedule F d R s₀) (r : Fin t.rounds)
        (x : ℝ), x₀ ≤ x →
      R ^ p * |(∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) -
        (-(τ₀ d) * drift d F x)| < ε := by
  have ht : 0 < τ₀ d := by
    have hδ := d.positive.2.1
    have hv := d.positive.2.2.2.2.1.1
    unfold τ₀
    positivity
  filter_upwards [frozenRoundDrift_error_rapid d F hx₀ p (div_pos hε ht)]
    with R hR s₀ t r x hx
  have hround :
      (∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) =
        -(τ₀ d) * frozenRoundDrift d F R x := by
    rw [frozenThermalRound_eq, frozenRoundDrift, neg_mul, ← mul_div_assoc,
      mul_comm (τ₀ d), mul_div_cancel_right₀ _ ht.ne']
    simp only [neg_mul, Finset.sum_neg_distrib, mul_comm d.δ]
  have hdiff :
      (∑ i : Fin t.slots, frozenThermalContact t x (thermalRoundPort t r i)) -
        (-(τ₀ d) * drift d F x) = τ₀ d * (drift d F x - frozenRoundDrift d F R x) := by
    rw [hround]
    ring
  rw [hdiff, abs_mul, abs_of_pos ht]
  calc
    _ = (R ^ p * |drift d F x - frozenRoundDrift d F R x|) * τ₀ d := by ring
    _ < ε := (lt_div_iff₀ ht).mp (hR x hx)

end QG.Scalar.Records
