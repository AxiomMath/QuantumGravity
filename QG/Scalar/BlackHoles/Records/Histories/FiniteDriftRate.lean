import QG.Scalar.BlackHoles.Records.Histories.FloorDrift
import QG.Scalar.BlackHoles.Records.Histories.ThermalRound

noncomputable section
open Filter
open scoped Classical Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The right side of the finite-contact prefix estimate has a roundwise
cap with a curvature constant uniform across schedules and masses. -/
theorem contactMeanPrefix_thermal_rhs_cap {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀), 0 < R →
      ∀ (C : ℝ), 0 ≤ C → ∀ (floor : ℕ) (π : Path t) (m : ℕ),
        x₀ ≤ massLevel d R floor / R →
        (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
        (∑ u : t.Port, if u.val < m then
          let s := prior t π u.val
          let E := massLevel d R s
          let j := t.freq u
          let ν := d.δ * (j : ℝ)
          let ω := massLevel d R j
          ν * (4 * (s / j : ℕ) * Real.exp (-(d.rate * E ^ 2)) +
            C * ω ^ 2 * Real.exp (-(d.rate * x₀ * ν / 2)) +
            Real.exp (-(2 * d.rate * E ^ 2)) / (1 - Real.exp (-(2 * d.rate * x₀ * d.δ))))
          else 0) ≤
        (t.rounds : ℝ) * ((t.slots : ℝ) *
          (4 * d.δ * (s₀ : ℝ) * Real.exp (-(d.rate * (x₀ * R) ^ 2)) +
            d.δ * (jMax d R : ℝ) * Real.exp (-(2 * d.rate * (x₀ * R) ^ 2)) /
              (1 - Real.exp (-(2 * d.rate * x₀ * d.δ)))) + (C * G) / R ^ 2) := by
  let q := Real.exp (-(d.rate * x₀ * d.δ / 2))
  let W (j : ℕ) := (d.δ * ((j : ℝ) + 1)) ^ 3 * q ^ (j + 1)
  have hδ : 0 < d.δ := d.positive.2.1
  have hr : 0 < d.rate := d.positive.2.2.2.2.2.1
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hden : 0 < 1 - Real.exp (-(2 * d.rate * x₀ * d.δ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hW : Summable W := by
    have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq₀.le]
    have hs := summable_pow_mul_geometric_of_norm_lt_one 3 hq
    convert ((summable_nat_add_iff 1).mpr hs).mul_left (d.δ ^ 3) using 1
    funext j
    simp only [W, Nat.cast_add, Nat.cast_one, mul_pow, mul_assoc]
  have hW₀ (j : ℕ) : 0 ≤ W j := by unfold W; positivity
  have hsum₀ : 0 ≤ ∑' j, W j := tsum_nonneg hW₀
  refine ⟨(d.list.card : ℝ) * ∑' j, W j, by positivity, ?_⟩
  intro R s₀ t hR C hC floor π m hxF hstay
  let A := 4 * d.δ * (s₀ : ℝ) * Real.exp (-(d.rate * (x₀ * R) ^ 2))
  let B := d.δ * (jMax d R : ℝ) * Real.exp (-(2 * d.rate * (x₀ * R) ^ 2)) /
    (1 - Real.exp (-(2 * d.rate * x₀ * d.δ)))
  have hport : ∀ u : t.Port,
      (if u.val < m then
        let s := prior t π u.val
        let E := massLevel d R s
        let j := t.freq u
        let ν := d.δ * (j : ℝ)
        let ω := massLevel d R j
        ν * (4 * (s / j : ℕ) * Real.exp (-(d.rate * E ^ 2)) +
          C * ω ^ 2 * Real.exp (-(d.rate * x₀ * ν / 2)) +
          Real.exp (-(2 * d.rate * E ^ 2)) / (1 - Real.exp (-(2 * d.rate * x₀ * d.δ))))
      else 0) ≤ A + C / R ^ 2 * W (t.freq u - 1) + B := by
    intro u
    by_cases hu : u.val < m
    · simp only [ite_eq_left hu]
      let s := prior t π u.val
      let j := t.freq u
      let ν := d.δ * (j : ℝ)
      let E := massLevel d R s
      let ω := massLevel d R j
      have hj := (t.whole.mapsTo (Set.mem_univ (t.index u))).2
      have hjs : j ≤ jMax d R := hj.2
      have hjp : 1 ≤ j := hj.1
      have hν : 0 ≤ ν := by unfold ν; positivity
      have hνcap : ν ≤ d.δ * (jMax d R : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjs) hδ.le
      have hE : x₀ * R ≤ E := by
        apply (le_div_iff₀ hR).mp
        exact hxF.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hstay u hu)) (div_pos hδ hR).le) hR.le)
      have hE2 : (x₀ * R) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hE _
      have ha : Real.exp (-(d.rate * E ^ 2)) ≤ Real.exp (-(d.rate * (x₀ * R) ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hE2 hr.le))
      have hb : Real.exp (-(2 * d.rate * E ^ 2)) ≤ Real.exp (-(2 * d.rate * (x₀ * R) ^ 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hE2 (by positivity)))
      have hs : s / j * j ≤ s₀ := (Nat.div_mul_le_self s j).trans (Nat.sub_le _ _)
      have hcast : ((s / j : ℕ) : ℝ) * (j : ℝ) ≤ s₀ := by exact_mod_cast hs
      have hround : ν * (4 * (s / j : ℕ) * Real.exp (-(d.rate * E ^ 2))) ≤ A := by
        calc
          _ = (4 * d.δ * (((s / j : ℕ) : ℝ) * (j : ℝ))) * Real.exp (-(d.rate * E ^ 2)) := by
            unfold ν
            ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hcast (by positivity)) ha
            (Real.exp_nonneg _) (by positivity)
      have htail : ν * (Real.exp (-(2 * d.rate * E ^ 2)) /
          (1 - Real.exp (-(2 * d.rate * x₀ * d.δ)))) ≤ B := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul hνcap hb (Real.exp_nonneg _) (by positivity)) hden.le
      have hcurv : ν * (C * ω ^ 2 * Real.exp (-(d.rate * x₀ * ν / 2))) =
          C / R ^ 2 * W (j - 1) := by
        have hcastj : (((j - 1 : ℕ) : ℝ) + 1) = j := by exact_mod_cast Nat.sub_add_cancel hjp
        unfold W
        rw [hcastj, Nat.sub_add_cancel hjp, ← Real.exp_nat_mul]
        have hq : (j : ℝ) * -(d.rate * x₀ * d.δ / 2) = -(d.rate * x₀ * ν / 2) := by
          unfold ν
          ring
        rw [hq]
        unfold ν ω massLevel gap
        ring
      change ν * (_ + _ + _) ≤ _
      rw [mul_add, mul_add, hcurv]
      exact add_le_add (add_le_add hround (le_refl _)) htail
    · rw [ite_eq_right hu]
      unfold A B
      positivity [hW₀ (t.freq u - 1)]
  have hslots : (∑ u : t.Port, W (t.freq u - 1)) ≤
      (t.rounds : ℝ) * ((d.list.card : ℝ) * ∑' j, W j) := by
    let e : Fin t.rounds × Fin t.slots ≃ t.Port :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm t.rounds t.slots))
    calc
      _ = ∑ r : Fin t.rounds, ∑ i : Fin t.slots, W (t.j i - 1) := by
        rw [← e.sum_comp (fun u => W (t.freq u - 1)), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
        change W (t.freq (thermalRoundPort t r i) - 1) = _
        rw [Schedule.freq, thermalRoundPort_index]
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (thermalSlots_sum_le t W hW hW₀) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun u _ => hport u).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hbudget := mul_le_mul_of_nonneg_left hslots (show 0 ≤ C / R ^ 2 by positivity)
  refine (add_le_add (add_le_add (le_refl _) hbudget) (le_refl _)).trans_eq ?_
  dsimp only [A, B]
  ring

/-- Accumulated finite-contact error bounded by a round-count factor times
the exponentially small endpoint terms and a summable curvature error. -/
theorem contactMeanPrefix_thermal_uniform_cap_all {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀),
      0 < R → ∀ (floor : ℕ) (π : Path t) (m : ℕ),
      1 < D d R floor → x₀ ≤ massLevel d R floor / R →
      (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
      |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
        ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤
        (t.rounds : ℝ) * ((t.slots : ℝ) *
          (4 * d.δ * (s₀ : ℝ) * Real.exp (-(d.rate * (x₀ * R) ^ 2)) +
            d.δ * (jMax d R : ℝ) * Real.exp (-(2 * d.rate * (x₀ * R) ^ 2)) /
              (1 - Real.exp (-(2 * d.rate * x₀ * d.δ)))) + K / R ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := contactMeanPrefix_thermal_error_uniform (d := d) hx₀
  obtain ⟨G, hG, hcap⟩ := contactMeanPrefix_thermal_rhs_cap (d := d) (F := F) hx₀
  refine ⟨C * G, mul_nonneg hC hG, ?_⟩
  intro R s₀ t hR floor π m hf hxF hstay
  exact (hbound t hR floor π m hf hxF hstay).trans (hcap t hR C hC floor π m hxF hstay)

theorem contactMeanPrefix_thermal_uniform_cap (hR : 0 < R) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (floor : ℕ) (π : Path t) (m : ℕ),
      1 < D d R floor → x₀ ≤ massLevel d R floor / R →
      (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
      |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
        ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤
        (t.rounds : ℝ) * ((t.slots : ℝ) *
          (4 * d.δ * (s₀ : ℝ) * Real.exp (-(d.rate * (x₀ * R) ^ 2)) +
            d.δ * (jMax d R : ℝ) * Real.exp (-(2 * d.rate * (x₀ * R) ^ 2)) /
              (1 - Real.exp (-(2 * d.rate * x₀ * d.δ)))) + K / R ^ 2) := by
  obtain ⟨K, hK, hbound⟩ := contactMeanPrefix_thermal_uniform_cap_all (d := d) (F := F) hx₀
  exact ⟨K, hK, hbound t hR⟩


/-- At fixed positive mass floor and fixed upper initial mass, the entire
finite-contact defect stays bounded for a quadratic number of rounds. -/
theorem contactMeanPrefix_thermal_eventually_bounded
    {x₀ M B : ℝ} (hx₀ : 0 < x₀) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ (floor : ℕ) (π : Path t) (m : ℕ),
      1 < D d R floor → x₀ ≤ massLevel d R floor / R →
      (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
      |contactMeanPrefix t (contactLevelIncrement t d.δ) π m -
        ∑ u : t.Port, if u.val < m then thermalContactLevelIncrement t u (prior t π u.val) else 0| ≤ K := by
  obtain ⟨K, hK, hcap⟩ := contactMeanPrefix_thermal_uniform_cap_all (d := d) (F := F) hx₀
  let c := d.rate * x₀ ^ 2
  let den := 1 - Real.exp (-(2 * d.rate * x₀ * d.δ))
  let A := (d.list.card : ℝ) / d.δ * (4 * M + 1 / den)
  have hr := d.positive.2.2.2.2.2.1
  have hδ := d.positive.2.1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hden : 0 < den := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have hlim : Tendsto (fun R : ℝ => A * ((c * R ^ 2) ^ 3 *
      Real.exp (-(c * R ^ 2))) / c ^ 3) atTop (𝓝 0) := by
    have htop : Tendsto (fun R : ℝ => c * R ^ 2) atTop atTop :=
      tendsto_const_mul_pow_atTop (by decide) hc
    have hzero := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp htop
    simpa only [Function.comp_def, mul_zero, zero_div] using (hzero.const_mul A).div_const (c ^ 3)
  refine ⟨B * (1 + K), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim.eventually (gt_mem_nhds zero_lt_one)]
    with R hR₁ hexp s₀ t hsize hround floor π m hf hxF hstay
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hR₂ := sq_pos_of_pos hR
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR₁
  have hlog' : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR).trans (by linarith)
  have hj : (jMax d R : ℝ) ≤ R ^ 2 / d.δ := calc
    _ ≤ Real.log R ^ 2 / d.δ := Nat.floor_le (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hlog hlog' _) hδ.le
  have hslots : (t.slots : ℝ) ≤ (d.list.card : ℝ) / d.δ * R ^ 2 := by
    calc
      _ = (d.list.card : ℝ) * (jMax d R : ℝ) := by rw [thermalSlots_card t, Nat.cast_mul]
      _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) :=
        mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)
      _ = _ := by ring
  have hs₀ : d.δ * (s₀ : ℝ) ≤ M * R ^ 2 := by
    rw [← div_le_iff₀ hR₂]
    convert hsize using 1
    unfold massLevel gap
    ring
  have harg : d.rate * (x₀ * R) ^ 2 = c * R ^ 2 := by dsimp only [c]; ring
  have harg' : 2 * d.rate * (x₀ * R) ^ 2 = 2 * (c * R ^ 2) := by rw [← harg]; ring
  have hsmall : Real.exp (-(2 * (c * R ^ 2))) ≤ Real.exp (-(c * R ^ 2)) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_nonneg hc.le (sq_nonneg R)]
  have hcoef : d.δ * (jMax d R : ℝ) ≤ R ^ 2 := by
    simpa only [mul_comm d.δ] using (le_div_iff₀ hδ).mp hj
  have hcost :
      (t.slots : ℝ) * (4 * d.δ * (s₀ : ℝ) * Real.exp (-(d.rate * (x₀ * R) ^ 2)) +
        d.δ * (jMax d R : ℝ) * Real.exp (-(2 * d.rate * (x₀ * R) ^ 2)) / den) ≤ 1 / R ^ 2 := by
    have hrounding : 4 * d.δ * (s₀ : ℝ) * Real.exp (-(d.rate * (x₀ * R) ^ 2)) ≤
        4 * (M * R ^ 2) * Real.exp (-(c * R ^ 2)) := by
      rw [harg, mul_assoc 4]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs₀ (by norm_num)) (by positivity)
    have htail : d.δ * (jMax d R : ℝ) * Real.exp (-(2 * d.rate * (x₀ * R) ^ 2)) / den ≤
        R ^ 2 * Real.exp (-(c * R ^ 2)) / den := by
      rw [harg']
      exact div_le_div_of_nonneg_right (mul_le_mul hcoef hsmall (by positivity) (sq_nonneg _)) hden.le
    refine (mul_le_mul (le_refl _) (add_le_add hrounding htail) (by positivity) (Nat.cast_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_right hslots (by positivity)).trans ?_
    apply (le_div_iff₀ hR₂).mpr
    calc
      _ = A * ((c * R ^ 2) ^ 3 * Real.exp (-(c * R ^ 2))) / c ^ 3 := by
        dsimp only [A]
        field_simp [hc.ne', hden.ne', hδ.ne']
      _ ≤ 1 := hexp.le
  refine (hcap t hR floor π m hf hxF hstay).trans ?_
  change (t.rounds : ℝ) * ((t.slots : ℝ) * _ + K / R ^ 2) ≤ B * (1 + K)
  calc
    _ ≤ (t.rounds : ℝ) * (1 / R ^ 2 + K / R ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hcost le_rfl) (Nat.cast_nonneg _)
    _ ≤ (B * R ^ 2) * (1 / R ^ 2 + K / R ^ 2) := mul_le_mul_of_nonneg_right hround (by positivity)
    _ = _ := by field_simp [hR.ne']

end QG.Scalar.Records
