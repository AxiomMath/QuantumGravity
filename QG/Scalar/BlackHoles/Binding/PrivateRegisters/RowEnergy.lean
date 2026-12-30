import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowPrices
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.GlobalRowSpans
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections
import QG.Scalar.BlackHoles.Binding.MovingFibres.MarkerSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform ordinary energy estimates on the actual supported scalar
row tuples and on their three-marker sections. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)
open scoped Topology Classical InnerProductSpace

namespace QG.Scalar.Binding

open GlobalRowSpans

private theorem rowFrequency_nonneg (c : Constants) (v : Space3) : 0 ≤ frequency c v :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem band_cap {n : ℕ} (c : Constants) (k : Shell n) (I : Set ℝ) {L : ℝ}
    (h : ∀ i, frequency c (k i) ∈ I → frequency c (k i) ≤ L) :
    Body.bandSum c k I ≤ (Body.num c k I : ℝ) * L := by
  unfold Body.bandSum Body.num
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => frequency c (k i) ∈ I), L :=
      Finset.sum_le_sum fun i hi => h i (Finset.mem_filter.mp hi).2
    _ = _ := by simp [nsmul_eq_mul]

private theorem low_ne_filling {a e : ℝ} (ha : 1 < a) (hlo : e ∈ Body.low a) :
    e ∉ Body.filling a := fun hfill =>
  (not_lt_of_ge (hfill.1.trans hlo.2))
    (Real.rpow_lt_rpow_of_exponent_lt ha (by norm_num : (-3/4 : ℝ) < -2/5))

/-- The total ordinary energy of a residual tuple pays its calibrated
filling budget plus at most linear energy in the remaining bands. -/
theorem row_energy_bounds {b : Radius} (p : Body.Calibration b) (c : Constants)
    {n : ℕ} {a : ℝ} (ha : 1 < a) {copy hard : Bool}
    {q : Space3} {k : Shell n} {σ : Spins n} (hr : Body.row p c a copy hard q k σ) :
    rowBudget c a hard k ≤ Body.energy c k ∧
      Body.energy c k ≤ rowBudget c a hard k + 11 * a := by
  obtain ⟨_, _, _, _, hleg, hsec, hpaid⟩ := hr
  have hlower :
      Body.bandSum c k (Body.low a) + Body.bandSum c k (Body.filling a) ≤ Body.energy c k := by
    unfold Body.bandSum Body.energy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hl : frequency c (k i) ∈ Body.low a
    · simp only [ite_eq_left hl, ite_eq_right (low_ne_filling ha hl), add_zero]
      exact le_rfl
    · simp only [ite_eq_right hl, zero_add]
      split_ifs
      · exact le_rfl
      · exact rowFrequency_nonneg c _
  have hwhole : Body.energy c k ≤
      Body.bandSum c k (Body.low a) + Body.bandSum c k (Body.filling a) +
      Body.bandSum c k (Body.hardBand a) + Body.bandSum c k {v | Body.secondMarker a v} := by
    unfold Body.bandSum Body.energy
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hp := rowFrequency_nonneg c (k i)
    have hi := hleg i
    rcases hi with hl | hf | ⟨_, hh | ⟨_, hs⟩⟩
    all_goals
      split_ifs <;> simp_all
    all_goals positivity
  have hhardBand := band_cap c k (Body.hardBand a) (fun _ hi => hi.2.le)
  have hsecondBand := band_cap (L := 2*a) c k {v | Body.secondMarker a v} (fun i hi => by
    change |frequency c (k i) - a^(-3/5:ℝ)| ≤ a^(-3/5:ℝ)/30 at hi
    have hsmall : a ^ (-3/5 : ℝ) ≤ 1 := by
      exact (Real.rpow_le_rpow_of_exponent_le ha.le
        (by norm_num : (-3/5 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero a)
    linarith [(abs_le.mp hi).2])
  have hs : (Body.num c k {v | Body.secondMarker a v} : ℝ) ≤ 3 := by
    rcases hsec with h | ⟨_, h⟩ <;> simp [h]
  have hs' := hsecondBand.trans (mul_le_mul_of_nonneg_right hs (by linarith))
  cases hard
  · simp only [Bool.false_eq_true, ↓reduceIte] at hpaid
    simp only [rowBudget, Bool.false_eq_true, ↓reduceIte]
    have hhard : Body.bandSum c k (Body.hardBand a) ≤ 0 := by
      simpa only [hpaid.2.1, Nat.cast_zero, zero_mul] using hhardBand
    have hsec_zero : Body.num c k {v | Body.secondMarker a v} = 0 := by
      rcases hsec with h | ⟨h,_⟩
      · exact h
      · simp [hpaid.1] at h
    have hsecondary : Body.bandSum c k {v | Body.secondMarker a v} ≤ 0 := by
      simpa only [hsec_zero, Nat.cast_zero, zero_mul] using hsecondBand
    exact ⟨hlower, by linarith⟩
  · simp only [ite_true] at hpaid
    simp only [rowBudget, ite_true]
    have hlo' : Body.bandSum c k (Body.low a) ≤ 2 * a := by
      cases copy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpaid
      · linarith [hpaid.2.1]
      · exact hpaid.2.1
    have hcount : (Body.num c k (Body.hardBand a) : ℝ) ≤ 9 := by
      rcases hpaid.1 with h | h <;> norm_num [h]
    have hh' := hhardBand.trans (mul_le_mul_of_nonneg_right hcount (by linarith))
    have hlo : 0 ≤ Body.bandSum c k (Body.low a) := by
      unfold Body.bandSum
      exact Finset.sum_nonneg (fun i _ => by split_ifs; exacts [rowFrequency_nonneg c _, le_rfl])
    exact ⟨by linarith, by linarith⟩

private theorem kappa_factor_bounds {b : Radius} (p : Body.Calibration b) (hard : Bool) :
    p.κ ^ (-8/3:ℝ) / 2 ≤ (Body.kappa p hard)^(-8/3:ℝ) ∧
      (Body.kappa p hard)^(-8/3:ℝ) ≤ p.κ ^ (-8/3:ℝ) := by
  have hκ := p.price.1
  have hχ : 0 < p.χ := zero_lt_one.trans_le p.volume.1.1
  have hC : 0 < p.κ ^ (-8/3:ℝ) := Real.rpow_pos_of_pos hκ _
  cases hard
  · simp only [Body.kappa, Bool.false_eq_true, ↓reduceIte, mul_one]
    exact ⟨by linarith, le_rfl⟩
  · simp only [Body.kappa, ite_true]
    rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hχ.le (3/8:ℝ)), ← Real.rpow_mul hχ.le,
      show (3/8:ℝ) * (-8/3) = -1 by norm_num, Real.rpow_neg_one]
    constructor
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (show 0 < (2 : ℝ) by norm_num) hχ).mpr p.volume.1.2) hC.le
    · exact (mul_le_mul_of_nonneg_left
        ((inv_le_one₀ hχ).mpr p.volume.1.1) hC.le).trans_eq (mul_one _)

/-- The leading ordinary energy bounds are uniform in the support tuple,
the copy, and the choice of hard or static row at every sufficiently large
positive scale. -/
theorem eventually_row_budget_bounds {b : Radius} (p : Body.Calibration b) (c : Constants) :
    ∀ᶠ a in atTop, ∀ {n : ℕ} {copy hard : Bool} {q : Space3} {k : Shell n} {σ : Spins n},
      Body.row p c a copy hard q k σ →
      p.κ ^ (-8/3:ℝ) * a^(5/3:ℝ) / 4 ≤ rowBudget c a hard k ∧
      rowBudget c a hard k ≤ (3/2:ℝ) * (p.κ ^ (-8/3:ℝ) * a^(5/3:ℝ)) := by
  have hsmall : Tendsto (fun a : ℝ => 8 * a^(-1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (y := 1/4) (by norm_num)).const_mul 8
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    hsmall.eventually_lt_const (by norm_num : 0 < (1/8:ℝ))] with a ha hε
  intro n copy hard q k σ hr
  have hpos : 0 < a := zero_lt_one.trans ha
  have h := abs_lt.mp ((rowCharge_relative p c hpos hr).trans_lt hε)
  let r := rowCharge p c a hard k / a
  have hlo : (7/8:ℝ) ≤ r := by dsimp [r]; linarith [h.1]
  have hhi : r ≤ (9/8:ℝ) := by dsimp [r]; linarith [h.2]
  have hn : 0 ≤ r := by linarith
  have hpowlo : (1/2:ℝ) ≤ r ^ (8/3:ℝ) := by
    calc
      _ ≤ (7/8:ℝ)^3 := by norm_num
      _ ≤ (7/8:ℝ)^(8/3:ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hlo (by norm_num)
  have hpowhi : r ^ (8/3:ℝ) ≤ (3/2:ℝ) := by
    calc
      _ ≤ (9/8:ℝ)^(8/3:ℝ) := Real.rpow_le_rpow hn hhi (by norm_num)
      _ ≤ (9/8:ℝ)^3 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  have hk := kappa_factor_bounds p hard
  rw [rowBudget_scaled p c hpos hard k]
  change _ ≤ r^(8/3:ℝ) * (Body.kappa p hard)^(-8/3:ℝ) * a^(5/3:ℝ) ∧
    r^(8/3:ℝ) * (Body.kappa p hard)^(-8/3:ℝ) * a^(5/3:ℝ) ≤ _
  constructor
  · calc
      _ = (1/2:ℝ) * (p.κ^(-8/3:ℝ)/2) * a^(5/3:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hpowlo hk.1 (by positivity [p.price.1]) (by positivity)) (by positivity)
  · calc
      _ ≤ (3/2:ℝ) * p.κ^(-8/3:ℝ) * a^(5/3:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpowhi hk.2
          ((div_nonneg (Real.rpow_nonneg p.price.1.le _) (by norm_num)).trans hk.1)
          (by positivity)) (by positivity)
      _ = _ := by ring

private theorem eventually_linear_le_growth (L D : ℝ) (hD : 0 < D) :
    ∀ᶠ a in atTop, L * a ≤ D * a ^ (5/3:ℝ) := by
  have ht : Tendsto (fun a : ℝ => L * a ^ (-2/3:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (y := 2/3) (by norm_num)).const_mul L
  filter_upwards [ht.eventually_lt_const hD, eventually_gt_atTop (0 : ℝ)] with a ha hpos
  have hb := mul_le_mul_of_nonneg_right ha.le (Real.rpow_nonneg hpos.le (5/3:ℝ))
  rw [mul_assoc, ← Real.rpow_add hpos, show (-2/3 + 5/3 : ℝ) = 1 by norm_num,
    Real.rpow_one] at hb
  exact hb

private theorem section_energy_partition (c : Constants) {n : ℕ} (w : Shell (n + 3))
    (τ : Equiv.Perm (Fin (n + 3))) :
    Body.energy c w = Body.energy c (w ∘ τ ∘ Fin.castAdd 3) +
      ∑ i : Fin 3, frequency c (w (τ (Fin.natAdd n i))) := by
  unfold Body.energy
  rw [← Equiv.sum_comp τ (fun i => frequency c (w i)), Fin.sum_univ_add]
  rfl

private theorem marker_le_two {m : ℕ} (hm : 1 ≤ m) {copy : Bool} {h : ℝ}
    (hmarker : Body.marker (scale m) copy h ≠ 0) : h ≤ 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm'
  have hhi := (marker_outer_window hm₀ copy hmarker).2
  have h₂ : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm'
  have h₃ : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm'
  have hhead := (div_le_one (pow_pos hm₀ 2)).mpr h₂
  have htail : 11 / (20 * (m : ℝ) ^ 3) ≤ 11 / 20 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h₃]
  linarith only [hhi, hhead, htail]

private theorem section_energy_additive {b : Radius} (p : Body.Calibration b)
    {c : Constants} {x : Realized c} {m n : ℕ} (hm : 1 ≤ m) (ha : 1 < scale m)
    {copy hard : Bool} {U : Set ℝ} {g : Space3 → Sector n} {w : Shell (n + 3)}
    {σ : Spins (n + 3)} (h : Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0) :
    ∃ τ : Equiv.Perm (Fin (n + 3)),
      let y (i : Fin 3) := τ (Fin.natAdd n i)
      let z (i : Fin n) := τ (Fin.castAdd 3 i)
      let q := c.length • ∑ i, w (y i)
      Body.row p c (scale m) copy hard q (w ∘ z) (σ ∘ z) ∧
      Body.price p c (scale m) hard (w ∘ z) ∈ U ∧
      rowBudget c (scale m) hard (w ∘ z) ≤ Body.energy c w ∧
      Body.energy c w ≤ rowBudget c (scale m) hard (w ∘ z) + 17 * scale m := by
  obtain ⟨τ, hmarker, hrow, hprice⟩ := MarkerRows.sectionWave_witness p h
  let z : Fin n → Fin (n + 3) := τ ∘ Fin.castAdd 3
  let T := ∑ i : Fin 3, frequency c (w (τ (Fin.natAdd n i)))
  have hT₀ : 0 ≤ T := Finset.sum_nonneg fun i _ => rowFrequency_nonneg c _
  have hT₁ : T ≤ 6 := by
    calc
      _ ≤ ∑ _ : Fin 3, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => marker_le_two hm (hmarker i).2
      _ = _ := by norm_num
  have he : Body.energy c w = Body.energy c (w ∘ z) + T :=
    section_energy_partition c w τ
  obtain ⟨hlo, hhi⟩ := row_energy_bounds p c ha hrow
  change rowBudget c (scale m) hard (w ∘ z) ≤ Body.energy c (w ∘ z) at hlo
  change Body.energy c (w ∘ z) ≤ rowBudget c (scale m) hard (w ∘ z) + 11 * scale m at hhi
  refine ⟨τ, hrow, hprice, ?_, ?_⟩
  · change rowBudget c (scale m) hard (w ∘ z) ≤ Body.energy c w
    linarith only [hlo, he, hT₀]
  · change Body.energy c w ≤ rowBudget c (scale m) hard (w ∘ z) + 17 * scale m
    linarith only [hhi, he, hT₁, ha]

/-- The ordinary Fock energy has a common enclosing interval at each large
fourth-power scale, uniformly over all filters, slots and section amplitudes. -/
theorem exists_sectionEnergyEnclosure {b : Radius} (p : Body.Calibration b)
    {c : Constants} (x : Realized c) :
    ∃ first : ℕ, SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first := by
  have hC : 0 < p.κ ^ (-8/3:ℝ) := Real.rpow_pos_of_pos p.price.1 _
  have hs : Tendsto scale atTop atTop := by
    change Tendsto (fun m : ℕ => (m : ℝ) ^ (4 : ℕ)) atTop atTop
    exact (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hev := hs.eventually (((eventually_row_budget_bounds p c).and
    (eventually_linear_le_growth 17 _ (half_pos hC))).and (eventually_gt_atTop (1 : ℝ)))
  obtain ⟨first, hfirst⟩ := Filter.eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  refine ⟨first, ?_⟩
  intro m hm copy hard n U g w σ h
  obtain ⟨⟨⟨hbound, hlinear⟩, ha⟩, hm1⟩ := hfirst m hm
  obtain ⟨τ, hrow, _, hlo, hhi⟩ := section_energy_additive p hm1 ha h
  obtain ⟨hrlo, hrhi⟩ := hbound hrow
  exact ⟨hrlo.trans hlo, by linarith only [hhi, hrhi, hlinear]⟩

/-- Any two distinct scale-copy labels above a common floor have
orthogonal canonical closed spans for all price filters. -/
theorem exists_orthogonal_rowSpans {b : Radius} (p : Body.Calibration b)
    {c : Constants} (x : Realized c) :
    ∃ first ≥ (1024 : ℕ), ∀ ⦃m k : ℕ⦄, first ≤ m → first ≤ k →
      ∀ ⦃copy copy' : Bool⦄, (m, copy) ≠ (k, copy') →
      ∀ ⦃U V : Set ℝ⦄ ⦃u v : x.H.E⦄,
        u ∈ rowSpan x p m copy U → v ∈ rowSpan x p k copy' V →
        ⟪u, v⟫_ℂ = 0 := by
  obtain ⟨first, h⟩ := exists_sectionEnergyEnclosure p x
  refine ⟨max 1024 first, le_max_left _ _, ?_⟩
  intro m k hm hk copy copy' hdiff U V u v hu hv
  exact calibrated_rowSpan_orthogonal p h hm hk hdiff hu hv

/-- One common scale floor gives the geometric row projection and
summation inputs for both copies. -/
theorem exists_pairwiseRows {b : Radius} (p : Body.Calibration b)
    {c : Constants} (x : Realized c) :
    ∃ first ≥ (1024 : ℕ), RowProjections.PairwiseRows x p first := by
  obtain ⟨first, hfirst, h⟩ := exists_orthogonal_rowSpans p x
  refine ⟨first, hfirst, ?_⟩
  intro i j hdiff hi hj u hu v hv
  exact h hi hj hdiff hu hv

private theorem eventually_row_charge_power_le {b : Radius} (p : Body.Calibration b)
    (c : Constants) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in atTop, ∀ {n : ℕ} {copy hard : Bool} {q : Space3} {k : Shell n} {σ : Spins n},
      Body.row p c a copy hard q k σ → rowBudget c a hard k ≤
        (1 + η) * (Body.kappa p hard)^(-8/3:ℝ) * a^(5/3:ℝ) := by
  have hsmall : Tendsto (fun a : ℝ => 8 * a^(-1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_div] using
      (tendsto_rpow_neg_atTop (y := 1/4) (by norm_num)).const_mul 8
  have hplus : Tendsto (fun a : ℝ => 1 + 8 * a^(-1/4:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsmall
  have hpow : Tendsto (fun a : ℝ => (1 + 8 * a^(-1/4:ℝ))^(8/3:ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (8/3) (Or.inl one_ne_zero)).tendsto.comp hplus
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hpow.eventually_lt_const (lt_add_of_pos_right 1 hη)] with a ha hlim
  intro n copy hard q k σ hr
  let d := rowCharge p c a hard k / a
  have hχ : 0 < p.χ := zero_lt_one.trans_le p.volume.1.1
  have hk : 0 ≤ Body.kappa p hard := by
    unfold Body.kappa
    split <;> positivity [p.price.1]
  have hd : 0 ≤ d := by
    unfold d
    rw [rowCharge_eq, Body.charge]
    exact div_nonneg (mul_nonneg hk
      (Real.rpow_nonneg (mul_nonneg ha.le (rowBudget_nonneg c a hard k)) _)) ha.le
  have hratio := (abs_le.mp (rowCharge_relative p c ha hr)).2
  have hd' : d ≤ 1 + 8 * a^(-1/4:ℝ) := by dsimp only [d]; linarith only [hratio]
  rw [rowBudget_scaled p c ha]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow hd hd' (by norm_num)).trans hlim.le)
      (Real.rpow_nonneg hk _))
    (Real.rpow_nonneg ha.le _)

/-- The exact leading kinetic coefficient on each supported static or hard
section is preserved after adding its three marker frequencies. -/
theorem eventually_section_energy_le {b : Radius} (p : Body.Calibration b)
    {c : Constants} (x : Realized c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ {n : ℕ} {copy hard : Bool} {U : Set ℝ}
      {g : Space3 → Sector n} {w : Shell (n+3)} {σ : Spins (n+3)},
      Body.sectionWave p x (scale m) copy hard U g w σ ≠ 0 →
      Body.energy c w ≤ (1 + η) * (Body.kappa p hard)^(-8/3:ℝ) * (scale m)^(5/3:ℝ) := by
  have hC : 0 < p.κ ^ (-8/3:ℝ) := Real.rpow_pos_of_pos p.price.1 _
  have hs : Tendsto scale atTop atTop := by
    change Tendsto (fun m : ℕ => (m : ℝ) ^ (4 : ℕ)) atTop atTop
    exact (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hη₀ : 0 < η / 2 := half_pos hη
  filter_upwards [eventually_ge_atTop (1 : ℕ), hs.eventually (eventually_gt_atTop (1 : ℝ)),
    hs.eventually (eventually_row_charge_power_le p c hη₀),
    hs.eventually (eventually_linear_le_growth 17 _ (mul_pos hη₀ (half_pos hC)))] with
      m hm ha hbound hlinear
  intro n copy hard U g w σ h
  obtain ⟨τ, hrow, _hprice, _hlo, hhi⟩ := section_energy_additive p hm ha h
  have hbase := hbound hrow
  have htail := hlinear.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (kappa_factor_bounds p hard).1 hη₀.le)
    (Real.rpow_nonneg (zero_lt_one.trans ha).le _))
  calc
    _ ≤ (1 + η / 2) * (Body.kappa p hard)^(-8/3:ℝ) * (scale m)^(5/3:ℝ) +
        (η / 2) * (Body.kappa p hard)^(-8/3:ℝ) * (scale m)^(5/3:ℝ) :=
      hhi.trans (add_le_add hbase htail)
    _ = _ := by ring

end QG.Scalar.Binding
