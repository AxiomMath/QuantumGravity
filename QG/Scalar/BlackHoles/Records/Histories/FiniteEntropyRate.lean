import QG.Scalar.BlackHoles.Records.Histories.ThermalContactLaw
import QG.Scalar.BlackHoles.Records.Histories.ThermalEntropyQuadrature

/-! The finite conditional entropy defect on the actual scheduled histories. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

private theorem exp_scale_remainder_le_frequency {c a R ν : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hca : a ≤ c / 2) (hR : 0 < R) (hν : ν ≤ R ^ 2) :
    Real.exp (-(c * R ^ 2)) ≤ (2 / c) / R ^ 2 * Real.exp (-(a * ν)) := by
  have hR₂ := sq_pos_of_pos hR
  have hpoly : Real.exp (-(c / 2 * R ^ 2)) ≤ (2 / c) / R ^ 2 := by
    have hlin : c / 2 * R ^ 2 ≤ Real.exp (c / 2 * R ^ 2) := by
      linarith [Real.add_one_le_exp (c / 2 * R ^ 2)]
    have h := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-(c / 2 * R ^ 2)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    apply (le_div_iff₀ hR₂).mpr
    apply (le_div_iff₀ hc).mpr
    nlinarith only [h]
  have hdecay : Real.exp (-(c / 2 * R ^ 2)) ≤ Real.exp (-(a * ν)) :=
    Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left hν ha).trans
      (mul_le_mul_of_nonneg_right hca (sq_nonneg R))))
  calc
    _ = Real.exp (-(c / 2 * R ^ 2)) * Real.exp (-(c / 2 * R ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul hpoly hdecay (Real.exp_nonneg _) (by positivity)

private theorem sq_mul_exp_le_frequency {c a ν : ℝ} (hc : 0 < c) (hca : a ≤ c / 2) (hν : 0 ≤ ν) :
    ν ^ 2 * Real.exp (-(c * ν)) ≤ (8 / c ^ 2) * Real.exp (-(a * ν)) := by
  have hpoly : ν ^ 2 * Real.exp (-(c / 2 * ν)) ≤ 8 / c ^ 2 := by
    have h := Real.pow_div_factorial_le_exp (c / 2 * ν) (show 0 ≤ c / 2 * ν by positivity) 2
    norm_num at h
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-(c / 2 * ν)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by nlinarith only [h'])
  have hdecay : Real.exp (-(c / 2 * ν)) ≤ Real.exp (-(a * ν)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hca hν))
  calc
    _ = (ν ^ 2 * Real.exp (-(c / 2 * ν))) * Real.exp (-(c / 2 * ν)) := by
      rw [mul_assoc, ← Real.exp_add, show -(c / 2 * ν) + -(c / 2 * ν) = -(c * ν) by ring]
    _ ≤ _ := mul_le_mul hpoly hdecay (Real.exp_nonneg _) (by positivity)

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem port_frequency_le_scale_sq (hR₁ : 1 ≤ R) (u : t.Port) :
    d.δ * (t.freq u : ℝ) ≤ R ^ 2 := by
  have hR := zero_lt_one.trans_le hR₁
  have hδ := d.positive.2.1
  have hport := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.2
  have hj : (jMax d R : ℝ) ≤ (Real.log R) ^ 2 / d.δ := by
    unfold jMax
    exact Nat.floor_le (div_nonneg (sq_nonneg _) hδ.le)
  have hl : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR).trans (sub_le_self _ zero_le_one)
  calc
    _ ≤ (jMax d R : ℝ) * d.δ := by
      rw [mul_comm d.δ]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hport) hδ.le
    _ ≤ (Real.log R) ^ 2 := (le_div_iff₀ hδ).mp hj
    _ ≤ _ := pow_le_pow_left₀ (Real.log_nonneg hR₁) hl 2

private theorem alphabet_log_le {d : Mesh} {R M : ℝ} {s₀ : ℕ}
    (hR₁ : 1 ≤ R) (hM : 0 ≤ M) (hstart : massLevel d R s₀ / R ≤ M) :
    Real.log (s₀ + 1 : ℝ) ≤ Real.log (1 + M / d.δ) + 2 * Real.log R := by
  have hR := zero_lt_one.trans_le hR₁
  have hR₂ := sq_pos_of_pos hR
  have hδ := d.positive.2.1
  have heq : massLevel d R s₀ / R = (s₀ : ℝ) * d.δ / R ^ 2 := by
    unfold massLevel gap
    ring
  have hs : (s₀ : ℝ) ≤ (M / d.δ) * R ^ 2 := by
    rw [heq] at hstart
    calc
      _ ≤ M * R ^ 2 / d.δ := (le_div_iff₀ hδ).mpr ((div_le_iff₀ hR₂).mp hstart)
      _ = _ := by ring
  have hR₂₁ : 1 ≤ R ^ 2 := by simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hR₁ 2
  have hcap : (s₀ + 1 : ℝ) ≤ (1 + M / d.δ) * R ^ 2 :=
    (add_le_add hs hR₂₁).trans_eq (by ring)
  refine (Real.log_le_log (by positivity) hcap).trans_eq ?_
  rw [Real.log_mul (by positivity : (1 + M / d.δ) ≠ 0) hR₂.ne', Real.log_pow]
  norm_num

private theorem entropy_frequency_summable {a δ K L J : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Summable (fun j : ℕ =>
      Real.exp (-(a * (δ * ((j : ℝ) + 1)))) * (K * (L + a * (δ * ((j : ℝ) + 1))) + J)) := by
  let g := Real.exp (-(a * δ))
  have hg := Real.exp_pos (-(a * δ))
  have hg₁ : g < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha hδ))
  have hgN : ‖g‖ < 1 := by rwa [Real.norm_of_nonneg hg.le]
  have h0 := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hg.le hg₁)
  have h1 := (summable_nat_add_iff 1).mpr (hasSum_coe_mul_geometric_of_norm_lt_one hgN).summable
  have hterm (j : ℕ) :
      Real.exp (-(a * (δ * ((j : ℝ) + 1)))) * (K * (L + a * (δ * ((j : ℝ) + 1))) + J) =
        (K * L + J) * g ^ (j + 1) + (K * a * δ) * (((j + 1 : ℕ) : ℝ) * g ^ (j + 1)) := by
    have hpow : Real.exp (-(a * (δ * ((j : ℝ) + 1)))) = g ^ (j + 1) := by
      rw [show g = Real.exp (-(a * δ)) from rfl, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow, Nat.cast_add, Nat.cast_one]
    ring
  simpa only [hterm] using (h0.mul_left (K * L + J)).add (h1.mul_left (K * a * δ))

/-- The unscaled finite conditional entropy defect on all surviving prefixes.
Constants are uniform over a positive rate interval and all schedules at the
specified mesh spacing. The angular multiplicity remains explicit. -/
theorem contactMeanPrefix_thermal_entropy_eventually_log_uniform {δ rMin rMax x₀ M B : ℝ}
    (hδ : 0 < δ) (hrMin : 0 < rMin) (hRates : rMin ≤ rMax) (hx₀ : 0 < x₀)
    (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {d : Mesh} {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀),
        d.δ = δ → rMin ≤ d.rate → d.rate ≤ rMax →
        massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
        ∀ (floor : ℕ) (π : Path t) (m : ℕ),
          1 < D d R floor → x₀ ≤ massLevel d R floor / R →
          (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
          |contactMeanPrefix t (contactSurprisalIncrement t) π m -
            thermalEntropyPrefix t (fun u => massLevel d R (prior t π u.val) / R) m| ≤
            K * (d.list.card : ℝ) * (1 + Real.log R) := by
  obtain ⟨Cν, CR, cν, cR, hCν, hCR, hcν, hcR, _, hthermalTV⟩ :=
    contactLaw_thermal_l1_uniform hδ hrMin hRates hx₀
  let cE := rMin * x₀ ^ 2
  let a := min (cν / 2) (min (cR / 2) (cE / 2))
  let C := 1 + (Cν * (8 / cν ^ 2) + CR * (2 / cR))
  let Ctail := 2 / (1 - Real.exp (-(rMin * x₀ * δ)))
  let J := Ctail * (2 / cE)
  let L := 6 + Real.log (1 + M / δ)
  let W (j : ℕ) := Real.exp (-(a * (δ * ((j : ℝ) + 1)))) *
    (C * (L + a * (δ * ((j : ℝ) + 1))) + J)
  have hcE : 0 < cE := by dsimp only [cE]; positivity
  have ha : 0 < a := lt_min (half_pos hcν) (lt_min (half_pos hcR) (half_pos hcE))
  have haν : a ≤ cν / 2 := min_le_left _ _
  have haR : a ≤ cR / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have haE : a ≤ cE / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hCpos := zero_lt_one.trans_le hC
  have hCtail : 0 ≤ Ctail := div_nonneg (by norm_num)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))).le
  have hJ : 0 ≤ J := mul_nonneg hCtail (by positivity)
  have hlogM : 0 ≤ Real.log (1 + M / δ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hL : 0 ≤ L := add_nonneg (by norm_num) hlogM
  have hW : Summable W := entropy_frequency_summable (K := C) (L := L) (J := J) ha hδ
  have hW₀ (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity
  have htotalW : 0 ≤ ∑' j, W j := tsum_nonneg hW₀
  refine ⟨B * ∑' j, W j, mul_nonneg hB htotalW, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 C)] with
    R hRbig d F s₀ t hdδ hrateLo hrateHi hstart hround floor π m hfloor hxFloor hstay
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hRbig
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hR₂ := sq_pos_of_pos hR
  have hCR₂ : C ≤ R ^ 2 := (le_max_right 1 C).trans (hRbig.trans
    (by simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hR₁ hR.le))
  have hlogR := Real.log_nonneg hR₁
  have hlogC := Real.log_nonneg hC
  have hlogCap := alphabet_log_le hR₁ hM hstart
  rw [hdδ] at hlogCap
  let thermal (u : t.Port) := thermalEntropyContact t (massLevel d R (prior t π u.val) / R) u
  let finite (u : t.Port) := ∑ k : Fin (s₀ + 1),
    contactLaw t u (prior t π u.val) k.val * contactSurprisalIncrement t u (prior t π u.val) k
  have hport (u : t.Port) (hu : u.val < m) :
      |finite u - thermal u| ≤ ((1 + Real.log R) / R ^ 2) * W (t.freq u - 1) := by
    let s := prior t π u.val
    let ν := δ * (t.freq u : ℝ)
    let E := Real.exp (-(a * ν))
    let ε := C / R ^ 2 * E
    let v := thinnedGeometricParameter (contactThermalParameter t u s) (contactThermalTransmission t u s)
    have hsCap : s ≤ s₀ := Nat.sub_le _ _
    have hD := hfloor.trans_le (dimension_mono d hR (hstay u hu))
    have hs : s ≠ 0 := by
      intro h
      change 1 < D d R s at hD
      rw [h, zeroLevel] at hD
      exact (Nat.lt_irrefl 1) hD
    have he : ¬ exception t u s := fun h =>
      (Nat.lt_irrefl 1) (h.2.2.2 ▸ hD)
    have hx : x₀ ≤ massLevel d R s / R := hxFloor.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hstay u hu))
          (div_pos (hdδ ▸ hδ) hR).le) hR.le)
    have hν₀ : 0 ≤ ν := mul_nonneg hδ.le (Nat.cast_nonneg _)
    have hνcap : ν ≤ R ^ 2 := by
      simpa only [hdδ, ν] using port_frequency_le_scale_sq t hR₁ u
    have hEpos : 0 < E := Real.exp_pos _
    have hE₁ : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hν₀))
    have hεpos : 0 < ε := mul_pos (div_pos hCpos hR₂) hEpos
    have hε₁ : ε ≤ 1 := (mul_le_of_le_one_right (div_nonneg hCpos.le hR₂.le) hE₁).trans
      ((div_le_one hR₂).mpr hCR₂)
    have hνTV := sq_mul_exp_le_frequency hcν haν hν₀
    have hRTV := exp_scale_remainder_le_frequency hcR ha.le haR hR hνcap
    have hdist : (∑' k, |contactLaw t u s k - contactThermalWeight t u s k|) ≤ ε := by
      calc
        _ ≤ Cν / R ^ 2 * (ν ^ 2 * Real.exp (-(cν * ν))) + CR * Real.exp (-(cR * R ^ 2)) :=
          by simpa only [neg_mul, ν] using hthermalTV t hR hdδ hrateLo hrateHi u s hs he hx
        _ ≤ Cν / R ^ 2 * ((8 / cν ^ 2) * E) + CR * ((2 / cR) / R ^ 2 * E) :=
          add_le_add (mul_le_mul_of_nonneg_left hνTV (by positivity))
            (mul_le_mul_of_nonneg_left hRTV hCR)
        _ = ((C - 1) / R ^ 2) * E := by dsimp only [C]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hR₂.le) hEpos.le
    have hlogε : Real.log ε = Real.log C - 2 * Real.log R - a * ν := by
      change Real.log (C / R ^ 2 * Real.exp (-(a * ν))) = _
      rw [Real.log_mul (div_pos hCpos hR₂).ne' hEpos.ne', Real.log_div hCpos.ne' hR₂.ne',
        Real.log_pow, Real.log_exp, Nat.cast_ofNat]
      rfl
    have hmod : 2 + Real.log (s₀ + 1 : ℝ) - Real.log ε ≤ (1 + Real.log R) * (L + a * ν) := by
      rw [hlogε]
      dsimp only [L]
      have h := mul_nonneg hlogR
        (show 0 ≤ 2 + Real.log (1 + M / δ) + a * ν by positivity)
      nlinarith only [h, hlogCap, hlogC]
    have hexcess : v ^ (s₀ + 1) * (geometricOccupationEntropy v - (s₀ + 1 : ℝ) * Real.log v) ≤
        J / R ^ 2 * E := by
      have h := contactThermalEntropy_excess_le t hR u hsCap hs hrMin hrateLo hx₀ hx
      dsimp only at h
      rw [hdδ] at h
      calc
        _ ≤ Ctail * Real.exp (-(cE * R ^ 2)) := h
        _ ≤ Ctail * ((2 / cE) / R ^ 2 * E) := mul_le_mul_of_nonneg_left
          (exp_scale_remainder_le_frequency hcE ha.le haE hR hνcap) hCtail
        _ = _ := by dsimp only [J]; ring
    have hent := contactLaw_entropy_thermal_error t hR u hsCap hs he hεpos.le hε₁ hdist
    have hthermal : geometricOccupationEntropy v = thermal u :=
      contactThermalEntropy_eq_nThermal t hR u hs
    have hfinite : finite u = ∑ k : Fin (s₀ + 1), entropyWeight (contactLaw t u s k.val) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [contactSurprisalIncrement, entropyWeight, mul_neg, neg_mul, s]
    have hfreq := (t.whole.mapsTo (Set.mem_univ (t.index u))).2.1
    have hindex : (((t.freq u - 1 : ℕ) : ℝ) + 1) = (t.freq u : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hfreq
    have hWfreq : W (t.freq u - 1) = E * (C * (L + a * ν) + J) := by
      simp only [W, hindex, E, ν]
    calc
      _ ≤ ε * (2 + Real.log (s₀ + 1 : ℝ) - Real.log ε) +
          v ^ (s₀ + 1) * (geometricOccupationEntropy v - (s₀ + 1 : ℝ) * Real.log v) := by
        rw [hfinite, ← hthermal]
        exact hent
      _ ≤ ε * ((1 + Real.log R) * (L + a * ν)) + J / R ^ 2 * E :=
        add_le_add (mul_le_mul_of_nonneg_left hmod hεpos.le) hexcess
      _ ≤ ε * ((1 + Real.log R) * (L + a * ν)) + (1 + Real.log R) * (J / R ^ 2 * E) :=
        add_le_add le_rfl (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hlogR))
      _ = _ := by rw [hWfreq]; dsimp only [ε]; ring
  change |(∑ u : t.Port, if u.val < m then finite u else 0) -
    ∑ u : t.Port, if u.val < m then thermal u else 0| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hports : (∑ u : t.Port, W (t.freq u - 1)) ≤
      (t.rounds : ℝ) * ((d.list.card : ℝ) * ∑' j, W j) := by
    rw [thermalPorts_sum t (fun _ j => W j), Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hW.sum_le_tsum _ (fun j _ => hW₀ j)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hroundW : (∑ u : t.Port, W (t.freq u - 1)) ≤
      (B * R ^ 2) * ((d.list.card : ℝ) * ∑' j, W j) :=
    hports.trans (mul_le_mul_of_nonneg_right hround (by positivity))
  calc
    _ ≤ ∑ u : t.Port, ((1 + Real.log R) / R ^ 2) * W (t.freq u - 1) := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : u.val < m
      · simpa only [ite_eq_left hu] using hport u hu
      · simp only [ite_eq_right hu, sub_self, abs_zero]
        positivity [hW₀ (t.freq u - 1)]
    _ = ((1 + Real.log R) / R ^ 2) * (∑ u : t.Port, W (t.freq u - 1)) := by
      rw [Finset.mul_sum]
    _ ≤ ((1 + Real.log R) / R ^ 2) * ((B * R ^ 2) * ((d.list.card : ℝ) * ∑' j, W j)) :=
      mul_le_mul_of_nonneg_left hroundW (by positivity)
    _ = _ := by field_simp [hR.ne']

/-- For a fixed mesh, the full unscaled finite entropy defect grows at most as
`1 + log R` through a quadratic number of rounds. -/
theorem contactMeanPrefix_thermal_entropy_eventually_log {d : Mesh} {F : Barrier} {x₀ M B : ℝ}
    (hx₀ : 0 < x₀) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℝ in atTop,
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
        massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
        ∀ (floor : ℕ) (π : Path t) (m : ℕ),
          1 < D d R floor → x₀ ≤ massLevel d R floor / R →
          (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
          |contactMeanPrefix t (contactSurprisalIncrement t) π m -
            thermalEntropyPrefix t (fun u => massLevel d R (prior t π u.val) / R) m| ≤
            K * (1 + Real.log R) := by
  obtain ⟨K, hK, h⟩ := contactMeanPrefix_thermal_entropy_eventually_log_uniform
    d.positive.2.1 d.positive.2.2.2.2.2.1 (le_rfl : d.rate ≤ d.rate) hx₀ hM hB
  refine ⟨K * (d.list.card : ℝ), by positivity, ?_⟩
  filter_upwards [h] with R hR
  exact fun t => hR t rfl le_rfl le_rfl

/-- The same finite entropy defect is uniformly `o(R)` on the fluctuation scale. -/
theorem contactMeanPrefix_thermal_entropy_eventually_sublinear {d : Mesh} {F : Barrier}
    {x₀ M B ε : ℝ} (hx₀ : 0 < x₀) (hM : 0 ≤ M) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 0 < R ∧
      ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
        massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
        ∀ (floor : ℕ) (π : Path t) (m : ℕ),
          1 < D d R floor → x₀ ≤ massLevel d R floor / R →
          (∀ u : t.Port, u.val < m → floor ≤ prior t π u.val) →
          |contactMeanPrefix t (contactSurprisalIncrement t) π m -
            thermalEntropyPrefix t (fun u => massLevel d R (prior t π u.val) / R) m| ≤ ε * R := by
  obtain ⟨K, _, h⟩ := contactMeanPrefix_thermal_entropy_eventually_log (d := d) (F := F) hx₀ hM hB
  have hconst : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
  have hlog : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlim : Tendsto (fun R : ℝ => K * (1 + Real.log R) / R) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, add_div, add_zero, mul_zero] using (hconst.add hlog).const_mul K
  filter_upwards [h, hlim.eventually (gt_mem_nhds hε), eventually_gt_atTop (0 : ℝ)] with
    R hbound hsmall hR
  refine ⟨hR, ?_⟩
  intro s₀ t hstart hround floor π m hfloor hxFloor hstay
  exact (hbound t hstart hround floor π m hfloor hxFloor hstay).trans
    ((div_le_iff₀ hR).mp (le_of_lt hsmall))

end QG.Scalar.Records
