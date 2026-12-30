import QG.ScalarModel.BlackHoles.Binding
import QG.Boson.Pulse.Geometry

/-! Central configurations in the calibration's actual unshifted no-hard row. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH

private def rowScale (i : ℕ) : ℝ := (i : ℝ)^4
private def rowHalfCount (i : ℕ) : ℕ := i^8

private theorem rowScale_top : Tendsto rowScale atTop atTop :=
  (tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop

private theorem eventual_power_lt {p q A B : ℝ} (hpq : p < q) (hB : 0 < B) :
    ∀ᶠ a : ℝ in atTop, A * a^p < B * a^q := by
  have hq : 0 < q-p := sub_pos.mpr hpq
  filter_upwards [(tendsto_rpow_atTop hq).eventually_gt_atTop (A/B),
    eventually_gt_atTop (0 : ℝ)] with a ha ha₀
  have h₁ := (div_lt_iff₀ hB).mp ha
  have h₂ := mul_lt_mul_of_pos_right h₁ (Real.rpow_pos_of_pos ha₀ p)
  rwa [mul_comm (a ^ (q-p)), mul_assoc, ← Real.rpow_add ha₀, sub_add_cancel] at h₂

private def rowLeg {b : Radius} (p : Body.Calibration b) (a : ℝ) : ℝ :=
  (p.κ ^ (-8/3 : ℝ) / 2) * a ^ (-1/3 : ℝ)

private theorem rowLeg_pos {b : Radius} (p : Body.Calibration b) {a : ℝ} (ha : 0 < a) :
    0 < rowLeg p a := by unfold rowLeg; positivity [p.price.1]

private theorem rowLeg_bands {b : Radius} (p : Body.Calibration b) :
    ∀ᶠ a : ℝ in atTop,
      a^(-2/5 : ℝ) < rowLeg p a ∧ rowLeg p a < a^(-1/4 : ℝ) ∧
      a^(-3/4 : ℝ) < rowLeg p a ∧
      2 * a^(-3/5 : ℝ) < rowLeg p a ∧ rowLeg p a < a/25 := by
  have hα : 0 < p.κ ^ (-8/3 : ℝ) / 2 := by positivity [p.price.1]
  filter_upwards [eventual_power_lt (A := 1) (p := -2/5) (q := -1/3) (by norm_num) hα,
    eventual_power_lt (A := p.κ ^ (-8/3 : ℝ) / 2) (B := 1) (p := -1/3) (q := -1/4)
      (by norm_num) zero_lt_one,
    eventual_power_lt (A := 1) (p := -3/4) (q := -1/3) (by norm_num) hα,
    eventual_power_lt (A := 2) (p := -3/5) (q := -1/3) (by norm_num) hα,
    eventual_power_lt (A := p.κ ^ (-8/3 : ℝ) / 2) (B := 1/25) (p := -1/3) (q := 1)
      (by norm_num) (by norm_num)] with a hf₀ hf₁ hl hm hh
  simp only [one_mul] at hf₀ hf₁ hl
  rw [Real.rpow_one, one_div_mul_eq_div] at hh
  exact ⟨hf₀, hf₁, hl, hm, hh⟩

private theorem rowLeg_price {b : Radius} (p : Body.Calibration b) {a : ℝ} (ha : 0 < a) :
    Body.charge p false (a * (2*a^2 * rowLeg p a)) = a := by
  have hκ := p.price.1
  have he : a * (2*a^2 * rowLeg p a) = (a/p.κ)^(8/3 : ℝ) := by
    have ha' : a * a^2 * a^(-1/3 : ℝ) = a^(8/3 : ℝ) := by
      calc
        _ = a^(1 : ℝ) * a^(2 : ℝ) * a^(-1/3 : ℝ) := by simp
        _ = _ := by rw [← Real.rpow_add ha, ← Real.rpow_add ha]; norm_num
    calc
      _ = (a * a^2 * a^(-1/3 : ℝ)) * p.κ^(-8/3 : ℝ) := by unfold rowLeg; ring
      _ = (a / p.κ) ^ (8/3 : ℝ) := by
        rw [ha', Real.div_rpow ha.le hκ.le,
          show (-8/3 : ℝ) = -(8/3) by ring, Real.rpow_neg hκ.le]
        rfl
  rw [he, Body.charge, Body.kappa]
  simp only [Bool.false_eq_true, ite_false, mul_one, ← Real.rpow_mul (div_nonneg ha.le hκ.le)]
  rw [show (8/3 : ℝ) * (3/8) = 1 by norm_num, Real.rpow_one]
  field_simp [hκ.ne']

private def pairedShell {n : ℕ} (v : Space3) : Shell (n+n) :=
  Fin.addCases (fun _ => v) (fun _ => -v)

private theorem pairedShell_sum {n : ℕ} (v : Space3) :
    ∑ j : Fin (n+n), pairedShell v j = 0 := by
  simp only [pairedShell, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg, add_neg_cancel]

private theorem pairedShell_frequency {n : ℕ} (c : Constants) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin (n+n)) : frequency c (pairedShell ((t/c.length) • axis 0) j) = t := by
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hV : frequency c ((t/c.length) • axis 0) = t := by
    rw [frequency, norm_smul, Real.norm_of_nonneg (div_nonneg ht hL.le), Boson.Pulse.axis_norm,
      mul_one, mul_comm c.length, div_mul_cancel₀ t hL.ne']
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [pairedShell, Fin.addCases_left] using hV
  · intro i
    simpa only [pairedShell, Fin.addCases_right, frequency, norm_neg] using hV

/-- Opposite filling pairs realize the exact centre price and zero total
momentum inside the calibrated no-hard row, with all frequency inequalities
strict. This statement is about the central configurations of their
positive-measure neighbourhoods. -/
theorem sharpNoHard_row_centre (c : Constants) {b : Radius} (p : Body.Calibration b) :
    ∀ᶠ i : ℕ in atTop, ∃ k : Shell (rowHalfCount i + rowHalfCount i),
      (∑ j, k j) = 0 ∧
      Body.price p c (rowScale i) false k = rowScale i ∧
      (∀ j, frequency c (k j) ∈ Ioo ((rowScale i)^(-2/5 : ℝ)) ((rowScale i)^(-1/4 : ℝ))) ∧
      Body.row p c (rowScale i) false false 0 k (fun _ => sc) := by
  filter_upwards [rowScale_top.eventually (rowLeg_bands p),
    rowScale_top.eventually (eventually_ge_atTop (2 : ℝ))] with i hbands ha
  let a := rowScale i
  let n := rowHalfCount i
  let t := rowLeg p a
  let k : Shell (n+n) := pairedShell ((t/c.length) • axis 0)
  have ha₀ : 0 < a := by dsimp [a]; linarith
  have ht : 0 < t := rowLeg_pos p ha₀
  have hfr (j : Fin (n+n)) : frequency c (k j) = t := pairedShell_frequency c ht.le j
  have hcap : ((n+n : ℕ) : ℝ) = 2*a^2 := by
    dsimp [n, a, rowHalfCount, rowScale]
    push_cast
    ring
  obtain ⟨hf₀, hf₁, hl, hm, hh⟩ := hbands
  have hfill (j : Fin (n+n)) : frequency c (k j) ∈ Body.filling a := by
    rw [hfr]
    exact ⟨hf₀.le,hf₁.le⟩
  have hlow (j : Fin (n+n)) : frequency c (k j) ∉ Body.low a := by
    rw [hfr]
    exact fun h => hl.not_ge h.2
  have hhard (j : Fin (n+n)) : frequency c (k j) ∉ Body.hardBand a := by
    rw [hfr]
    exact fun h => hh.not_gt h.1
  have hmarker (j : Fin (n+n)) : ¬ Body.secondMarker a (frequency c (k j)) := by
    rw [hfr, Body.secondMarker]
    have h₀ : 0 < a^(-3/5 : ℝ) := Real.rpow_pos_of_pos ha₀ _
    intro hc
    linarith [(abs_le.mp hc).2]
  have hlSum : Body.bandSum c k (Body.low a) = 0 := by simp [Body.bandSum, hlow]
  have hfSum : Body.bandSum c k (Body.filling a) = 2*a^2*t := by
    unfold Body.bandSum
    rw [Finset.sum_congr rfl (g := fun _ => t) fun j _ => (ite_eq_left (hfill j)).trans (hfr j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcap]
  have hprice : Body.price p c a false k = a := by
    simpa [Body.price, hlSum, hfSum] using rowLeg_price p ha₀
  have hsum : (∑ j, k j) = 0 := pairedShell_sum _
  refine ⟨k, hsum, hprice, fun j => ?_, ?_⟩
  · rw [hfr]
    exact ⟨hf₀,hf₁⟩
  · change Body.row p c a false false 0 k (fun _ => sc)
    unfold Body.row
    simp only [hlSum, hprice, Bool.false_eq_true, ite_false, sub_zero, sub_self, hsum,
      smul_zero, add_zero, norm_zero, abs_zero]
    refine ⟨Real.rpow_nonneg ha₀.le _, ?_, Real.rpow_nonneg ha₀.le _, ?_,
      fun j => Or.inr (Or.inl (hfill j)), Or.inl ?_, not_false, ?_, Real.rpow_nonneg ha₀.le _⟩
    · rw [hcap]
      have hb : (2 : ℝ)^3 ≤ a^3 := pow_le_pow_left₀ (by norm_num) ha _
      have h₄ : (2 : ℝ)^2 ≤ a^2 := pow_le_pow_left₀ (by norm_num) ha _
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg a)]
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg ha₀.le _)
    · simp [Body.num, hmarker]
    · simp [Body.num, hhard]

end QG.Scalar.Fields
