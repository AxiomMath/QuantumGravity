import QG.Scalar.BlackHoles.Records.Histories.CanonicalThermalLipschitz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Frequency-summable control of the thermal entropy rate at fixed mesh. -/

noncomputable section
open scoped Classical NNReal

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Scalar.Barriers

private theorem amplitudeA_le_from_deriv (s : Species) (l : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hderiv : ∀ z ≥ b, ‖deriv (amplitudeA s l) z‖ ≤ c) {z : ℝ} (hz : b ≤ z) :
    ‖amplitudeA s l z‖ ≤ ‖amplitudeA s l b‖ + c * z := by
  have hdiff (y : ℝ) (hy : y ∈ Set.Ici b) : DifferentiableAt ℝ (amplitudeA s l) y :=
    ((amplitude_smooth s l 1).1.differentiableOn (by norm_num)).differentiableAt
      (lt_mem_nhds (hb.trans_le hy))
  have hconv : Convex ℝ (Set.Ici b) := convex_Ici b
  have hnorm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    hdiff hderiv hconv (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hz)] at hnorm
  linarith [norm_sub_norm_le (amplitudeA s l z) (amplitudeA s l b),
    mul_le_mul_of_nonneg_left (sub_le_self z hb.le) hc]

/-- The entropy derivative is at most a constant times frequency on a compact positive mass
interval. The constant is uniform over the finite angular list and all mesh frequencies. -/
theorem thermalOccupation_log_bound (d : Mesh) (F : Barrier) {x₀ x₁ : ℝ} (hx₀ : 0 < x₀)
    (hx₁ : x₀ ≤ x₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ∈ d.list, ∀ (j : ℕ) {x : ℝ}, x ∈ Set.Icc x₀ x₁ →
      Real.log (1 + (nThermal d F x i j)⁻¹) ≤ K * (d.δ * ((j : ℝ) + 1)) := by
  let b := x₀ * d.δ
  have hδ := d.positive.2.1
  have hr := d.positive.2.2.2.2.2.1
  have hb : 0 < b := mul_pos hx₀ hδ
  have hx₁pos := hx₀.trans_le hx₁
  have hmode (i : ModeIndex) := amplitudeA_deriv_uniform i.type i.degree hb
  choose C hC hbound using hmode
  let H (i : ModeIndex) := ‖amplitudeA i.type i.degree b‖ / d.δ + C i * x₁
  have hH (i : ModeIndex) : 0 ≤ H i :=
    add_nonneg (div_nonneg (norm_nonneg _) hδ.le) (mul_nonneg (hC i) hx₁pos.le)
  let B := ∑ i ∈ d.list, H i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hH i
  refine ⟨2 * d.rate * x₁ + 2 * B, by positivity, ?_⟩
  intro i hi j x hx
  let w := d.δ * ((j : ℝ) + 1)
  let z := x * w
  let u := 2 * d.rate * x * w
  let a := ‖F.A i.type i.degree z‖
  have hδw : d.δ ≤ w := by
    dsimp only [w]
    nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) j)]
  have hw := hδ.trans_le hδw
  have hxpos := hx₀.trans_le hx.1
  have hz : b ≤ z := by
    dsimp only [b, z]
    exact mul_le_mul hx.1 hδw hδ.le hxpos.le
  have hzpos := hb.trans_le hz
  have hu : 0 < u := by dsimp only [u]; positivity
  have hau : a ≤ B * w := by
    have hline : H i ≤ B := Finset.single_le_sum (fun m _ => hH m) hi
    have hbase : ‖amplitudeA i.type i.degree b‖ ≤
        (‖amplitudeA i.type i.degree b‖ / d.δ) * w := by
      calc
        _ = (‖amplitudeA i.type i.degree b‖ / d.δ) * d.δ := by
          rw [div_mul_cancel₀ _ hδ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hδw (by positivity)
    have hvar : C i * z ≤ (C i * x₁) * w := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.2 hw.le) (hC i)
    calc
      a = ‖amplitudeA i.type i.degree z‖ := by
        dsimp only [a]
        rw [(barrier_unique F barrierAt i.high hzpos).1]
        rfl
      _ ≤ ‖amplitudeA i.type i.degree b‖ + C i * z :=
        amplitudeA_le_from_deriv i.type i.degree hb (hC i) (hbound i) hz
      _ ≤ H i * w := by
        dsimp only [H]
        rw [add_mul]
        exact add_le_add hbase hvar
      _ ≤ B * w := mul_le_mul_of_nonneg_right hline hw.le
  have ha := one_le_A F i.high hzpos
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  have he := Real.exp_pos u
  have hn : nThermal d F x i j = (a ^ 2 * (Real.exp u - 1))⁻¹ := by
    dsimp only [nThermal, a, z, u, w]
    rw [Γ, norm_inv, inv_pow, mul_comm d.δ, div_eq_mul_inv]
    simp only [mul_inv_rev, mul_comm]
  have hlog : Real.log (1 + (nThermal d F x i j)⁻¹) ≤ Real.log (Real.exp u * a ^ 2) := by
    have hnpos := nThermal_pos d F hxpos i j
    apply Real.log_le_log (by positivity)
    rw [hn, inv_inv]
    calc
      _ ≤ a ^ 2 + a ^ 2 * (Real.exp u - 1) := by linarith
      _ = _ := by ring
  rw [Real.log_mul he.ne' (pow_ne_zero _ hapos.ne'), Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  have hloga := Real.log_le_sub_one_of_pos hapos
  have hrate : u ≤ (2 * d.rate * x₁) * w := by
    dsimp only [u]
    gcongr
    exact hx.2
  rw [add_mul]
  nlinarith

private theorem boson_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt boson (Real.log (1 + x⁻¹)) x := by
  have h₁ : 0 < 1 + x := by positivity
  have hplus : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
    simpa only [id_eq] using (hasDerivAt_id x).const_add 1
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 + x)⁻¹ x :=
    (hplus.log h₁.ne').congr_deriv (by simp [div_eq_mul_inv])
  have hprod := (hplus.mul hlog).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne'))
  have hfrac : (1 + x) / x = 1 + x⁻¹ := by field_simp; ring
  have hlogeq : Real.log (1 + x⁻¹) = Real.log (1 + x) - Real.log x := by
    rw [← hfrac, Real.log_div h₁.ne' hx.ne']
  convert hprod using 1
  · rfl
  · rw [hlogeq]
    simp only [id_eq, one_mul, mul_inv_cancel₀ hx.ne', mul_inv_cancel₀ h₁.ne']
    ring

private theorem boson_abs_sub_le_of_log {a b K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haK : Real.log (1 + a⁻¹) ≤ K) (hbK : Real.log (1 + b⁻¹) ≤ K) :
    |boson a - boson b| ≤ K * |a - b| := by
  let S := Set.Icc (min a b) (max a b)
  have hmin : 0 < min a b := lt_min ha hb
  have haS : a ∈ S := ⟨min_le_left _ _, le_max_left _ _⟩
  have hbS : b ∈ S := ⟨min_le_right _ _, le_max_right _ _⟩
  have hKmin : Real.log (1 + (min a b)⁻¹) ≤ K := by
    rcases le_total a b with hab | hba
    · rwa [min_eq_left hab]
    · rwa [min_eq_right hba]
  have hdiff (x : ℝ) (hx : x ∈ S) : DifferentiableAt ℝ boson x :=
    (boson_hasDerivAt (hmin.trans_le hx.1)).differentiableAt
  have hderiv (x : ℝ) (hx : x ∈ S) : ‖deriv boson x‖ ≤ K := by
    have hxpos := hmin.trans_le hx.1
    rw [(boson_hasDerivAt hxpos).deriv, Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr hxpos.le)))]
    exact (Real.log_le_log (by positivity)
      (add_le_add_right ((inv_le_inv₀ hxpos hmin).2 hx.1) 1)).trans hKmin
  have hconv : Convex ℝ S := convex_Icc _ _
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) hdiff hderiv hconv hbS haS

/-- A common summable Lipschitz envelope for the actual entropy increments at a fixed mesh. -/
theorem thermalProduction_lipschitz_envelope (d : Mesh) (F : Barrier) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) :
    ∃ L : ℕ → ℝ, Summable L ∧ (∀ j, 0 ≤ L j) ∧
      ∀ i ∈ d.list, ∀ (j : ℕ) {x y : ℝ}, x ∈ Set.Icc x₀ x₁ → y ∈ Set.Icc x₀ x₁ →
        |boson (nThermal d F x i j) - boson (nThermal d F y i j)| ≤ L j * |x - y| := by
  obtain ⟨K, hK, hlog⟩ := thermalOccupation_log_bound d F hx₀ hx₁
  obtain ⟨L, hL, hL₀, henergy⟩ := thermalSummand_lipschitz_envelope d F hx₀
  refine ⟨fun j => K * L j, hL.mul_left K, fun j => mul_nonneg hK (hL₀ j), ?_⟩
  intro i hi j x y hx hy
  let w := d.δ * ((j : ℝ) + 1)
  have hw : 0 < w := by have := d.positive.2.1; dsimp only [w]; positivity
  have h₁ := boson_abs_sub_le_of_log (nThermal_pos d F (hx₀.trans_le hx.1) i j)
    (nThermal_pos d F (hx₀.trans_le hy.1) i j) (hlog i hi j hx) (hlog i hi j hy)
  have h₂ := henergy i hi j hx.1 hy.1
  change |(-w) * nThermal d F x i j - (-w) * nThermal d F y i j| ≤ _ at h₂
  rw [← mul_sub, abs_mul, abs_neg, abs_of_pos hw] at h₂
  refine h₁.trans ?_
  change (K * w) * |nThermal d F x i j - nThermal d F y i j| ≤ (K * L j) * |x - y|
  rw [mul_assoc K w, mul_assoc K (L j)]
  exact mul_le_mul_of_nonneg_left h₂ hK

theorem production_lipschitzOnWith (d : Mesh) (F : Barrier) {x₀ x₁ : ℝ} (hx₀ : 0 < x₀)
    (hx₁ : x₀ ≤ x₁) : ∃ K : ℝ≥0, LipschitzOnWith K (production d F) (Set.Icc x₀ x₁) := by
  obtain ⟨L, hL, hL₀, hbound⟩ := thermalProduction_lipschitz_envelope d F hx₀ hx₁
  let S : ℝ := ∑' j, L j
  let K : ℝ := (∑ _i ∈ d.list, S) / τ₀ d
  have hδ := d.positive.2.1
  have hv := d.positive.2.2.2.2.1.1
  have hτ : 0 < τ₀ d := by unfold τ₀; positivity
  have hS : 0 ≤ S := tsum_nonneg hL₀
  have hK : 0 ≤ K := div_nonneg (Finset.sum_nonneg fun _ _ => hS) hτ.le
  refine ⟨⟨K, hK⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  let g (z : ℝ) (i : ModeIndex) (j : ℕ) := boson (nThermal d F z i j)
  have hline (i : ModeIndex) (hi : i ∈ d.list) :
      |(∑' j, g x i j) - (∑' j, g y i j)| ≤ S * |x - y| := by
    have hp (j : ℕ) : ‖g x i j - g y i j‖ ≤ L j * |x - y| := hbound i hi j hx hy
    have hsx : Summable (g x i) := production_summable d F (hx₀.trans_le hx.1) i
    have hsy : Summable (g y i) := production_summable d F (hx₀.trans_le hy.1) i
    have hs := hL.mul_right |x - y|
    have hnorm : Summable (fun j => ‖g x i j - g y i j‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hp hs
    rw [← hsx.tsum_sub hsy, ← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hp hs).trans_eq tsum_mul_right)
  rw [Real.dist_eq, Real.dist_eq]
  change |(∑ i ∈ d.list, ∑' j, g x i j) / τ₀ d - (∑ i ∈ d.list, ∑' j, g y i j) / τ₀ d| ≤
    K * |x - y|
  rw [← sub_div, abs_div, abs_of_pos hτ, ← Finset.sum_sub_distrib]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum hline)) hτ.le).trans_eq ?_
  rw [← Finset.sum_mul]
  dsimp only [K]
  ring

private theorem boson_norm_le_of_log {n B : ℝ} (hn : 0 < n)
    (hB : Real.log (1 + n⁻¹) ≤ B) : ‖boson n‖ ≤ (1 + B) * n := by
  have hplus : 0 < 1 + n := by positivity
  have hlog : 0 ≤ Real.log (1 + n⁻¹) :=
    Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr hn.le))
  have hlog' : 0 ≤ Real.log (1 + n) := Real.log_nonneg (le_add_of_nonneg_right hn.le)
  have heq : Real.log (1 + n⁻¹) = Real.log (1 + n) - Real.log n := by
    rw [← show (1 + n) / n = 1 + n⁻¹ by field_simp; ring,
      Real.log_div hplus.ne' hn.ne']
  have hboson : boson n = Real.log (1 + n) + n * Real.log (1 + n⁻¹) := by
    rw [boson, heq]
    ring
  rw [hboson, Real.norm_of_nonneg (add_nonneg hlog' (mul_nonneg hn.le hlog))]
  have h₁ := Real.log_le_sub_one_of_pos hplus
  have h₂ := mul_le_mul_of_nonneg_left hB hn.le
  nlinarith

/-- The fixed-mesh entropy summands and their shifted frequency tails decay geometrically,
uniformly on the compact positive mass interval and over its finite angular list. -/
theorem thermalProduction_geometric_tail (d : Mesh) (F : Barrier) {x₀ x₁ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : x₀ ≤ x₁) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ B : ℝ, 0 ≤ B ∧
      (∀ i ∈ d.list, ∀ (j : ℕ) {x : ℝ}, x ∈ Set.Icc x₀ x₁ →
        ‖boson (nThermal d F x i j)‖ ≤ B * q ^ (j + 1)) ∧
      (∀ i ∈ d.list, ∀ (N : ℕ) {x : ℝ}, x ∈ Set.Icc x₀ x₁ →
        (∑' j : ℕ, ‖boson (nThermal d F x i (N + j))‖) ≤ B * q ^ (N + 1) / (1 - q)) := by
  obtain ⟨K, hK, hlog⟩ := thermalOccupation_log_bound d F hx₀ hx₁
  have hδ := d.positive.2.1
  let r := d.rate
  have hr : 0 < r := d.positive.2.2.2.2.2.1
  let q := Real.exp (-(r * x₀ * d.δ))
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hD : 0 < 1 - q ^ 2 := sub_pos.mpr (pow_lt_one₀ hq.le hq₁ (by decide))
  let w (j : ℕ) := d.δ * ((j : ℝ) + 1)
  have hw (j : ℕ) : 0 < w j := by dsimp only [w]; positivity
  have hgeom := summable_geometric_of_lt_one hq.le hq₁
  have hlin : Summable (fun j : ℕ => ((j : ℝ) + 1) * q ^ (j + 1)) := by
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by simpa only [Real.norm_of_nonneg hq.le] using hq₁)
    simpa only [Nat.cast_add, Nat.cast_one, pow_one] using (summable_nat_add_iff 1).mpr hs
  let g (j : ℕ) := (1 + K * w j) * q ^ (j + 1)
  have hsum : Summable g := by
    convert ((summable_nat_add_iff 1).mpr hgeom).add (hlin.mul_left (K * d.δ)) using 1
    funext j
    dsimp only [g, w, Pi.add_apply]
    ring
  have hg (j : ℕ) : 0 ≤ g j := by dsimp only [g]; positivity
  let M : ℝ := ∑' j, g j
  let B := M / (1 - q ^ 2)
  have hB : 0 ≤ B := div_nonneg (tsum_nonneg hg) hD.le
  have hpoint (i : ModeIndex) (hi : i ∈ d.list) (j : ℕ) {x : ℝ}
      (hx : x ∈ Set.Icc x₀ x₁) : ‖boson (nThermal d F x i j)‖ ≤ B * q ^ (j + 1) := by
    have hxpos := hx₀.trans_le hx.1
    let u := 2 * r * x * w j
    let p := Real.exp (-u)
    have hu : 0 < u := by dsimp only [u]; positivity
    have hp : p ≤ q ^ (j + 1) * q ^ (j + 1) := by
      have hexp : q ^ (j + 1) * q ^ (j + 1) = Real.exp (-(2 * r * x₀ * w j)) := by
        dsimp only [q, w]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ 2 * r by positivity)) (hw j).le
      unfold u
      linarith
    have hpower : q ^ (j + 1) ≤ q := by
      rw [pow_succ]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq.le hq₁.le : q ^ j ≤ 1) hq.le
    have hp₂ : p ≤ q ^ 2 := hp.trans (by
      rw [pow_two]
      exact mul_le_mul hpower hpower (pow_nonneg hq.le _) hq.le)
    have hpE : p * Real.exp u = 1 := by dsimp only [p]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hden : (1 - q ^ 2) * Real.exp u ≤ Real.exp u - 1 := by
      nlinarith [mul_le_mul_of_nonneg_right hp₂ (Real.exp_pos u).le]
    have hocc : nThermal d F x i j ≤ (q ^ (j + 1) * q ^ (j + 1)) / (1 - q ^ 2) := by
      have hΓ := (transmission_bounds F i.high (mul_pos hxpos (hw j))).2
      have hden₀ : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
      have heq : nThermal d F x i j = Γ F i.type i.degree (x * w j) / (Real.exp u - 1) := by
        dsimp only [nThermal, w, u, r]
        rw [mul_comm ((j : ℝ) + 1) d.δ]
      rw [heq]
      calc
        _ ≤ 1 / (Real.exp u - 1) := div_le_div_of_nonneg_right hΓ hden₀.le
        _ ≤ 1 / ((1 - q ^ 2) * Real.exp u) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos hD (Real.exp_pos u)) hden
        _ = p / (1 - q ^ 2) := by
          simp only [p, Real.exp_neg, mul_inv_rev, div_eq_mul_inv, one_mul]
        _ ≤ _ := div_le_div_of_nonneg_right hp hD.le
    calc
      _ ≤ (1 + K * w j) * nThermal d F x i j :=
        boson_norm_le_of_log (nThermal_pos d F hxpos i j) (hlog i hi j hx)
      _ ≤ (1 + K * w j) * ((q ^ (j + 1) * q ^ (j + 1)) / (1 - q ^ 2)) :=
        mul_le_mul_of_nonneg_left hocc (by positivity)
      _ = (g j / (1 - q ^ 2)) * q ^ (j + 1) := by dsimp only [g]; ring
      _ ≤ B * q ^ (j + 1) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hsum.le_tsum j (fun k _ => hg k)) hD.le)
        (pow_nonneg hq.le _)
  refine ⟨q, hq, hq₁, B, hB, hpoint, ?_⟩
  intro i hi N x hx
  have hshift (j : ℕ) : N + j + 1 = (N + 1) + j := by omega
  have hpt (j : ℕ) : ‖boson (nThermal d F x i (N + j))‖ ≤
      (B * q ^ (N + 1)) * q ^ j := by
    simpa only [hshift, pow_add, ← mul_assoc] using hpoint i hi (N + j) hx
  have hg' := hgeom.mul_left (B * q ^ (N + 1))
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hg'
  refine (hs.tsum_le_tsum hpt hg').trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq.le hq₁, div_eq_mul_inv]


end QG.Scalar.Records
