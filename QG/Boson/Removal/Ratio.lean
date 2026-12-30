import QG.Boson.Removal.Cost

noncomputable section
open Filter MeasureTheory
namespace QG.Boson.Removal
open ScalarModel

def leg (h s : ℝ) (k : Space3) : ℝ := h * ‖k‖ + s

private theorem leg_nonneg {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) (k : Space3) :
    0 ≤ leg h s k := by
  unfold leg
  positivity

private theorem J_join {d n : ℕ} (ω : Space3 → ℝ) (a : Modes d) (x : Modes n) :
    J ω (join a x) = J ω x + ∑ i, ω (a.1 i) := by
  simp only [J, join, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

private theorem scalar_ratios (m : ℕ) {A B T L : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hA : T ≤ A) (hB : T ≤ B) (hmax : max A B ≤ T * L) (hdiff : |A - B| ≤ L) :
    A ^ m / B ^ (m + 1) ≤ ((m : ℝ) + 1) * L ^ (m + 1) / T ∧
      |A ^ m / B ^ m - 1| ≤ ((m : ℝ) + 1) * L ^ (m + 1) / T := by
  have hTpos : 0 < T := by linarith
  have hApos : 0 < A := hTpos.trans_le hA
  have hBpos : 0 < B := hTpos.trans_le hB
  constructor
  · calc
      _ ≤ (T * L) ^ m / T ^ (m + 1) :=
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ hApos.le ((le_max_left A B).trans hmax) _)
          (pow_nonneg hBpos.le _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hTpos.le hB _))
      _ = L ^ m / T := by rw [mul_pow, pow_succ']; field_simp
      _ ≤ _ := by
        gcongr
        calc
          L ^ m ≤ L ^ (m + 1) := pow_le_pow_right₀ hL (Nat.le_succ m)
          _ ≤ ((m : ℝ) + 1) * L ^ (m + 1) := by
            exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg m))
  · cases m with
    | zero => simp; positivity
    | succ m =>
      have hpow : |A ^ (m + 1) - B ^ (m + 1)| ≤ L * ((m : ℝ) + 1) * (T * L) ^ m := by
        calc
          _ ≤ |A - B| * ((m : ℝ) + 1) * max A B ^ m := by
            simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
              abs_of_pos hApos, abs_of_pos hBpos] using
                (abs_pow_sub_pow_le (a := A) (b := B) (n := m + 1))
          _ ≤ _ := by gcongr
      have hsub : |A ^ (m + 1) / B ^ (m + 1) - 1| =
          |A ^ (m + 1) - B ^ (m + 1)| / B ^ (m + 1) := by
        rw [div_sub_one (pow_ne_zero _ hBpos.ne'), abs_div, abs_of_pos (pow_pos hBpos _)]
      calc
        _ = _ := hsub
        _ ≤ (L * ((m : ℝ) + 1) * (T * L) ^ m) / T ^ (m + 1) :=
          (div_le_div_of_nonneg_right hpow (pow_nonneg hBpos.le _)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_left₀ hTpos.le hB _))
        _ = ((m : ℝ) + 1) * L ^ (m + 1) / T := by
          rw [mul_pow, pow_succ' T, pow_succ L]
          field_simp
        _ ≤ _ := by
          rw [Nat.cast_succ]
          apply div_le_div_of_nonneg_right _ hTpos.le
          exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
            (pow_le_pow_right₀ hL (Nat.le_succ (m + 1))) (by positivity) (by positivity)

private theorem sum_leg_bound {h s : ℝ} (hh : 0 ≤ h) (hs : 0 ≤ s) {d : ℕ}
    (a : Modes d) :
    (∑ i, leg h s (a.1 i)) ≤ (d : ℝ) * (h + s) * ∏ i, (1 + ‖a.1 i‖) := by
  have hprod (i : Fin d) : 1 + ‖a.1 i‖ ≤ ∏ j, (1 + ‖a.1 j‖) := by
    simpa only [max_eq_left (le_add_of_nonneg_right (norm_nonneg _))] using
      Finset.le_prod_max_one (Finset.mem_univ i) (fun j => 1 + ‖a.1 j‖)
  calc
    _ ≤ ∑ _ : Fin d, (h + s) * ∏ i, (1 + ‖a.1 i‖) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ (h + s) * (1 + ‖a.1 i‖) := by
          unfold leg
          nlinarith [mul_nonneg hs (norm_nonneg (a.1 i))]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hprod i) (add_nonneg hh hs)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]

private theorem leg_weight_lower {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) {k : Space3}
    (hk : k ≠ 0) : min 1 (Real.sqrt h) ≤ removalWeight k * Real.sqrt (min 1 (leg h s k)) := by
  by_cases he : 1 ≤ leg h s k
  · rw [min_eq_left he, Real.sqrt_one, mul_one, removalWeight]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right (le_of_not_ge he)]
    have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hp : ‖k‖ ^ (-1 / 2 : ℝ) = (Real.sqrt ‖k‖)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hr.le, Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.sqrt h := min_le_right _ _
      _ = (Real.sqrt ‖k‖)⁻¹ * Real.sqrt (h * ‖k‖) := by
        rw [Real.sqrt_mul hh.le]
        field_simp [(Real.sqrt_pos.2 hr).ne']
      _ ≤ (Real.sqrt ‖k‖)⁻¹ * Real.sqrt (leg h s k) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hs)) (by positivity)
      _ ≤ _ := by
        rw [removalWeight, hp]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem cost_weight_eq {ω : Space3 → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (p : ℕ) {d n : ℕ} (a : Modes d) (x : Modes n) :
    cost p a * weight ω a x =
      ((∏ i, (1 + ‖a.1 i‖) ^ p) *
        ∏ i, removalWeight (a.1 i) * Real.sqrt (min 1 (ω (a.1 i)))) /
        Real.sqrt (J ω x ^ d) := by
  have hmin (i : Fin d) : 0 ≤ min 1 (ω (a.1 i)) := le_min zero_le_one (hω _)
  rw [weight, Real.sqrt_div (Finset.prod_nonneg (fun i _ => hmin i)),
    Real.sqrt_prod _ (fun i _ => hmin i), mul_div_assoc, cost, Finset.prod_mul_distrib,
    mul_assoc, Finset.prod_mul_distrib, mul_div_assoc]

/-- A single coefficient bounds both energy ratios for up to two removed legs. -/
theorem ratio_bounds {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d e n : ℕ), d + e ≤ 2 →
      ∀ (a : Modes d) (b : Modes e) (x : Modes n),
        (∀ i, a.1 i ≠ 0) → (∀ i, b.1 i ≠ 0) →
        let ω := leg h s
        let A := J ω (join a x)
        let B := J ω (join b x)
        let R := C * cost (m + 1) a * cost (m + 1) b * weight ω a x * weight ω b x
        A ^ m / B ^ (m + 1) ≤ R ∧ |A ^ m / B ^ m - 1| ≤ R := by
  let c := min 1 (Real.sqrt h)
  let K := 1 + 2 * (h + s)
  have hc : 0 < c := lt_min zero_lt_one (Real.sqrt_pos.2 hh)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨((m : ℝ) + 1) * K ^ (m + 1) / c ^ 2, by positivity, ?_⟩
  intro d e n hde a b x ha hb ω A B R
  let T := J ω x
  let Sₐ := ∑ i, ω (a.1 i)
  let Sᵦ := ∑ i, ω (b.1 i)
  let Pₐ := ∏ i, (1 + ‖a.1 i‖)
  let Pᵦ := ∏ i, (1 + ‖b.1 i‖)
  let P := Pₐ * Pᵦ
  let L := K * P
  have hω : ∀ k, 0 ≤ ω k := leg_nonneg hh.le hs
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hω _)
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hSa : 0 ≤ Sₐ := Finset.sum_nonneg fun _ _ => hω _
  have hSb : 0 ≤ Sᵦ := Finset.sum_nonneg fun _ _ => hω _
  have hPa : 1 ≤ Pₐ := Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (norm_nonneg _)
  have hPb : 1 ≤ Pᵦ := Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (norm_nonneg _)
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hPa hPb
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hK hP
  have hdeg : (d : ℝ) + e ≤ 2 := by exact_mod_cast hde
  have hsum : 1 + Sₐ + Sᵦ ≤ L := by
    have hPaP : Pₐ ≤ P := le_mul_of_one_le_right (zero_le_one.trans hPa) hPb
    have hPbP : Pᵦ ≤ P := le_mul_of_one_le_left (zero_le_one.trans hPb) hPa
    have hₐ : Sₐ ≤ (d : ℝ) * (h + s) * P :=
      (sum_leg_bound hh.le hs a).trans (mul_le_mul_of_nonneg_left hPaP (by positivity))
    have hᵦ : Sᵦ ≤ (e : ℝ) * (h + s) * P :=
      (sum_leg_bound hh.le hs b).trans (mul_le_mul_of_nonneg_left hPbP (by positivity))
    calc
      _ ≤ (1 : ℝ) + ((d : ℝ) + e) * ((h + s) * P) := by linarith
      _ ≤ P + 2 * ((h + s) * P) := by gcongr
      _ = L := by dsimp [K, L]; ring
  have hA : A = T + Sₐ := J_join ω a x
  have hB : B = T + Sᵦ := J_join ω b x
  have hmax : max A B ≤ T * L := by
    have hmul : T * (1 + Sₐ + Sᵦ) ≤ T * L := mul_le_mul_of_nonneg_left hsum hTpos.le
    rw [max_le_iff, hA, hB]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hT) hSa, mul_nonneg (sub_nonneg.2 hT) hSb]
  have hdiff : |A - B| ≤ L := by rw [abs_le, hA, hB]; constructor <;> linarith
  obtain ⟨h₁, h₂⟩ := scalar_ratios m hT hL
    (hA ▸ le_add_of_nonneg_right hSa) (hB ▸ le_add_of_nonneg_right hSb) hmax hdiff
  have hlegs {j : ℕ} (v : Modes j) (hv : ∀ i, v.1 i ≠ 0) :
      c ^ j ≤ ∏ i, removalWeight (v.1 i) * Real.sqrt (min 1 (ω (v.1 i))) := by
    calc
      _ = ∏ _ : Fin j, c := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hc.le) (fun i _ => leg_weight_lower hh hs (hv i))
  have hweight {j : ℕ} (v : Modes j) (hv : ∀ i, v.1 i ≠ 0) :
      (∏ i, (1 + ‖v.1 i‖)) ^ (m + 1) * c ^ j / Real.sqrt (T ^ j) ≤
        cost (m + 1) v * weight ω v x := by
    rw [cost_weight_eq hω, ← Finset.prod_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hlegs v hv) (by positivity)) (Real.sqrt_nonneg _)
  have hden : Real.sqrt (T ^ (d + e)) ≤ T := by
    calc
      _ ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (pow_le_pow_right₀ hT hde)
      _ = T := Real.sqrt_sq hTpos.le
  have hprod :
      P ^ (m + 1) * c ^ 2 / T ≤
        (cost (m + 1) a * weight ω a x) * (cost (m + 1) b * weight ω b x) := by
    calc
      _ ≤ P ^ (m + 1) * c ^ (d + e) / Real.sqrt (T ^ (d + e)) := by
        apply div_le_div₀
        · positivity
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc.le hc₁ hde) (by positivity)
        · positivity
        · exact hden
      _ = (Pₐ ^ (m + 1) * c ^ d / Real.sqrt (T ^ d)) *
          (Pᵦ ^ (m + 1) * c ^ e / Real.sqrt (T ^ e)) := by
        dsimp only [P]
        rw [mul_pow, pow_add c, pow_add T, Real.sqrt_mul (pow_nonneg hTpos.le _), div_mul_div_comm]
        ring
      _ ≤ _ := mul_le_mul (hweight a ha) (hweight b hb) (by positivity)
        ((by positivity : 0 ≤ Pₐ ^ (m + 1) * c ^ d / Real.sqrt (T ^ d)).trans (hweight a ha))
  have hR : ((m : ℝ) + 1) * L ^ (m + 1) / T ≤ R := by
    calc
      _ = (((m : ℝ) + 1) * K ^ (m + 1) / c ^ 2) * (P ^ (m + 1) * c ^ 2 / T) := by
        dsimp only [L]
        rw [mul_pow]
        field_simp
      _ ≤ (((m : ℝ) + 1) * K ^ (m + 1) / c ^ 2) *
          ((cost (m + 1) a * weight ω a x) * (cost (m + 1) b * weight ω b x)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = R := by dsimp [R]; ring
  exact ⟨h₁.trans hR, h₂.trans hR⟩

/-- Every momentum in a finite active list is nonzero almost everywhere. -/
theorem ae_nonzero_momenta (d : ℕ) : ∀ᵐ a : Modes d ∂dm d, ∀ i, a.1 i ≠ 0 := by
  have h : ∀ᵐ a : Shell d ∂volume, ∀ i, a i ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure Space3)) i 0
  exact Measure.quasiMeasurePreserving_fst.ae h

end QG.Boson.Removal
