import QG.Scalar.BlackHoles.Binding.Pressure.FillingCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Occupation counts for the passive list of `sp:V:marked` and `sp:V:profile`. -/

noncomputable section

open scoped BigOperators
namespace QG.Scalar.Laboratory
open QG.Scalar.Binding

private def dyad (j : ℕ) : ℝ := 2 ^ j

private def bose (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-x))

private theorem dyad_pos (j : ℕ) : 0 < dyad j := by
  unfold dyad
  positivity

private theorem dyad_mono : StrictMono dyad :=
  pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)

private theorem bose_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ bose x := by
  unfold bose
  exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (sub_le_self _ (Real.exp_nonneg _)))

private theorem bose_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : bose y ≤ bose x := by
  unfold bose
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) _))

private theorem bose_eq_log {x : ℝ} (hx : 0 < x) :
    bose x = Real.log (1 + (Real.exp x - 1)⁻¹) := by
  unfold bose
  rw [← Real.log_inv, Real.exp_neg]
  congr 1
  have h : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  field_simp [(Real.exp_pos x).ne', h]
  ring

private theorem bose_le_log {x : ℝ} (hx : 0 < x) :
    bose x ≤ Real.log (1 + x⁻¹) := by
  rw [bose_eq_log hx]
  have he : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  exact Real.log_le_log (by positivity) (add_le_add_right
    (inv_anti₀ hx (show x ≤ Real.exp x - 1 by linarith [Real.add_one_le_exp x])) 1)

private theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1+x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)
  linarith only [h]

private theorem bose_le_inv {x : ℝ} (hx : 0 < x) : bose x ≤ x⁻¹ :=
  (bose_le_log hx).trans (log_one_add_le (inv_nonneg.mpr hx.le))

private theorem bose_le_fourth {x : ℝ} (hx : 0 < x) : bose x ≤ 24 / x ^ 4 := by
  rw [bose_eq_log hx]
  have he : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  refine (log_one_add_le (inv_nonneg.mpr he.le)).trans ?_
  have hsum := Real.sum_le_exp_of_nonneg hx.le 5
  norm_num [Finset.sum_range_succ] at hsum
  have h : x ^ 4 / 24 ≤ Real.exp x - 1 := by
    linarith only [hsum, hx.le, pow_nonneg hx.le 2, pow_nonneg hx.le 3]
  simpa only [inv_div] using inv_anti₀ (by positivity : 0 < x ^ 4 / 24) h

private theorem sum_dyad_pow_le (n k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range (n+1), dyad j ^ k) ≤ 2 * dyad n ^ k := by
  induction n with
  | zero => simp [dyad]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hg : 2 * dyad n ^ k ≤ dyad (n+1) ^ k := by
      rw [show dyad (n+1) = dyad n * 2 by simp [dyad, pow_succ], mul_pow]
      have htwo : (2 : ℝ) ≤ 2 ^ k := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
      linarith only [mul_le_mul_of_nonneg_left htwo (pow_nonneg (dyad_pos n).le k)]
    linarith only [ih, hg]

private theorem sum_dyad_inv_Ico_le (n N : ℕ) :
    (∑ j ∈ Finset.Ico (n+1) N, (dyad j)⁻¹) ≤ (dyad n)⁻¹ := by
  by_cases h : n+1 ≤ N
  · rw [show (∑ j ∈ Finset.Ico (n+1) N, (dyad j)⁻¹) =
        ∑ j ∈ Finset.Ico (n+1) N, (1/2 : ℝ) ^ j by simp [dyad, inv_pow, one_div],
      geom_sum_Ico' (by norm_num : (1/2 : ℝ) ≠ 1) h]
    have hid : (1/2 : ℝ) ^ (n+1) = (dyad n)⁻¹ / 2 := by
      rw [pow_succ, one_div, inv_pow, dyad, div_eq_mul_inv]
    rw [hid]
    norm_num
    linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) N]
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    exact inv_nonneg.mpr (dyad_pos _).le

private theorem sum_bose_full {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, dyad j ^ 3 * bose (β * dyad j)) ≤ 50 * β⁻¹ ^ 3 := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_inv₀ hβ).mpr hβ₁)
    (by norm_num : (1 : ℝ) < 2)
  change dyad n ≤ β⁻¹ at hn
  change β⁻¹ < dyad (n+1) at hn'
  have hs (j : ℕ) : 0 ≤ dyad j ^ 3 * bose (β * dyad j) :=
    mul_nonneg (pow_nonneg (dyad_pos j).le _) (bose_nonneg (mul_pos hβ (dyad_pos j)))
  let f (j : ℕ) := dyad j ^ 3 * bose (β * dyad j)
  have hsmall : (∑ j ∈ Finset.range (n+1), f j) ≤ 2 * β⁻¹ ^ 3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), β⁻¹ * dyad j ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have h := mul_le_mul_of_nonneg_left (bose_le_inv (mul_pos hβ (dyad_pos j)))
          (pow_nonneg (dyad_pos j).le 3)
        refine h.trans_eq ?_
        field_simp [hβ.ne', (dyad_pos j).ne']
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have h := (sum_dyad_pow_le n 2 (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyad_pos n).le hn 2) (by norm_num))
        calc
          _ ≤ β⁻¹ * (2 * β⁻¹ ^ 2) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hβ.le)
          _ = _ := by ring
  have hlarge (L : ℕ) : (∑ j ∈ Finset.Ico (n+1) L, f j) ≤ 48 * β⁻¹ ^ 3 := by
    have hcut : (dyad n)⁻¹ ≤ 2 * β := by
      apply (inv_le_iff_one_le_mul₀ (dyad_pos n)).mpr
      rw [show dyad (n+1) = dyad n * 2 by simp [dyad, pow_succ]] at hn'
      have h := (inv_lt_iff_one_lt_mul₀ hβ).mp hn'
      linarith only [h]
    calc
      _ ≤ ∑ j ∈ Finset.Ico (n+1) L, (24 * β⁻¹ ^ 4) * (dyad j)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        refine (mul_le_mul_of_nonneg_left (bose_le_fourth (mul_pos hβ (dyad_pos j)))
          (pow_nonneg (dyad_pos j).le 3)).trans_eq ?_
        field_simp [hβ.ne', (dyad_pos j).ne']
      _ ≤ (24 * β⁻¹ ^ 4) * (2 * β) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_dyad_inv_Ico_le n L).trans hcut) (by positivity)
      _ = _ := by field_simp [hβ.ne']; norm_num
  have hsub : Finset.range N ⊆ Finset.range (max N (n+1)) :=
    Finset.range_mono (le_max_left _ _)
  have hsplit : (∑ j ∈ Finset.range (n+1), f j) +
      (∑ j ∈ Finset.Ico (n+1) (max N (n+1)), f j) =
      ∑ j ∈ Finset.range (max N (n+1)), f j := by
    rw [Finset.sum_range_add_sum_Ico _ (le_max_right _ _)]
  calc
    _ ≤ ∑ j ∈ Finset.range (max N (n+1)), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hs j)
    _ ≤ _ := by rw [← hsplit]; linarith only [hsmall, hlarge (max N (n+1))]

variable {N : ℕ} {Mode : Fin N → Type*} [∀ j, Fintype (Mode j)]

/-- The full passive occupation count, with cube prices bounded below by their
shell sizes in fixed units, and at most `C d^3` sites in a shell of size `d`. -/
theorem oneDatePassive_log_card_le {price : (Σ j, Mode j) → ℝ} {U C : ℝ}
    (hU : 1 ≤ U) (hC : 0 ≤ C) (hprice : ∀ (j : Fin N) i, (2 : ℝ) ^ (j : ℕ) ≤ price ⟨j, i⟩)
    (hcard : ∀ j, (Fintype.card (Mode j) : ℝ) ≤ C * ((2 : ℝ) ^ (j : ℕ)) ^ 3) :
    Real.log ((affordableOccupations price U).card : ℝ) ≤ (1 + 50 * C) * U ^ (3/4 : ℝ) := by
  let β := U ^ (-1/4 : ℝ)
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hβ : 0 < β := Real.rpow_pos_of_pos hU₀ _
  have hβ₁ : β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hU (by norm_num)
  have hp (i : Σ j, Mode j) : 0 < price i :=
    (dyad_pos i.1).trans_le (hprice i.1 i.2)
  have henergy : β * U = U ^ (3/4 : ℝ) := by
    dsimp [β]
    conv_lhs => rw [show U ^ (-1/4 : ℝ) * U = U ^ (-1/4 : ℝ) * U ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hU₀]
    norm_num
  have hscale : β⁻¹ ^ 3 = U ^ (3/4 : ℝ) := by
    dsimp [β]
    rw [← Real.rpow_neg hU₀.le, ← Real.rpow_natCast, ← Real.rpow_mul hU₀.le]
    norm_num
  have hsum : (∑ i, bose (β * price i)) ≤ C * (50 * β⁻¹ ^ 3) := by
    rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ j : Fin N, C * (dyad j ^ 3 * bose (β * dyad j)) := by
        apply Finset.sum_le_sum
        intro j _
        have ht : 0 ≤ bose (β * dyad j) := bose_nonneg (mul_pos hβ (dyad_pos j))
        calc
          _ ≤ ∑ _i : Mode j, bose (β * dyad j) :=
            Finset.sum_le_sum fun i _ => bose_antitone (mul_pos hβ (dyad_pos j))
              (mul_le_mul_of_nonneg_left (hprice j i) hβ.le)
          _ = (Fintype.card (Mode j) : ℝ) * bose (β * dyad j) := by simp
          _ ≤ _ := by
            have hj : (Fintype.card (Mode j) : ℝ) ≤ C * dyad j ^ 3 := hcard j
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hj ht
      _ ≤ _ := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => dyad j ^ 3 * bose (β * dyad j))]
        exact mul_le_mul_of_nonneg_left (sum_bose_full hβ hβ₁ N) hC
  calc
    _ ≤ β * U + ∑ i, bose (β * price i) :=
      affordableOccupations_log_card_le hp hβ hU₀.le
    _ ≤ _ := by rw [henergy, ← hscale]; linarith only [hsum]

/-- Keep the original cube prices and retain only configurations with at most
`r` particles outside the cheap shells. The zero tuple is included. -/
def oneDatePassiveOccupations (price : (Σ j, Mode j) → ℝ) (U D : ℝ) (r : ℕ) :
    Finset ((Σ j, Mode j) → ℕ) := by
  classical
  exact (affordableOccupations price U).filter fun k =>
    (∑ i, if D < (2 : ℝ) ^ (i.1 : ℕ) then k i else 0) ≤ r

theorem mem_oneDatePassiveOccupations {price : (Σ j, Mode j) → ℝ}
    {U D : ℝ} {r : ℕ} {k : (Σ j, Mode j) → ℕ} (hp : ∀ i, 0 < price i) :
    k ∈ oneDatePassiveOccupations price U D r ↔
      occupationPrice price k ≤ U ∧
      (∑ i, if D < (2 : ℝ) ^ (i.1 : ℕ) then k i else 0) ≤ r := by
  classical
  rw [oneDatePassiveOccupations, Finset.mem_filter, mem_affordableOccupations hp]

/-- The accessible shells between the price floor and the actual ceiling
contain at most a cubic number of sites. Empty shells may occur anywhere. -/
theorem oneDatePassive_site_card_le {U C : ℝ} (hU : 1 ≤ U) (hC : 0 ≤ C)
    (hcard : ∀ j : Fin N, (Fintype.card (Mode j) : ℝ) ≤ C * ((2 : ℝ) ^ (j : ℕ)) ^ 3)
    (htruncated : ∀ j : Fin N, U < (2 : ℝ) ^ (j : ℕ) → Fintype.card (Mode j) = 0) :
    (Fintype.card (Σ j, Mode j) : ℝ) ≤ 2 * C * U ^ 3 := by
  classical
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hU (by norm_num : (1 : ℝ) < 2)
  change dyad n ≤ U at hn
  change U < dyad (n+1) at hn'
  have hc (j : Fin N) : (Fintype.card (Mode j) : ℝ) ≤
      if (j : ℕ) < n+1 then C * dyad j ^ 3 else 0 := by
    split_ifs with hj
    · exact hcard j
    · have hz := htruncated j (hn'.trans_le (dyad_mono.monotone (le_of_not_gt hj)))
      simp [hz]
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ j : Fin N, (if (j : ℕ) < n+1 then C * dyad j ^ 3 else 0) :=
      Finset.sum_le_sum fun j _ => hc j
    _ ≤ ∑ j ∈ Finset.range (n+1), C * dyad j ^ 3 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < n+1 then C * dyad j ^ 3 else 0), ← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ =>
        mul_nonneg hC (pow_nonneg (dyad_pos j).le _))
      intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hs := (sum_dyad_pow_le n 3 (by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyad_pos n).le hn 3) (by norm_num))
      exact (mul_le_mul_of_nonneg_left hs hC).trans_eq (by ring)

private theorem bose_cheap {U D d : ℝ} (hU : 0 < U) (hD : 0 < D)
    (hd : 0 < d) (hdD : d ≤ D) :
    bose (D ^ 3 / U * d) ≤ Real.log (1 + U / D ^ 4) + D / d := by
  have hpos : 0 < D ^ 3 / U * d := by positivity
  have hb : 1 + (D ^ 3 / U * d)⁻¹ ≤ (1 + U / D ^ 4) * (D/d) := by
    have he : (D ^ 3 / U * d)⁻¹ = (U / D ^ 4) * (D/d) := by
      field_simp
    rw [he, add_mul, one_mul]
    exact add_le_add_left ((one_le_div hd).mpr hdD) _
  refine (bose_le_log hpos).trans ((Real.log_le_log (by positivity) hb).trans ?_)
  rw [Real.log_mul (by positivity) (by positivity)]
  exact add_le_add_right ((Real.log_le_sub_one_of_pos (div_pos hD hd)).trans (by linarith)) _

private theorem sum_bose_cheap {U D : ℝ} (hU : 0 < U) (hD : 1 ≤ D) (N : ℕ) :
    (∑ j ∈ Finset.range N, if dyad j ≤ D then
      dyad j ^ 3 * bose (D ^ 3 / U * dyad j) else 0) ≤
        2 * D ^ 3 * (1 + Real.log (1 + U / D ^ 4)) := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hD (by norm_num : (1 : ℝ) < 2)
  change dyad n ≤ D at hn
  change D < dyad (n+1) at hn'
  have hD₀ := zero_lt_one.trans_le hD
  let L := Real.log (1 + U / D ^ 4)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [show 0 ≤ U / D ^ 4 by positivity])
  rw [← Finset.sum_filter]
  have hab : (Finset.range N).filter (fun j => dyad j ≤ D) ⊆ Finset.range (n+1) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra! h
    exact (not_le_of_gt (hn'.trans_le (dyad_mono.monotone h))) hj.2
  calc
    _ ≤ ∑ j ∈ (Finset.range N).filter (fun j => dyad j ≤ D),
        (L * dyad j ^ 3 + D * dyad j ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      refine (mul_le_mul_of_nonneg_left (bose_cheap hU hD₀ (dyad_pos j) h)
        (pow_nonneg (dyad_pos j).le _)).trans_eq ?_
      change dyad j ^ 3 * (L + D / dyad j) = _
      rw [mul_add, mul_comm (dyad j ^ 3) L]
      congr 1
      field_simp [(dyad_pos j).ne']
    _ ≤ ∑ j ∈ Finset.range (n+1), (L * dyad j ^ 3 + D * dyad j ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hab
        (fun j _ _ => add_nonneg (mul_nonneg hL (pow_nonneg (dyad_pos j).le _))
          (mul_nonneg hD₀.le (pow_nonneg (dyad_pos j).le _)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h3 : (∑ j ∈ Finset.range (n+1), dyad j ^ 3) ≤ 2 * D ^ 3 :=
        (sum_dyad_pow_le n 3 (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyad_pos n).le hn 3) (by norm_num))
      have h2 : (∑ j ∈ Finset.range (n+1), dyad j ^ 2) ≤ 2 * D ^ 2 :=
        (sum_dyad_pow_le n 2 (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (dyad_pos n).le hn 2) (by norm_num))
      calc
        _ ≤ L * (2 * D ^ 3) + D * (2 * D ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h3 hL) (mul_le_mul_of_nonneg_left h2 hD₀.le)
        _ = _ := by change _ = 2 * D ^ 3 * (1 + L); ring

/-- A fixed price for each exceptional particle gives the logarithmic exception
cost even when the cheap list is empty. The number of sites is the number
after restricting to those accessible at the occupation ceiling. -/
theorem oneDatePassive_log_card_le_with_exceptions {price : (Σ j, Mode j) → ℝ}
    {U D C : ℝ} (hU : 0 < U) (hC : 0 ≤ C)
    (hprice : ∀ (j : Fin N) i, (2 : ℝ) ^ (j : ℕ) ≤ price ⟨j, i⟩)
    (hcard : ∀ j, (Fintype.card (Mode j) : ℝ) ≤ C * ((2 : ℝ) ^ (j : ℕ)) ^ 3) (r : ℕ) :
    Real.log ((oneDatePassiveOccupations price U D r).card : ℝ) ≤
      (if 1 ≤ D then (1 + 2 * C) * D ^ 3 * (1 + Real.log (1 + U / D ^ 4)) else 0) +
        r * Real.log (2 + Fintype.card (Σ j, Mode j)) + 1 := by
  classical
  let β := if 1 ≤ D then D ^ 3 / U else 1
  let Q : ℝ := Fintype.card (Σ j, Mode j)
  let γ := Real.log (2 + Q)
  let p (i : Σ j, Mode j) := if dyad i.1 ≤ D then β * price i else γ
  let E := (if 1 ≤ D then D ^ 3 else 0) + r * γ
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hγ : 0 < γ := Real.log_pos (by linarith)
  have hβ : 0 < β := by
    dsimp [β]
    split_ifs with hh
    · have hh₀ := zero_lt_one.trans_le hh
      positivity
    · norm_num
  have hp (i : Σ j, Mode j) : 0 < price i :=
    (dyad_pos i.1).trans_le (hprice i.1 i.2)
  have hp' (i : Σ j, Mode j) : 0 < p i := by
    dsimp [p]
    split_ifs
    · exact mul_pos hβ (hp i)
    · exact hγ
  have hE : 0 ≤ E := by
    dsimp [E]
    split_ifs with hh
    · have hh₀ := zero_lt_one.trans_le hh
      positivity
    · positivity
  have hsplit (k : (Σ j, Mode j) → ℕ) :
      occupationPrice p k =
        β * (∑ i, if dyad i.1 ≤ D then price i * k i else 0) +
        γ * (∑ i, if dyad i.1 ≤ D then 0 else (k i : ℝ)) := by
    rw [occupationPrice, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p]
    split_ifs <;> ring
  have hsub : oneDatePassiveOccupations price U D r ⊆ affordableOccupations p E := by
    intro k hk
    have hh : k ∈ affordableOccupations price U ∧
        (∑ i, if D < (2 : ℝ) ^ (i.1 : ℕ) then k i else 0) ≤ r := Finset.mem_filter.mp hk
    obtain ⟨hk, hr⟩ := hh
    have hk₁ := (mem_affordableOccupations hp).mp hk
    have hex : (∑ i, if dyad i.1 ≤ D then 0 else (k i : ℝ)) ≤ (r : ℝ) := by
      exact_mod_cast (show (∑ i, if dyad i.1 ≤ D then 0 else k i) ≤ r by
        convert hr using 1
        apply Finset.sum_congr rfl
        intro i _
        change (if dyad i.1 ≤ D then 0 else k i) = (if D < dyad i.1 then k i else 0)
        by_cases h : dyad i.1 ≤ D
        · simp [h, not_lt_of_ge h]
        · simp [h, lt_of_not_ge h])
    have hcheap : β * (∑ i, if dyad i.1 ≤ D then price i * k i else 0) ≤
        (if 1 ≤ D then D ^ 3 else 0) := by
      split_ifs with hh
      · have hsum : (∑ i, if dyad i.1 ≤ D then price i * k i else 0) ≤ occupationPrice price k := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hp i).le (Nat.cast_nonneg _)
        refine (mul_le_mul_of_nonneg_left (hsum.trans hk₁) hβ.le).trans_eq ?_
        rw [show β = D ^ 3 / U by simp [β, hh], div_mul_cancel₀ _ hU.ne']
      · have hn (i : Σ j, Mode j) : ¬ dyad i.1 ≤ D :=
          fun hi => hh ((by simpa [dyad] using
            dyad_mono.monotone (Nat.zero_le (i.1 : ℕ)) : (1 : ℝ) ≤ dyad i.1).trans hi)
        simp [hn]
    apply (mem_affordableOccupations hp').mpr
    rw [hsplit]
    exact add_le_add hcheap (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hex hγ.le)
  have hnonzero : 0 < ((oneDatePassiveOccupations price U D r).card : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Finset.card_pos.mpr
    refine ⟨fun _ => 0, Finset.mem_filter.mpr ⟨(mem_affordableOccupations hp).mpr ?_, ?_⟩⟩
    · simpa [occupationPrice] using hU.le
    · simp
  have hlog := (Real.log_le_log hnonzero (Nat.cast_le.mpr (Finset.card_le_card hsub))).trans
    (affordableOccupations_log_card_le hp' (by norm_num : (0 : ℝ) < 1) hE)
  simp only [one_mul] at hlog
  change _ ≤ E + ∑ i, bose (p i) at hlog
  have hbad : (∑ i : Σ j, Mode j, if dyad i.1 ≤ D then 0 else bose γ) ≤ 1 := by
    have hγb : bose γ ≤ (1 + Q)⁻¹ := by
      rw [bose_eq_log hγ, Real.exp_log (by positivity : 0 < 2+Q)]
      simpa only [show 2 + Q - 1 = 1 + Q by ring] using
        log_one_add_le (show 0 ≤ (1+Q)⁻¹ by positivity)
    calc
      _ ≤ ∑ _i : Σ j, Mode j, (1+Q)⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · positivity
        · exact hγb
      _ = Q / (1+Q) := by simp [Q, div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hgood : (∑ i : Σ j, Mode j, if dyad i.1 ≤ D then bose (β * price i) else 0) ≤
      if 1 ≤ D then 2 * C * D ^ 3 * (1 + Real.log (1 + U / D ^ 4)) else 0 := by
    split_ifs with hh
    · rw [show β = D ^ 3 / U by simp [β, hh], Fintype.sum_sigma]
      calc
        _ ≤ ∑ j : Fin N, C * (if dyad j ≤ D then
            dyad j ^ 3 * bose (D ^ 3 / U * dyad j) else 0) := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs with hj
          · have hD₀ := zero_lt_one.trans_le hh
            have hP : 0 < D ^ 3 / U * dyad j := mul_pos (by positivity) (dyad_pos j)
            calc
              _ ≤ ∑ _i : Mode j, bose (D ^ 3 / U * dyad j) :=
                Finset.sum_le_sum fun i _ => bose_antitone hP
                  (mul_le_mul_of_nonneg_left (hprice j i) (by positivity))
              _ = (Fintype.card (Mode j) : ℝ) * bose (D ^ 3 / U * dyad j) := by simp
              _ ≤ _ := by
                have hj' : (Fintype.card (Mode j) : ℝ) ≤ C * dyad j ^ 3 := hcard j
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hj' (bose_nonneg hP)
          · simp
        _ ≤ _ := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j =>
            if dyad j ≤ D then dyad j ^ 3 * bose (D ^ 3 / U * dyad j) else 0)]
          have hb := mul_le_mul_of_nonneg_left (sum_bose_cheap hU hh N) hC
          exact hb.trans_eq (by ring)
    · have hn (i : Σ j, Mode j) : ¬ dyad i.1 ≤ D :=
        fun hi => hh ((by simpa [dyad] using
          dyad_mono.monotone (Nat.zero_le (i.1 : ℕ)) : (1 : ℝ) ≤ dyad i.1).trans hi)
      simp [hn]
  have hpsum : (∑ i, bose (p i)) =
      (∑ i : Σ j, Mode j, if dyad i.1 ≤ D then bose (β * price i) else 0) +
      (∑ i : Σ j, Mode j, if dyad i.1 ≤ D then 0 else bose γ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p]
    split_ifs <;> simp
  rw [hpsum] at hlog
  change _ ≤ _ + r * γ + 1
  by_cases hh : 1 ≤ D
  · rw [ite_eq_left hh] at hgood ⊢
    have hL : 0 ≤ Real.log (1+U/D^4) := by
      have hD₀ := zero_lt_one.trans_le hh
      exact Real.log_nonneg (by linarith [show 0 ≤ U/D^4 by positivity])
    dsimp [E] at hlog
    rw [ite_eq_left hh] at hlog
    nlinarith only [hlog, hbad, hgood, mul_nonneg (pow_nonneg (zero_lt_one.trans_le hh).le 3) hL]
  · rw [ite_eq_right hh] at hgood ⊢
    dsimp [E] at hlog
    rw [ite_eq_right hh] at hlog
    linarith only [hlog, hbad, hgood]

end QG.Scalar.Laboratory
