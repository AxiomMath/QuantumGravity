import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

/-! Quantitative control of signed-strength doubling for unphased vacuum exits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private graphBound_add_rare graphBound_smul_rare graphBound_radius_rare graphBound_zero_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c}

private theorem closingList_graphBend {p a D : ℝ} (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (ha : 0 < a) {v : x.H.E} (h₂ : x.F.energy.graphBound 2 v D) :
    x.F.energy.graphBound p v (a^(-p)*‖v‖ + a^(2-p)*D) := by
  let E := x.F.energy
  have hE := (freeOrbit x.F c.quantum).positive
  obtain ⟨z, hz, hzN⟩ := h₂
  let α := a^(-p)
  let β := a^(2-p)
  have hα : 0 ≤ α := Real.rpow_nonneg ha.le _
  have hβ : 0 ≤ β := Real.rpow_nonneg ha.le _
  let h := (fun _ : ℝ => (α : ℂ)) + (β : ℂ) • powerSymbol 2
  have hh : Measurable h := measurable_const.add ((powerMeas 2).const_smul _)
  have hg := graphAdd measurable_const ((powerMeas 2).const_smul (β : ℂ))
    (graphConst E v (α : ℂ)) (graphSmul (powerMeas 2) hz (β : ℂ))
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (powerMeas p) hh hg zero_le_one (by
    filter_upwards [positiveAE hE v] with e he
    let s := 1+e
    have hs : 0 < s := by dsimp [s]; positivity
    have hSymbol : h e = ((α + β*s^(2 : ℝ) : ℝ) : ℂ) := by
      simp only [h, powerSymbol, s, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_mul]
    rw [hSymbol, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ α + β*s^(2 : ℝ)),
      one_mul]
    change ‖((s^p : ℝ) : ℂ)‖ ≤ α + β*s^(2 : ℝ)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
    by_cases hcut : s ≤ a⁻¹
    · have hLow : s^p ≤ α := by
        simpa only [α, Real.inv_rpow ha.le, Real.rpow_neg ha.le] using
          Real.rpow_le_rpow hs.le hcut hp
      exact hLow.trans (le_add_of_nonneg_right (by positivity))
    · have hTail : s^(p-2) ≤ β := by
        have ht := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ha) (le_of_not_ge hcut) (sub_nonpos.mpr hp₂)
        simpa only [β, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_sub] using ht
      calc
        _ = s^(p-2)*s^(2 : ℝ) := by rw [← Real.rpow_add hs, sub_add_cancel]
        _ ≤ β*s^(2 : ℝ) := mul_le_mul_of_nonneg_right hTail (by positivity)
        _ ≤ _ := le_add_of_nonneg_left hα)
  refine ⟨y, hy, hyN.trans ?_⟩
  rw [one_mul]
  calc
    _ ≤ α*‖v‖ + β*‖z‖ := by
      simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        using norm_add_le ((α : ℂ) • v) ((β : ℂ) • z)
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hzN hβ) _

/-- The unphased difference quotient keeps both signs of the strength. -/
def closingList_exitQuotient (A : ℝ → x.H.E) (Ω : x.H.E) (b : ℝ) : x.H.E :=
  ((b : ℂ)⁻¹) • (A b - Ω)

private theorem closingList_quotient_error (A : ℝ → x.H.E) {Ω u : x.H.E}
    {b C : ℝ} (hb : b ≠ 0) (hTaylor : ‖A b - Ω - (b : ℂ) • u‖ ≤ C*b^2) :
    ‖closingList_exitQuotient A Ω b - u‖ ≤ C*|b| := by
  have hbn : 0 < |b| := abs_pos.mpr hb
  have hEq : closingList_exitQuotient A Ω b - u = ((b : ℂ)⁻¹) • (A b - Ω - (b : ℂ) • u) := by
    simp only [closingList_exitQuotient, smul_sub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb),
      one_smul]
  rw [hEq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hTaylor (inv_nonneg.mpr hbn.le)).trans_eq ?_
  rw [← sq_abs b]
  field_simp [hbn.ne']

private theorem closingList_quotient_high (A : ℝ → x.H.E) {Ω : x.H.E} {b K J : ℝ}
    (hA : x.F.energy.graphBound 2 (A b) K) (hΩ : x.F.energy.graphBound 2 Ω J) :
    x.F.energy.graphBound 2 (closingList_exitQuotient A Ω b) ((K+J)/|b|) := by
  have hminus := graphBound_smul_rare (x := x) (-1) hΩ
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at hminus
  have hDiff := graphBound_add_rare (x := x) hA hminus
  rw [← sub_eq_add_neg] at hDiff
  have hRes := graphBound_smul_rare (x := x) ((b : ℂ)⁻¹) hDiff
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_comm, ← div_eq_mul_inv] at hRes
  exact hRes

/-- With quadratic Hilbert control and a uniform upper graph on the exits,
one signed doubling costs O(|b|^(1-p)) in order p. -/
theorem closingList_exitQuotient_double (A : ℝ → x.H.E) {Ω u : x.H.E}
    {b C K J p : ℝ} (hb : b ≠ 0) (hp : p ∈ Ico (0 : ℝ) (1/2))
    (ht₁ : ‖A b - Ω - (b : ℂ) • u‖ ≤ C*b^2)
    (ht₂ : ‖A (2*b) - Ω - ((2*b : ℝ) : ℂ) • u‖ ≤ C*(2*b)^2)
    (h₁ : x.F.energy.graphBound 2 (A b) K) (h₂ : x.F.energy.graphBound 2 (A (2*b)) K)
    (hΩ : x.F.energy.graphBound 2 Ω J) :
    x.F.energy.graphBound p (closingList_exitQuotient A Ω (2*b) - closingList_exitQuotient A Ω b)
      ((3*C+(3/2)*(K+J))*|b|^(1-p)) := by
  let Q := closingList_exitQuotient A Ω
  have hb₂ : 2*b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hb₀ : 0 < |b| := abs_pos.mpr hb
  have habs : |2*b| = 2*|b| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h₁₀ := closingList_quotient_error A hb ht₁
  have h₂₀ := closingList_quotient_error A hb₂ ht₂
  have hNorm : ‖Q (2*b)-Q b‖ ≤ 3*C*|b| := by
    calc
      _ = ‖(Q (2*b)-u) - (Q b-u)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖Q (2*b)-u‖ + ‖Q b-u‖ := norm_sub_le _ _
      _ ≤ _ := by rw [habs] at h₂₀; linarith
  have hQ₁ := closingList_quotient_high A h₁ hΩ
  have hQ₂ := closingList_quotient_high A h₂ hΩ
  have hMinus := graphBound_smul_rare (x := x) (-1) hQ₁
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at hMinus
  have hHigh := graphBound_add_rare (x := x) hQ₂ hMinus
  rw [← sub_eq_add_neg, habs] at hHigh
  have hHigh' : x.F.energy.graphBound 2 (Q (2*b)-Q b) ((3/2)*(K+J)/|b|) := by
    convert hHigh using 1
    field_simp [hb₀.ne']
    ring
  refine graphBound_radius_rare (closingList_graphBend hp.1 (by linarith [hp.2]) hb₀ hHigh') ?_
  calc
    _ ≤ |b|^(-p)*(3*C*|b|) + |b|^(2-p)*((3/2)*(K+J)/|b|) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg hb₀.le _)) _
    _ = _ := by
      rw [div_eq_mul_inv, show |b|^(-p)*(3*C*|b|) = (3*C)*(|b|^(-p)*|b|) by ring,
        show |b|^(2-p)*(3/2*(K+J)*|b|⁻¹) = 3/2*(K+J)*(|b|^(2-p)*|b|⁻¹) by ring]
      have hp₁ : |b|^(-p)*|b| = |b|^(1-p) := by
        conv_lhs => arg 2; rw [← Real.rpow_one |b|]
        rw [← Real.rpow_add hb₀]
        congr 1
        ring
      have hp₂ : |b|^(2-p)*|b|⁻¹ = |b|^(1-p) := by
        conv_lhs => arg 2; rw [← Real.rpow_neg_one |b|]
        rw [← Real.rpow_add hb₀]
        congr 1
        ring
      rw [hp₁, hp₂, add_mul]

/-- Summing the actual doubling differences costs a geometric factor
independent of the number of doublings. -/
theorem closingList_exitQuotient_ladder (A : ℝ → x.H.E) {Ω u : x.H.E}
    {b C K J p : ℝ} (hb : b ≠ 0) (hp : p ∈ Ico (0 : ℝ) (1/2))
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (N : ℕ) (hΩ : x.F.energy.graphBound 2 Ω J)
    (hTaylor : ∀ k ≤ N, let t := (2 : ℝ)^k*b; ‖A t-Ω-(t : ℂ) • u‖ ≤ C*t^2)
    (hGraph : ∀ k ≤ N, x.F.energy.graphBound 2 (A ((2 : ℝ)^k*b)) K) :
    let t := (2 : ℝ)^N*b
    let r := (2 : ℝ)^(-(1-p))
    x.F.energy.graphBound p (closingList_exitQuotient A Ω t - closingList_exitQuotient A Ω b)
      ((3*C+(3/2)*(K+J))*r/(1-r)*|t|^(1-p)) := by
  let r := (2 : ℝ)^(-(1-p))
  let D := 3*C+(3/2)*(K+J)
  let P := D*r/(1-r)
  let t (i : ℕ) := (2 : ℝ)^i*b
  let Q := closingList_exitQuotient A Ω
  change x.F.energy.graphBound p (Q (t N) - Q b) (P*|t N|^(1-p))
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hp.2])
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := div_nonneg (mul_nonneg hD hr₀) (sub_pos.mpr hr₁).le
  have hRec : ∀ k ≤ N, x.F.energy.graphBound p (Q (t k)-Q b) (P*|t k|^(1-p)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa only [t, pow_zero, one_mul, sub_self] using
        graphBound_zero_rare (x := x) p (mul_nonneg hP (Real.rpow_nonneg (abs_nonneg b) (1-p)))
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := (Nat.le_succ k).trans hk
      have ht : t (k+1) = 2*t k := by simp only [t, pow_succ]; ring
      have ht₀ : t k ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hb
      have hT₁ := hTaylor k hk'
      have hT₂ := hTaylor (k+1) hk
      have hG₁ := hGraph k hk'
      have hG₂ := hGraph (k+1) hk
      change ‖A (t (k+1))-Ω-(t (k+1) : ℂ) • u‖ ≤ C*(t (k+1))^2 at hT₂
      change x.F.energy.graphBound 2 (A (t (k+1))) K at hG₂
      rw [ht] at hT₂ hG₂
      have hStep := closingList_exitQuotient_double A ht₀ hp hT₁ hT₂ hG₁ hG₂ hΩ
      rw [← ht] at hStep
      have hSum := graphBound_add_rare (x := x) (ih hk') hStep
      have hEq : Q (t k)-Q b + (Q (t (k+1))-Q (t k)) = Q (t (k+1))-Q b := by abel
      rw [hEq] at hSum
      refine graphBound_radius_rare hSum ?_
      have hRatio : |t k|^(1-p) = r*|t (k+1)|^(1-p) := by
        have hAbs : |t (k+1)| = 2*|t k| := by
          rw [ht, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
        rw [hAbs, Real.mul_rpow (by norm_num) (abs_nonneg _), ← mul_assoc]
        dsimp only [r]
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), neg_add_cancel, Real.rpow_zero, one_mul]
      have hPrice : (P+D)*r = P := by
        dsimp only [P]
        field_simp [(sub_pos.mpr hr₁).ne']
        ring
      change P*|t k|^(1-p) + D*|t k|^(1-p) ≤ P*|t (k+1)|^(1-p)
      rw [← add_mul, hRatio, ← mul_assoc, hPrice]
  exact hRec N le_rfl

end QG.Scalar.Dynamics.Radiation
