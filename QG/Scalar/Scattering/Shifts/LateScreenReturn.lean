import QG.Scalar.Scattering.Shifts.HardShiftReverseSpinBound
import QG.Scalar.Scattering.Shifts.SoftShiftTravel

/-! The only moving screen in a jitter integral is the return to the
initial rest axis. Its difference loses two powers of the boost bound. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private restLeg_eq_travelInput travel_opposite_norm
  from QG.Scalar.Scattering.Shifts.SoftShiftTravel
open private invariantMass_reverse from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

private def lateReturn (S : Four) (n : Angle) (j : Fin 2) (v : Space3) :=
  screenBoost (S.1,-S.2) (boostTo S (restLeg S n.val j)) v

private theorem late_return_formula {S : Four} (hS : S ∈ futureCone)
    (n : Angle) (j : Fin 2) (v : Space3) :
    lateReturn S n j v = v + (⟪S.2,v⟫_ℝ / invariantMass S) •
      ((S.1 + invariantMass S)⁻¹ • S.2 + (2 : ℝ) • opposite 1 n.val j) := by
  let w := restLeg S n.val j
  change (rest S (0,v)).2 -
    ((rest S (0,v)).1 / (rest S (boostTo S w)).1) • (rest S (boostTo S w)).2 = _
  rw [rest_boostTo S hS w]
  have hm := invariantMass_pos_of_future S hS
  simp only [w, restLeg_eq_travelInput, Prod.smul_fst, Prod.smul_snd, rest, boostTo,
    invariantMass_reverse, inner_neg_left, mul_zero, zero_add, smul_eq_mul, smul_neg,
    neg_div, neg_mul, neg_smul, neg_neg, sub_neg_eq_add, smul_add, smul_smul, ← add_assoc]
  have h₁ : ⟪S.2,v⟫_ℝ / (S.1 + invariantMass S) / invariantMass S =
      ⟪S.2,v⟫_ℝ / invariantMass S * (S.1 + invariantMass S)⁻¹ := by ring
  have h₂ : ⟪S.2,v⟫_ℝ / invariantMass S / (invariantMass S * (1/2)) * invariantMass S =
      ⟪S.2,v⟫_ℝ / invariantMass S * 2 := by field_simp
  rw [h₁,h₂]

private theorem late_return_jump {S T : Four} (hS : S ∈ futureCone) (hT : T ∈ futureCone)
    (hsp : T.2 = S.2) {ρ E Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hE : ‖S.2‖ ≤ E)
    (hm : ρ ≤ invariantMass S) (hm' : ρ ≤ invariantMass T)
    (he : |S.1 - T.1| ≤ E * Δ)
    (hd : |invariantMass S - invariantMass T| ≤ 4 * E * Δ)
    (n : Angle) (j : Fin 2) (v : Space3) (hv : ‖v‖ = 1) :
    ‖lateReturn S n j v - lateReturn T n j v‖ ≤ 13 * (E/ρ)^2 * Δ := by
  let m := invariantMass S
  let m' := invariantMass T
  let a := S.1 + m
  let b := T.1 + m'
  let p := S.2
  let q := ⟪p,v⟫_ℝ
  have hE₀ := (norm_nonneg _).trans hE
  have hm₀ : 0 < m := hρ.trans_le hm
  have hm₁ : 0 < m' := hρ.trans_le hm'
  have ha : ‖p‖ < a := lt_add_of_lt_of_nonneg hS hm₀.le
  have hb : ‖p‖ < b := by
    have h : ‖T.2‖ < T.1 := hT
    rw [hsp] at h
    exact lt_add_of_lt_of_nonneg h hm₁.le
  have ha₀ := (norm_nonneg _).trans_lt ha
  have hb₀ := (norm_nonneg _).trans_lt hb
  have hρb : ρ ≤ b := le_add_of_nonneg_of_le ((norm_nonneg _).trans hT.le) hm'
  have hq : |q| ≤ E := (abs_real_inner_le_norm _ _).trans (by rw [hv,mul_one]; exact hE)
  let A (r : ℝ) := r⁻¹ • p + (2 : ℝ) • opposite 1 n.val j
  have hA : ‖A a‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha₀.le),
      Real.norm_of_nonneg zero_le_two,travel_opposite_norm (mem_sphere_zero_iff_norm.mp n.property)]
    have hh : a⁻¹ * ‖p‖ ≤ 1 := (inv_mul_le_iff₀ ha₀).mpr (by rw [mul_one]; exact ha.le)
    linarith
  have hA' : ‖A a - A b‖ ≤ 5 * (E/ρ) * Δ := by
    have hab : |b-a| ≤ 5 * E * Δ := by
      rw [abs_sub_comm]
      unfold a b
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (by change _ + |m-m'| ≤ _; linarith only [he,hd])
    unfold A
    rw [add_sub_add_right_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
      show a⁻¹ - b⁻¹ = (b-a)/b/a by field_simp,abs_div,abs_div,abs_of_pos ha₀,abs_of_pos hb₀]
    calc
      _ ≤ |b-a|/b/a * a := mul_le_mul_of_nonneg_left ha.le (by positivity)
      _ = |b-a|/b := div_mul_cancel₀ _ ha₀.ne'
      _ ≤ 5 * E * Δ / ρ := div_le_div₀ (by positivity) hab hρ hρb
      _ = _ := by ring
  have hq' : |q/m'| ≤ E/ρ := by
    rw [abs_div,abs_of_pos hm₁]
    exact div_le_div₀ hE₀ hq hρ hm'
  have hqdiff : |q/m-q/m'| ≤ 4*(E/ρ)^2*Δ := by
    rw [show q/m-q/m' = q*(m'-m)/(m*m') by field_simp,abs_div,abs_mul,
      abs_of_pos (mul_pos hm₀ hm₁),abs_sub_comm m' m]
    calc
      _ ≤ E * (4*E*Δ) / (ρ*ρ) :=
        div_le_div₀ (by positivity) (mul_le_mul hq hd (abs_nonneg _) hE₀) (by positivity)
          (mul_le_mul hm hm' hρ.le hm₀.le)
      _ = _ := by ring
  rw [late_return_formula hS,late_return_formula hT,hsp,add_sub_add_left_eq_sub]
  change ‖(q/m) • A a - (q/m') • A b‖ ≤ _
  rw [show (q/m) • A a - (q/m') • A b =
      (q/m-q/m') • A a + (q/m') • (A a - A b) by rw [sub_smul,smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hqdiff hA (norm_nonneg _) (by positivity))
    (mul_le_mul hq' hA' (norm_nonneg _) (by positivity))).trans_eq (by ring)

end QG.Scalar.Scattering
