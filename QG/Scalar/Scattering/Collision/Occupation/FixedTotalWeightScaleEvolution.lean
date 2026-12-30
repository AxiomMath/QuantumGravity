import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationWeightLimit
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! A simple inverse weight-gap estimate propagates exponential weights for
the bounded count exponentials, including a bounded same-weight perturbation. -/

noncomputable section
open Filter NormedSpace Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {P : Four} {hP : P ∈ futureCone}
local notation "Fibre" => FixedTotalOccupationSum P hP
local notation "OpF" => Fibre →L[ℂ] Fibre

private theorem weighted_power_bound (T : OpF) {lo hi C : ℝ} (hlo : 0 ≤ lo) (hC : 0 ≤ C)
    (hscale : ∀ a b : ℝ, lo ≤ b → ∀ _hba : b < a, a ≤ hi →
      ∃ V : OpF, ∀ ha : 0 ≤ a, ∀ hb : 0 ≤ b,
        (fixedTotalWeightDecode b hb).comp V = T.comp (fixedTotalWeightDecode a ha) ∧
        ‖V‖ ≤ C / (a-b)) :
    ∀ n : ℕ, ∀ a b : ℝ, lo ≤ b → ∀ _hba : b < a, a ≤ hi →
      ∃ V : OpF, ∀ ha : 0 ≤ a, ∀ hb : 0 ≤ b,
        (fixedTotalWeightDecode b hb).comp V = (T^n).comp (fixedTotalWeightDecode a ha) ∧
        ‖V‖ ≤ (C*n / (a-b))^n := by
  intro n
  induction n with
  | zero =>
    intro a b hlo_b hba hahi
    refine ⟨fixedTotalWeightDecode (a-b) (sub_nonneg.mpr hba.le), fun ha hb => ⟨?_, ?_⟩⟩
    · apply ContinuousLinearMap.ext
      intro u
      change fixedTotalWeightDecode b hb (fixedTotalWeightDecode (a-b) (sub_nonneg.mpr hba.le) u) =
        ((1 : OpF).comp (fixedTotalWeightDecode a ha)) u
      rw [fixedTotalWeightDecode_add]
      simp only [show b + (a-b) = a by ring, ContinuousLinearMap.comp_apply, one_apply_eq_self]
    · rw [pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
        rw [one_mul]
        exact norm_fixedTotalWeightDecode_apply_le _ _ u
  | succ n ih =>
    intro a b hlo_b hba hahi
    cases n with
    | zero =>
      obtain ⟨V, hV⟩ := hscale a b hlo_b hba hahi
      exact ⟨V, fun ha hb => by simpa using hV ha hb⟩
    | succ n =>
      let m := n+1
      let d := (a-b) / ((m : ℝ)+1)
      let g := b+d
      have hm : 0 < (m : ℝ) := by dsimp only [m]; positivity
      have hd : 0 < d := by dsimp only [d]; positivity
      have hbg : b < g := by dsimp only [g]; linarith
      have hd_mul : d * ((m : ℝ)+1) = a-b := by
        dsimp only [d]
        exact div_mul_cancel₀ _ (by positivity)
      have ha_sub_g : a-g = d*m := by dsimp only [g]; nlinarith only [hd_mul]
      have hga : g < a := sub_pos.mp (ha_sub_g ▸ mul_pos hd hm)
      have hlg : lo ≤ g := hlo_b.trans hbg.le
      have hg : 0 ≤ g := hlo.trans hlg
      obtain ⟨V, hV⟩ := ih a g hlg hga hahi
      obtain ⟨U, hU⟩ := hscale g b hlo_b hbg (hga.le.trans hahi)
      refine ⟨U.comp V, fun ha hb => ⟨?_, ?_⟩⟩
      · apply ContinuousLinearMap.ext
        intro u
        have h₁ := DFunLike.congr_fun (hU hg hb).1 (V u)
        have h₂ := DFunLike.congr_fun (hV ha hg).1 u
        change fixedTotalWeightDecode b hb (U (V u)) = T (fixedTotalWeightDecode g hg (V u)) at h₁
        change fixedTotalWeightDecode g hg (V u) = (T^m) (fixedTotalWeightDecode a ha u) at h₂
        change fixedTotalWeightDecode b hb (U (V u)) = (T^(m+1)) (fixedTotalWeightDecode a ha u)
        rw [h₁, h₂, pow_succ' T m, mul_apply_eq_comp]
      · have hrate₁ : C / (g-b) = C/d := by rw [show g-b = d by dsimp only [g]; ring]
        have hrate₂ : C*(m : ℝ)/(a-g) = C/d := by
          rw [ha_sub_g]
          field_simp [hd.ne', hm.ne']
        have hrate₃ : C*((m+1 : ℕ) : ℝ)/(a-b) = C/d := by
          rw [← hd_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hd.ne', show (m : ℝ)+1 ≠ 0 by positivity]
        have hVb : ‖V‖ ≤ (C/d)^m := (hV ha hg).2.trans_eq (by rw [hrate₂])
        have hUb : ‖U‖ ≤ C/d := (hU hg hb).2.trans_eq hrate₁
        change ‖U.comp V‖ ≤ (C*((m+1 : ℕ) : ℝ)/(a-b))^(m+1)
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hUb hVb
          (norm_nonneg _) (div_nonneg hC hd.le)).trans_eq ?_)
        rw [hrate₃, pow_succ' (C/d) m]

/-- The bounded generator acts between all intermediate weights at an inverse
gap price. Its exact exponential is then bounded across the prescribed total
loss of weight for bounded time times the generator price. -/
theorem exists_fixedTotal_weighted_exp_of_inverse_gap (T : OpF) {α β C : ℝ}
    (hβ : 0 ≤ β) (hgap : β < α) (hC : 0 ≤ C)
    (hscale : ∀ a b : ℝ, β ≤ b → ∀ _hba : b < a, a ≤ α →
      ∃ V : OpF, ∀ ha : 0 ≤ a, ∀ hb : 0 ≤ b,
        (fixedTotalWeightDecode b hb).comp V = T.comp (fixedTotalWeightDecode a ha) ∧
        ‖V‖ ≤ C / (a-b))
    (s : ℝ) (hs : |s| * C * Real.exp 1 / (α-β) ≤ 1/2) :
    ∃ U : OpF, (fixedTotalWeightDecode β hβ).comp U =
      (exp (((s : ℂ) * Complex.I) • T)).comp (fixedTotalWeightDecode α (hβ.trans hgap.le)) ∧ ‖U‖ ≤ 2 := by
  let Jα := fixedTotalWeightDecode (P := P) (hP := hP) α (hβ.trans hgap.le)
  let Jβ := fixedTotalWeightDecode (P := P) (hP := hP) β hβ
  choose V hV using fun n =>
    weighted_power_bound T hβ hC hscale n α β le_rfl hgap le_rfl
  let c (n : ℕ) : ℂ := ((s : ℂ) * Complex.I)^n / (n.factorial : ℂ)
  let W (n : ℕ) := c n • V n
  have hnorm (n : ℕ) : ‖W n‖ ≤ (1/2 : ℝ)^n := by
    have hfactor := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
    have hexp := Real.exp_nat_mul (x := 1) n
    rw [mul_one] at hexp
    rw [hexp] at hfactor
    rw [show ‖W n‖ = (|s|^n / (n.factorial : ℝ)) * ‖V n‖ by
      dsimp only [W, c]
      rw [norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]]
    refine (mul_le_mul_of_nonneg_left (hV n (hβ.trans hgap.le) hβ).2 (by positivity)).trans ?_
    calc
      _ = (|s| * C / (α-β))^n * ((n : ℝ)^n / (n.factorial : ℝ)) := by
        rw [div_pow, div_pow, mul_pow, mul_pow]
        ring
      _ ≤ (|s| * C / (α-β))^n * (Real.exp 1)^n :=
        mul_le_mul_of_nonneg_left hfactor (by positivity [sub_pos.mpr hgap])
      _ = (|s| * C * Real.exp 1 / (α-β))^n := by rw [← mul_pow]; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity [sub_pos.mpr hgap]) hs _
  have hsum := summable_geometric_two.of_norm_bounded hnorm
  refine ⟨∑' n, W n, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    let E : OpF →L[ℂ] Fibre := (ContinuousLinearMap.apply ℂ Fibre u)
    have hU (n : ℕ) : Jβ (W n u) = c n • (T^n) (Jα u) := by
      have h := DFunLike.congr_fun (hV n (hβ.trans hgap.le) hβ).1 u
      change Jβ (V n u) = (T^n) (Jα u) at h
      change Jβ (c n • V n u) = _
      rw [map_smul, h]
    have hw := Jβ.hasSum (E.hasSum hsum.hasSum)
    have hw' : HasSum (fun n => c n • (T^n) (Jα u)) (Jβ ((∑' n, W n) u)) := by
      simpa only [Function.comp_def, E, ContinuousLinearMap.apply_apply, hU] using hw
    let ev : OpF →L[ℂ] Fibre := ContinuousLinearMap.apply ℂ Fibre (Jα u)
    have he := ev.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (((s : ℂ) * Complex.I) • T))
    have heq (n : ℕ) : ev ((n.factorial : ℂ)⁻¹ • ((((s : ℂ) * Complex.I) • T)^n)) =
        c n • (T^n) (Jα u) := by
      simp only [ev, ContinuousLinearMap.apply_apply, smul_pow, smul_smul, smul_apply,
        c, div_eq_mul_inv]
      rw [mul_comm ((n.factorial : ℂ)⁻¹)]
    simp_rw [heq] at he
    exact HasSum.unique hw' he
  · have hdom := summable_geometric_two.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
    refine (norm_tsum_le_tsum_norm hdom).trans ((hdom.tsum_le_tsum hnorm summable_geometric_two).trans_eq ?_)
    rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
    norm_num

end QG.Scalar.Scattering
