import QG.Scalar.BlackHoles.Barriers.RadialWaves.Barrier
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Wronskian
import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentPotential
import QG.Scalar.BlackHoles.Barriers.RadialWaves.RightTailWaveBound
import QG.Scalar.BlackHoles.Barriers.RadialWaves.RightTailCertificate

/-! Matching at k(r−2)=28. The potential is small and decreasing there,
so the outgoing energy controls the trial-wave residual uniformly in k. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set

private theorem far_potential_small {a c r k : ℝ} (ha : a ≤ 42) (hc : c ≤ 2)
    (hr : 6 ≤ r) (hkr : 28 ≤ k * r) :
    (1 - 2 / r) * (a / r ^ 2 + c / r ^ 3) ≤ k ^ 2 / 2 := by
  have hr₀ : 0 < r := by linarith
  have h : 2 / r ≤ 1 := by rw [div_le_iff₀ hr₀]; linarith
  calc
    _ ≤ (1 - 2 / r) * (42 / r ^ 2 + 2 / r ^ 3) :=
      mul_le_mul_of_nonneg_left (by gcongr) (sub_nonneg.mpr h)
    _ ≤ 1 * (42 / r ^ 2 + 1 / r ^ 2) := by
      apply mul_le_mul (by simp; positivity) _ (by positivity) zero_le_one
      apply add_le_add_right
      field_simp
      linarith
    _ ≤ _ := by
      have hpow := pow_le_pow_left₀ (by norm_num) hkr 2
      field_simp
      nlinarith

theorem far_wave_bound {s : Species} {l : ℕ} (hs : s ≠ .polar)
    (hm : validMode s l) (hl : l ≤ 6) {k : ℝ} (hk : 0 < k) (hk' : k ≤ 3/2)
    (f : Jost s l k) {x : ℝ} (hx : 28 ≤ k * radius x) : ‖f.χ x‖ ≤ 3 * ‖f.A‖ := by
  let V := fun u => radialV s l (radius u)
  have hr : 6 ≤ radius x := by nlinarith [radius_gt x]
  have ha : 0 ≤ centrifugal l := by unfold centrifugal; positivity
  have ha' : centrifugal l ≤ 42 := by
    have hh : (l : ℝ) ≤ 6 := by exact_mod_cast hl
    unfold centrifugal
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hc : -centrifugal l ≤ radialCorrection s ∧ radialCorrection s ≤ 2 := by
    by_cases h : s = .scalar
    · simp only [radialCorrection, ite_eq_left h]
      exact ⟨by linarith, le_rfl⟩
    have hh : 2 ≤ (l : ℝ) := by exact_mod_cast hm h
    simp only [radialCorrection, ite_eq_right h, centrifugal]
    constructor <;> nlinarith
  have hmono : AntitoneOn V (Ici x) := by
    intro u hu v hv huv
    dsimp [V]
    rw [← radialPotential_eq hs, ← radialPotential_eq hs]
    exact decreasing_far_potential ha hc.1 (hr.trans (strictMono_radius.monotone hu))
      (hr.trans (strictMono_radius.monotone hv)) (strictMono_radius.monotone huv)
  have hpot : V x ≤ k ^ 2 / 2 := by
    dsimp only [V]
    rw [← radialPotential_eq hs]
    exact far_potential_small ha' hc.2 hr hx
  have he (u : ℝ) : -iteratedDeriv 2 f.χ u + V u * f.χ u = (k : ℂ)^2 * f.χ u := by
    simpa only [tortoise_radius] using f.equation.2 (radius u) (radius_gt u)
  have hbound := right_energy_le f.equation.1
    ((contDiff_radialV s l hm).differentiable (by simp)) he
    (tendsto_radialV_atTop s l hm) f.outWave hmono
  change ‖deriv f.χ x‖ ^ 2 + (k ^ 2 - V x) * ‖f.χ x‖ ^ 2 ≤ _ at hbound
  have hb : ‖f.B‖^2 ≤ ‖f.A‖^2 := by linarith [f.flux]
  have hsq : ‖f.χ x‖ ^ 2 ≤ 8 * ‖f.A‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    nlinarith only [hbound, sq_nonneg ‖deriv f.χ x‖,
      mul_le_mul_of_nonneg_right hpot (sq_nonneg ‖f.χ x‖),
      mul_le_mul_of_nonneg_left hb (sq_nonneg k)]
  nlinarith [norm_nonneg f.A, sq_nonneg ‖f.A‖]

def spinOf (s : Species) : ℕ := if s = .scalar then 0 else 2

def matchRadius (k : ℝ) := 2 + 28 / k

def matched (s : Species) (l : ℕ) (k : ℝ) (χ : Wave) : ℂ :=
  waveBracket χ (rightWave k (centrifugal l) (spinOf s) 55)
    (tortoise (matchRadius k)) / (2 * Complex.I * k)

theorem matched_error {s : Species} {l : ℕ} (hs : s ≠ .polar) (hm : validMode s l)
    (hl : l ≤ 6) {k : ℝ} (hk : 0 < k) (hk' : k ≤ 3/2) (f : Jost s l k) :
    ‖matched s l k f.χ - f.A‖ ≤ 6 / 10 ^ 18 * ‖f.A‖ := by
  have hR : 2 < matchRadius k := lt_add_of_pos_right _ (by positivity)
  have hkr : 28 ≤ k * matchRadius k := by
    rw [matchRadius, mul_add, mul_div_cancel₀ _ hk.ne']
    linarith
  have hrow : (spinOf s = 0 ∧ l ≤ 6) ∨ (spinOf s = 2 ∧ 2 ≤ l ∧ l ≤ 6) := by
    by_cases h : s = .scalar
    · exact Or.inl ⟨ite_eq_left h, hl⟩
    · exact Or.inr ⟨ite_eq_right h, hm h, hl⟩
  have hb (y : ℝ) (hy : y ∈ Ici (tortoise (matchRadius k))) : ‖f.χ y‖ ≤ 3 * ‖f.A‖ := by
    apply far_wave_bound hs hm hl hk hk' f
    have hr := strictMono_radius.monotone (mem_Ici.mp hy)
    rw [radius_tortoise hR] at hr
    exact hkr.trans (mul_le_mul_of_nonneg_left hr hk.le)
  obtain ⟨hint, herr⟩ := rightWave_residual_integral hk hk' hR (by norm_num) hkr
    (centrifugal l) (spinOf s) 55
  have hj := herr.trans (rightResidualJ_28_55_lt hrow).le
  have he (u : ℝ) : -iteratedDeriv 2 f.χ u + radialV s l (radius u) * f.χ u =
      (k : ℂ)^2 * f.χ u := by
    simpa only [tortoise_radius] using f.equation.2 (radius u) (radius_gt u)
  have hc : 2 * (1 - (spinOf s : ℝ) ^ 2) = radialCorrection s := by
    cases s <;> norm_num [spinOf, radialCorrection]
  refine (waveBracket_error hk f.equation.1 (rightWave_contDiff hk.ne' _ _ _) he f.outWave
    (rightWave_asymptote hk _ _ _) hb ?_ hint).trans ?_
  · intro y _
    rw [rightWaveResidual, hc, radialPotential_eq hs]
  · rw [div_le_iff₀ hk] at hj
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hj (norm_nonneg f.A)]

end QG.Scalar.Barriers
