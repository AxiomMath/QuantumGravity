import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentTransfer
import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentPotential
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering

/-! Exponential angular estimates and the explicit high-angular-momentum tail. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers

private theorem gamma_evanescent_core (F : Barrier) {s : Species} {l : ℕ}
    (hl : 2 ≤ l) (hs : s ≠ .polar) (hm : validMode s l) {z a b κ : ℝ}
    (hz : 0 < z) (hκ : 0 < κ) (hab : a < b)
    (hcore : ∀ u ∈ Icc a b, κ^2 ≤ radialV s l (radius u) - z^2) :
    Γ F s l z ≤ 8 * z^2 / (κ * Real.sinh (κ * (b-a)))^2 := by
  let V := fun u => radialV s l (radius u)
  have hC := continuous_radialV s l hm
  have hD := (contDiff_radialV s l hm).differentiable (by simp)
  have hV₁ := tendsto_radialV_atBot s l hm
  have hV₂ := tendsto_radialV_atTop s l hm
  obtain ⟨m, hmono, hanti⟩ := radialV_unimodal hs hl
  have hk : 0 < z^2 := by positivity
  have ha : z^2 < V a := by
    have hh := hcore a ⟨le_rfl, hab.le⟩
    dsimp only [V]
    linarith [sq_pos_of_pos hκ]
  have hb : z^2 < V b := by
    have hh := hcore b ⟨hab.le, le_rfl⟩
    dsimp only [V]
    linarith [sq_pos_of_pos hκ]
  obtain ⟨L, R, hL, hR, hLa, hbR, hmL, haR, hf⟩ :=
    exists_turning_points hC hV₁ hV₂ hmono hanti hk ha hb
  obtain ⟨f, hA, _⟩ := F.solutions s l hm z hz
  have hEq (u : ℝ) : -iteratedDeriv 2 f.χ u + V u * f.χ u = (z : ℂ)^2 * f.χ u := by
    have he := f.equation.2 (radius u) (radius_gt u)
    simpa only [tortoise_radius] using he
  unfold Γ
  rw [hA]
  exact evanescent_of_turning hz hκ hLa hab hbR f.equation.1 hD hEq
    hV₁ hV₂ f.inWave f.outWave hmL haR hL hR hf hcore

private theorem gamma_evanescent_small (F : Barrier) (s : Species) (l : ℕ)
    (hm : validMode s l) (hl : 2 ≤ l) {z : ℝ} (hz : 0 < z) (hzl : z ≤ (l : ℝ)/16) :
    Γ F s l z ≤ 51200 * z^2 * Real.exp (-(1/16 : ℝ)*l) := by
  let κ : ℝ := (l : ℝ)/16
  have hL : 2 ≤ (l : ℝ) := by exact_mod_cast hl
  have hκ₀ : (1/8 : ℝ) ≤ κ := by dsimp only [κ]; linarith
  have hκ : 0 < κ := by linarith
  have hab : tortoise 3 < tortoise 4 := by linarith [tortoise_core_length]
  have hsmall (t : Species) (ht : t ≠ .polar) (hmt : validMode t l) :
      Γ F t l z ≤ 8 * z^2 / (κ * Real.sinh (κ * (tortoise 4 - tortoise 3)))^2 := by
    refine gamma_evanescent_core F hl ht hmt hz hκ hab ?_
    intro u hu
    have hu' := radialV_core ht hl hu
    have hz' : z^2 ≤ κ^2 := pow_le_pow_left₀ hz.le hzl 2
    dsimp only [κ] at hz' ⊢
    nlinarith only [hz', hu', sq_nonneg (l : ℝ)]
  have hg : Γ F s l z ≤ 8 * z^2 / (κ * Real.sinh (κ * (tortoise 4 - tortoise 3)))^2 := by
    by_cases hs : s = .polar
    · subst s
      rw [bothSpins F l hl z hz]
      exact hsmall .odd (by decide) (fun _ => hl)
    · exact hsmall s hs hm
  have hκd : κ ≤ κ*(tortoise 4-tortoise 3) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left tortoise_core_length hκ.le
  have hsinh : (1/10 : ℝ) * Real.exp κ ≤ Real.sinh κ := by
    have he : (5/4 : ℝ) ≤ Real.exp (2*κ) :=
      (by linarith : (5/4 : ℝ) ≤ 2*κ + 1).trans (Real.add_one_le_exp _)
    have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (-κ)).le
    rw [← Real.exp_add, show 2*κ + -κ = κ by ring] at h
    rw [Real.sinh_eq]
    linarith
  have hH : (1/80 : ℝ) * Real.exp κ ≤ κ * Real.sinh (κ * (tortoise 4 - tortoise 3)) := calc
    _ = (1/8 : ℝ) * ((1/10 : ℝ) * Real.exp κ) := by ring
    _ ≤ κ * Real.sinh (κ * (tortoise 4 - tortoise 3)) :=
      mul_le_mul hκ₀ (hsinh.trans (Real.sinh_le_sinh.mpr hκd)) (by positivity) hκ.le
  have hExp : Real.exp (-(2*κ)) = ((Real.exp κ)^2)⁻¹ := by
    rw [Real.exp_neg, show 2*κ = κ+κ by ring, Real.exp_add, pow_two]
  refine hg.trans ?_
  calc
    _ ≤ 8 * z^2 / (((1/80 : ℝ) * Real.exp κ)^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hH 2)
    _ = 51200 * z^2 * Real.exp (-(2*κ)) := by
      rw [hExp]
      field_simp
      ring
    _ ≤ 51200 * z^2 * Real.exp (-(1/16 : ℝ)*l) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      dsimp only [κ]
      linarith

theorem evanescent (F : Barrier) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ s l, validMode s l → 2 ≤ l →
      ∀ z > 0, z ≤ c*l → Γ F s l z ≤ C*z^2 * Real.exp (-c*l) := by
  refine ⟨1/16, by norm_num, 51200, by norm_num, ?_⟩
  intro s l hm hl z hz hzl
  exact gamma_evanescent_small F s l hm hl hz (by linarith)

theorem gamma_evanescent_high_sinh (F : Barrier) (s : Species) (l : ℕ)
    (hm : validMode s l) (hl : 18 ≤ l) {z : ℝ} (hz : 0 < z) (hzl : z ≤ (l : ℝ)/12) :
    Γ F s l z ≤
      8*z^2 / (((l : ℝ)/10)*Real.sinh (((l : ℝ)/10)*(7/2+2*Real.log 8)))^2 := by
  let κ : ℝ := (l : ℝ)/10
  have hL : 18 ≤ (l : ℝ) := by exact_mod_cast hl
  have hκ : 0 < κ := by dsimp only [κ]; linarith
  have hd : 0 < (7/2+2*Real.log 8 : ℝ) := by
    have he : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    linarith
  have hab : tortoise (5/2) < tortoise 6 := by
    have h := tortoise_high_core_length
    linarith
  have hsinh (t : Species) (ht : t ≠ .polar) (hmt : validMode t l) :
      Γ F t l z ≤ 8 * z^2 / (κ * Real.sinh (κ * (tortoise 6 - tortoise (5/2))))^2 := by
    refine gamma_evanescent_core F (by omega) ht hmt hz hκ hab ?_
    intro u hu
    have hu' := radialV_high_core ht hl hu
    have hz' : z^2 ≤ ((l : ℝ)/12)^2 := pow_le_pow_left₀ hz.le hzl 2
    dsimp only [κ]
    nlinarith only [hz', hu', sq_nonneg (l : ℝ)]
  rw [← tortoise_high_core_length]
  by_cases hs : s = .polar
  · subst s
    rw [bothSpins F l (by omega) z hz]
    exact hsinh .odd (by decide) (fun _ => by omega)
  · exact hsinh s hs hm

/-- The geometric form used when summing the high-angular-momentum tail. -/
theorem gamma_evanescent_high (F : Barrier) (s : Species) (l : ℕ)
    (hm : validMode s l) (hl : 18 ≤ l) {z : ℝ} (hz : 0 < z) (hzl : z ≤ (l : ℝ)/12) :
    let q := Real.exp (-(7/2+2*Real.log 8)/5)
    Γ F s l z ≤ 3200*z^2*q^l / ((l : ℝ)^2*(1-q^l)^2) := by
  let d : ℝ := 7/2+2*Real.log 8
  let t : ℝ := ((l : ℝ)/10)*d
  let q : ℝ := Real.exp (-d/5)
  let Q : ℝ := q^l
  change Γ F s l z ≤ 3200*z^2*Q / ((l : ℝ)^2*(1-Q)^2)
  have hQ : Q = Real.exp (-(2*t)) := by
    dsimp only [Q, q, t]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hQ₀ : 0 < Q := hQ.symm ▸ Real.exp_pos _
  have hL : 18 ≤ (l : ℝ) := by exact_mod_cast hl
  have hL₀ : 0 < (l : ℝ) := by linarith
  have hd : 0 < d := by
    have he : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    dsimp only [d]
    linarith
  have ht : 0 < t := by dsimp only [t]; positivity
  have hQ₁ : Q < 1 := by rw [hQ, Real.exp_lt_one_iff]; linarith
  have he : Real.exp t * Q = Real.exp (-t) := by
    rw [hQ, ← Real.exp_add, show t + -(2*t) = -t by ring]
  have hE : (Real.exp t)^2 * Q = 1 := by
    rw [pow_two, mul_assoc, he, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : Real.sinh t = Real.exp t * (1-Q)/2 := by
    rw [Real.sinh_eq, mul_sub, mul_one, he]
  have hsq : (((l : ℝ)/10)*Real.sinh t)^2 = ((l : ℝ)^2*(1-Q)^2)/(400*Q) := by
    apply (eq_div_iff (by positivity : 400*Q ≠ 0)).2
    rw [hs]
    calc
      _ = (l : ℝ)^2*(1-Q)^2*((Real.exp t)^2 * Q) := by ring
      _ = (l : ℝ)^2*(1-Q)^2 := by rw [hE, mul_one]
  have h := gamma_evanescent_high_sinh F s l hm hl hz hzl
  change Γ F s l z ≤ 8*z^2 / (((l : ℝ)/10)*Real.sinh t)^2 at h
  rw [hsq] at h
  refine h.trans ?_
  apply le_of_eq
  field_simp [hL₀.ne', hQ₀.ne', (sub_pos.mpr hQ₁).ne']
  ring

end QG.Scalar.Barriers
