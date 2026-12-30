import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

/-! Normalized high momentum and its derivative are controlled by the first raw derivative. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo ModeIndex angular polarA)
open QG.Canonical.Null (Diamond φr φu)
open scoped ContDiff Topology Interval

namespace QG.Scalar.Laboratory

open private highEnergy_a highEnergy_q highEnergy_A highEnergy_A_scale
  from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients
open private flatFaceRayScale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem highEnergy_mean_const_mul (p : ℕ) (a r : ℝ) (f : ℝ → ℝ) :
    a * seedTraceRadiusMean p f r = seedTraceRadiusMean p (fun s => a * f s) r := by
  simp only [seedTraceRadiusMean,flatFaceRayMean,smul_eq_mul,← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

/-- Bounds on the vertex-normalized momentum at the inverse eigenvalue scale. -/
theorem SeedDiamondRawInputs.highEnergy_momentum (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (j : ModeIndex), 2 ≤ j.degree → ∀ (Y : ℝ → Duo) (L : ℝ),
      0 ≤ L → (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) →
      (∀ r ∈ Icc 0 D.rim, ‖deriv Y r‖ ≤ L) →
      let N (r : ℝ) := (angular j)⁻¹ • seedPolarMomentum D (angular j) Y r
      N 0 = 0 ∧ ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 1 N r ∧ ‖N r‖ ≤ A*L ∧ ‖deriv N r‖ ≤ A*L := by
  intro D
  let g (r : ℝ) : Fin 5 → ℝ := ![r,r^2,r*φr D r,r*φu D r,D.k (0,r)]
  have hg : ContinuousOn g (Icc 0 D.rim) := by
    intro r hr
    obtain ⟨hR,hU,hK,_⟩ := P.evenEnergy_coefficients hχ hz r hr
    have hI : ContinuousWithinAt (id : ℝ → ℝ) (Icc 0 D.rim) r := continuousWithinAt_id
    refine continuousWithinAt_pi.mpr ?_
    intro i
    fin_cases i
    · exact hI
    · exact hI.pow 2
    · exact hI.mul hR.continuousAt.continuousWithinAt
    · exact hI.mul hU.continuousAt.continuousWithinAt
    · exact hK.continuousAt.continuousWithinAt
  obtain ⟨K,hK,hCoeff⟩ := seedEvenEnergy_compact_bound isCompact_Icc hg
  have hG (r : ℝ) (hr : r ∈ Icc 0 D.rim) (i : Fin 5) : ‖g r i‖ ≤ K :=
    (norm_le_pi_norm _ _).trans (hCoeff r hr)
  obtain ⟨S,hS,hAmplitude⟩ := seedEvenEnergy_compact_bound
    (A := Icc (0 : ℝ) (1/6)) (f := highEnergy_A c) isCompact_Icc
    (by unfold highEnergy_A; exact (Real.continuous_sqrt.comp
      ((continuous_const.sub (continuous_id.const_mul 2)).div_const _)).continuousOn)
  let S₁ := 2*S + K
  let S₂ := 2*K + K*S₁
  let A := K*(S₁+S₂)
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hS₁ : 1 ≤ S₁ := by dsimp [S₁]; linarith
  have hS₂ : 1 ≤ S₂ := by dsimp [S₂]; nlinarith [mul_nonneg hK₀ (sub_nonneg.mpr hS₁)]
  have hAK₁ : K*S₁ ≤ A := by dsimp [A]; nlinarith [mul_nonneg hK₀ (zero_le_one.trans hS₂)]
  have hAK₂ : K*S₂ ≤ A := by dsimp [A]; nlinarith [mul_nonneg hK₀ (zero_le_one.trans hS₁)]
  have hAS₂ : S₂ ≤ A := (le_mul_of_one_le_left (zero_le_one.trans hS₂) hK).trans hAK₂
  have hA : 1 ≤ A := hS₂.trans hAS₂
  refine ⟨A,hA,?_⟩
  intro j hj Y L hL hY hYd N
  let a := angular j
  let q := a⁻¹
  let F₁ := seedPolarFirstForce D a Y
  let F₂ := seedPolarSecondForce D a Y
  let E₁ (r : ℝ) := q * F₁ r
  let E₂ (r : ℝ) := q * F₂ r
  let J₁ := seedTraceRadiusMean 1 E₁
  let J₂ := seedTraceRadiusMean 0 E₂
  have ha := highEnergy_a j hj
  have ha₀ : a ≠ 0 := by linarith
  have hq := highEnergy_q j hj
  have hqA : q * a = 1 := inv_mul_cancel₀ ha₀
  have hqL : ‖q‖ ≤ 1 := by rw [Real.norm_of_nonneg hq.1]; linarith only [hq.2]
  have hD (r : ℝ) (hr : r ∈ Icc 0 D.rim) (i : Fin 2) : ‖deriv Y r i‖ ≤ L :=
    (norm_le_pi_norm _ _).trans (hYd r hr)
  have hFirst (r : ℝ) : E₁ r = 2*highEnergy_A c q * deriv Y r 0 + (r*φr D r) * deriv Y r 1 := by
    change q*(2*polarA c a * deriv Y r 0 + a*r*φr D r*deriv Y r 1) = _
    rw [highEnergy_A_scale (c := c) ha,show q*(2*(a*highEnergy_A c q)*deriv Y r 0 +
      a*r*φr D r*deriv Y r 1) = (q*a)*(2*highEnergy_A c q*deriv Y r 0 +
      r*φr D r*deriv Y r 1) by ring,hqA,one_mul]
  have hCore (r : ℝ) : q * seedPolarFirstCore D a Y r = J₁ r :=
    highEnergy_mean_const_mul 1 q r F₁
  have hSecond (r : ℝ) : E₂ r = 2*(r*φu D r) * (q*deriv Y r 1) - D.k (0,r)*J₁ r := by
    change q*(2*r*φu D r*deriv Y r 1 - D.k (0,r)*seedPolarFirstCore D a Y r) = _
    rw [← hCore]
    ring
  have hE₁ (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ‖E₁ r‖ ≤ S₁*L := by
    rw [hFirst]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hAq : ‖highEnergy_A c q‖ ≤ S := hAmplitude q hq
    have hR : ‖r*φr D r‖ ≤ K := hG r hr 2
    have h₀ := mul_le_mul hAq (hD r hr 0) (norm_nonneg _) hS₀
    have h₁ := mul_le_mul hR (hD r hr 1) (norm_nonneg _) hK₀
    calc
      2*‖highEnergy_A c q‖*‖deriv Y r 0‖ + ‖r*φr D r‖*‖deriv Y r 1‖
          = 2*(‖highEnergy_A c q‖*‖deriv Y r 0‖) + ‖r*φr D r‖*‖deriv Y r 1‖ := by ring
      _ ≤ 2*(S*L) + K*L := add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num)) h₁
      _ = S₁*L := by dsimp [S₁]; ring
  have hJ₁ (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ‖J₁ r‖ ≤ S₁*L :=
    seedEvenEnergy_mean_bound hr hE₁
  have hE₂ (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ‖E₂ r‖ ≤ S₂*L := by
    rw [hSecond]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,show ‖(2 : ℝ)‖ = 2 by norm_num]
    have hScaled : ‖q‖ * ‖deriv Y r 1‖ ≤ L :=
      (mul_le_mul hqL (hD r hr 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul L)
    have hU : ‖r*φu D r‖ ≤ K := hG r hr 3
    rw [norm_mul] at hU
    have hk : ‖D.k (0,r)‖ ≤ K := hG r hr 4
    have h₀ := mul_le_mul hU hScaled (by positivity) hK₀
    have h₁ := mul_le_mul hk (hJ₁ r hr) (norm_nonneg _) hK₀
    calc
      2*(‖r‖*‖φu D r‖)*(‖q‖*‖deriv Y r 1‖) + ‖D.k (0,r)‖*‖J₁ r‖
          = 2*((‖r‖*‖φu D r‖)*(‖q‖*‖deriv Y r 1‖)) + ‖D.k (0,r)‖*‖J₁ r‖ := by ring
      _ ≤ 2*(K*L) + K*(S₁*L) := add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num)) h₁
      _ = S₂*L := by dsimp [S₂]; ring
  have hJ₂ (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ‖J₂ r‖ ≤ S₂*L :=
    seedEvenEnergy_mean_bound hr hE₂
  have hCoords : N = fun r => ![r^2*J₁ r,r*J₂ r] := by
    funext r
    ext i
    fin_cases i
    · change q*(r^2*seedPolarFirstCore D a Y r) = r^2*J₁ r
      rw [← hCore]
      ring
    · change q*(r*seedTraceRadiusMean 0 F₂ r) = r*J₂ r
      dsimp only [J₂,E₂]
      rw [← highEnergy_mean_const_mul]
      ring
  obtain ⟨hCoreJ,hNJ,_,_,_⟩ := P.physicalPolarMomentum hχ hz a Y hY
  have hYS (r : ℝ) (hr : r ∈ Icc 0 D.rim) (i : Fin 2) :
      ContDiffAt ℝ 0 (fun s => deriv Y s i) r :=
    contDiffAt_pi.mp (((hY r hr 1).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const) i
  have hE₁S (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 0 E₁ r := by
    rw [funext hFirst]
    have hR := ((P.evenEnergy_coefficients hχ hz r hr).1.of_le (by simp : (0 : ℕ∞ω) ≤ ∞))
    exact (contDiffAt_const.mul (hYS r hr 0)).add ((contDiffAt_id.mul hR).mul (hYS r hr 1))
  have hE₂S (r : ℝ) (hr : r ∈ Icc 0 D.rim) : ContDiffAt ℝ 0 E₂ r := by
    have hU := (P.evenEnergy_coefficients hχ hz r hr).2.1.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)
    have hk := (P.evenEnergy_coefficients hχ hz r hr).2.2.1.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)
    change ContDiffAt ℝ 0 (fun s => q*(2*s*φu D s*deriv Y s 1 -
      D.k (0,s)*seedPolarFirstCore D a Y s)) r
    exact contDiffAt_const.mul
      ((((contDiffAt_const.mul contDiffAt_id).mul hU).mul (hYS r hr 1)).sub (hk.mul (hCoreJ r hr 0)))
  refine ⟨by simp [hCoords],?_⟩
  intro r hr
  have hN₀ : HasDerivAt (fun s => N s 0) (r*E₁ r) r := by
    simpa [hCoords,J₁] using (seedEvenEnergy_mean_jet (p := 1) hr hE₁S).2
  have hN₁ : HasDerivAt (fun s => N s 1) (E₂ r) r := by
    simpa [hCoords,J₂] using (seedEvenEnergy_mean_jet (p := 0) hr hE₂S).2
  have hNs : ContDiffAt ℝ 1 N r := (hNJ r hr 1).const_smul q
  have hNd := hNs.differentiableAt_one.hasDerivAt
  refine ⟨hNs, (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hA) hL)).mpr ?_,
    (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hA) hL)).mpr ?_⟩
  · intro i
    fin_cases i
    · rw [hCoords]
      change ‖r^2*J₁ r‖ ≤ A*L
      rw [norm_mul]
      exact (mul_le_mul (hG r hr 1) (hJ₁ r hr) (norm_nonneg _) hK₀).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAK₁ hL)
    · rw [hCoords]
      change ‖r*J₂ r‖ ≤ A*L
      rw [norm_mul]
      exact (mul_le_mul (hG r hr 0) (hJ₂ r hr) (norm_nonneg _) hK₀).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAK₂ hL)
  · intro i
    fin_cases i
    · change ‖deriv N r 0‖ ≤ A*L
      rw [← ((hasDerivAt_pi.mp hNd) 0).deriv,hN₀.deriv,norm_mul]
      exact (mul_le_mul (hG r hr 0) (hE₁ r hr) (norm_nonneg _) hK₀).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAK₁ hL)
    · change ‖deriv N r 1‖ ≤ A*L
      rw [← ((hasDerivAt_pi.mp hNd) 1).deriv,hN₁.deriv]
      exact (hE₂ r hr).trans (mul_le_mul_of_nonneg_right hAS₂ hL)

end QG.Scalar.Laboratory
