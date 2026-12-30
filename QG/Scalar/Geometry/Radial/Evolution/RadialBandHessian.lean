import QG.Scalar.Geometry.Radial.Evolution.RadialBandPairing
import QG.Scalar.Geometry.Radial.Evolution.RadialBandAction

/-! The actual band Hessian obtained from the completed reduced-action form. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open private coordinates_eq_of_xWeight_eq from QG.Scalar.Geometry.Flow.ScaleLimit
open private mulAmp mulAmp_X mulPhase_apply from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private radial_band_pair from QG.Scalar.Geometry.Radial.Evolution.RadialBandPairing

private theorem radial_band_weight_bound (n : ℕ) {χ : Space3 → ℝ}
    (hχB : ∀ k, |χ k| ≤ 1)
    (hχS : ∀ k, (n : ℝ) ≤ ‖k‖ → χ k = 0) (m : ℕ) (k : Space3) :
    ‖((bracket k ^ m * χ k : ℝ) : ℂ)‖ ≤ (Real.sqrt (1 + (n : ℝ)^2))^m := by
  by_cases hk : (n : ℝ) ≤ ‖k‖
  · rw [hχS k hk, mul_zero, Complex.ofReal_zero, norm_zero]
    positivity
  have hb : 0 ≤ bracket k := by unfold bracket; positivity
  have hb' : bracket k ≤ Real.sqrt (1 + (n : ℝ)^2) := by
    unfold bracket
    apply Real.sqrt_le_sqrt
    gcongr
    exact le_of_not_ge hk
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb m)]
  exact (mul_le_of_le_one_right (pow_nonneg hb m) (hχB k)).trans (pow_le_pow_left₀ hb hb' m)

private theorem radial_band_xWeight (m : ℕ) (χ : Space3 → ℝ) (y : Amp) :
    xWeight m (weightedAmp y χ) = mulAmp (fun k => ((bracket k ^ m * χ k : ℝ) : ℂ)) y := by
  funext k
  simp only [xWeight, weightedAmp, mulAmp, smul_smul]
  rfl

private theorem radial_band_weight_measurable {χ : Space3 → ℝ}
    (hχ : Measurable χ) (m : ℕ) :
    Measurable (fun k => ((bracket k ^ m * χ k : ℝ) : ℂ)) := by
  have hb : Measurable (bracket : Space3 → ℝ) := by unfold bracket; fun_prop
  exact Complex.continuous_ofReal.measurable.comp ((hb.pow_const m).mul hχ)

/-- The bounded two-sided phase realization of the order-six Hessian. -/
def radialBandHessianMap (B : Bilinear) (χ : Space3 → ℝ) (hχ : Measurable χ)
    (hχB : ∀ k, |χ k| ≤ 1) (n : ℕ)
    (hχS : ∀ k, (n : ℝ) ≤ ‖k‖ → χ k = 0) : Phase →L[ℝ] Phase :=
  let M := mulPhase (radial_band_weight_measurable hχ 6) (radial_band_weight_bound n hχB hχS 6)
  M ∘L phaseRiesz ∘L (B ∘L M)

/-- Strong continuity of the restricted Hessian gives strong continuity
of its band realization on each input. -/
theorem radialBandHessianMap_continuousOn {K : Set ℝ} (B : ℝ → Bilinear)
    (hB : ∀ p, ContinuousOn (fun t => B t p) K)
    (χ : Space3 → ℝ) (hχ : Measurable χ) (hχB : ∀ k, |χ k| ≤ 1)
    (n : ℕ) (hχS : ∀ k, (n : ℝ) ≤ ‖k‖ → χ k = 0) (p : Phase) :
    ContinuousOn (fun t => radialBandHessianMap (B t) χ hχ hχB n hχS p) K := by
  let M := mulPhase (radial_band_weight_measurable hχ 6) (radial_band_weight_bound n hχB hχS 6)
  exact M.continuous.comp_continuousOn (phaseRiesz.continuous.comp_continuousOn (hB (M p)))

/-- The two-sided cutoff of the reduced-action Hessian is an actual
bounded phase operator. Its smooth, supported output pairs against every
order-zero free test using the same two cutoff weights. -/
theorem radial_band_hessian_of_form_map (B : Bilinear) (χ : Space3 → ℝ)
    (hχ : Measurable χ) (hχB : ∀ k, |χ k| ≤ 1) (n : ℕ)
    (hχS : ∀ k, (n : ℝ) ≤ ‖k‖ → χ k = 0) :
    ∃ H : Amp → Amp, ∀ u, X 0 u →
        let Hχ := weightedAmp (H (weightedAmp u χ)) χ
        SmoothEnergy Hχ ∧
          coordinates 0 Hχ = radialBandHessianMap B χ hχ hχB n hχS (coordinates 0 u) ∧
          ∀ v, X 0 v → 2 * (pairAmp Hχ v).re =
            B (coordinates 6 (weightedAmp u χ)) (coordinates 6 (weightedAmp v χ)) := by
  let w (k : Space3) : ℝ := bracket k ^ 6 * χ k
  have hMeas (m : ℕ) := radial_band_weight_measurable hχ m
  have hBound (m : ℕ) := radial_band_weight_bound n hχB hχS m
  let M := mulPhase (hMeas 6) (hBound 6)
  let D := B ∘L M
  have hX₀ {y : Amp} (hy : X 0 y) (m : ℕ) : X m (weightedAmp y χ) := by
    have hx := mulAmp_X hy (hMeas m) (hBound m)
    have hh : xWeight 0 (mulAmp (fun k => ((bracket k ^ m * χ k : ℝ) : ℂ)) y) =
        xWeight m (weightedAmp y χ) := by
      rw [radial_band_xWeight]
      funext k
      simp [xWeight, weightedAmp]
    rw [X, ← hh]
    exact hx
  have hM {y : Amp} (hy : X 0 y) : M (coordinates 0 y) = coordinates 6 (weightedAmp y χ) := by
    rw [show M = mulPhase (hMeas 6) (hBound 6) from rfl, mulPhase_apply _ _ hy]
    apply coordinates_eq_of_xWeight_eq
    rw [radial_band_xWeight]
    funext k
    simp [xWeight, weightedAmp]
  choose R hR hCoord hPair using phaseRiesz_spec
  let H (u : Amp) := xWeight 6 (xWeight 2 (R (B (coordinates 6 u))))
  refine ⟨H, fun u hu => ?_⟩
  let l := D (coordinates 0 u)
  let q := xWeight 2 (R l)
  have hq : X 0 q := by
    simpa [X, q, show ∀ y : Amp, xWeight 0 y = y from fun y => by
      funext k; simp [xWeight, weightedAmp]] using hR l
  have hqC : coordinates 0 q = phaseRiesz l := by
    rw [← hCoord l]
    apply coordinates_eq_of_xWeight_eq
    funext k
    simp [q, xWeight, weightedAmp]
  let Hχ := weightedAmp (H (weightedAmp u χ)) χ
  have hEq : Hχ = xWeight 6 (weightedAmp q χ) := by
    have hr : B (coordinates 6 (weightedAmp u χ)) = l := by
      change B (coordinates 6 (weightedAmp u χ)) = B (M (coordinates 0 u))
      rw [hM hu]
    funext k
    dsimp only [Hχ, H]
    rw [hr]
    change weightedAmp (xWeight 6 q) χ k = _
    simp only [xWeight, weightedAmp, smul_smul, mul_comm (χ k)]
  have hOut (m : ℕ) : X m Hχ := by
    rw [hEq, X]
    have he : xWeight m (xWeight 6 (weightedAmp q χ)) =
        xWeight (m+6) (weightedAmp q χ) := by
      funext k
      simp only [xWeight, weightedAmp, smul_smul, pow_add, mul_assoc]
    rw [he]
    exact hX₀ hq (m+6)
  refine ⟨hOut, ?_, fun v hv => ?_⟩
  · change coordinates 0 Hχ = M (phaseRiesz l)
    rw [← hqC, hM hq]
    apply coordinates_eq_of_xWeight_eq
    rw [hEq]
    funext k
    simp [xWeight, weightedAmp]
  · let V := weightedAmp (weightedAmp v χ) (fun k => bracket k ^ 6 * (bracket k ^ 2)⁻¹)
    have hV : xWeight 2 V = xWeight 6 (weightedAmp v χ) := by
      funext k
      have hb : bracket k ≠ 0 := by unfold bracket; positivity
      simp only [V, xWeight, weightedAmp, smul_smul, ← mul_assoc]
      congr 2
      field_simp
    have hVX : X 2 V := by
      rw [X, hV]
      exact hX₀ hv 6
    have hvC := coordinates_eq_of_xWeight_eq hV
    have hweight : weightedAmp v w = xWeight 6 (weightedAmp v χ) := by
      funext k
      simp [xWeight, weightedAmp, smul_smul, w]
    change 2 * (pairAmp Hχ v).re = _
    have e : Hχ = weightedAmp q w := hEq.trans (by
      funext k
      simp [xWeight, weightedAmp, smul_smul, w])
    rw [e, radial_band_pair, hweight, ← hV, ← hPair l V hVX, hvC]
    change B (M (coordinates 0 u)) (coordinates 6 (weightedAmp v χ)) = _
    rw [hM hu]

/-- The compressed Hessian as a bounded phase operator and a physical
amplitude map with the same weak pairing. -/
theorem radial_band_hessian_of_form (B : Bilinear) (χ : Space3 → ℝ)
    (hχ : Measurable χ) (hχB : ∀ k, |χ k| ≤ 1) (n : ℕ)
    (hχS : ∀ k, (n : ℝ) ≤ ‖k‖ → χ k = 0) :
    ∃ (H : Amp → Amp) (L : Phase →L[ℝ] Phase),
      ∀ u, X 0 u →
        let Hχ := weightedAmp (H (weightedAmp u χ)) χ
        SmoothEnergy Hχ ∧ coordinates 0 Hχ = L (coordinates 0 u) ∧
          ∀ v, X 0 v → 2 * (pairAmp Hχ v).re =
            B (coordinates 6 (weightedAmp u χ)) (coordinates 6 (weightedAmp v χ)) := by
  obtain ⟨H,hH⟩ := radial_band_hessian_of_form_map B χ hχ hχB n hχS
  exact ⟨H,radialBandHessianMap B χ hχ hχB n hχS,hH⟩

/-- The literal selected action supplies the symmetric band generator
at every date. Its weak identity retains the actual differentiated
entrance rate against all Schwartz labels. -/
theorem radial_selected_band_hessian
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (χ : Space3 → ℝ)
    (hχ : Measurable χ) (hχB : ∀ k, |χ k| ≤ 1) (n : ℕ)
    (hχS : ∀ k, (n : ℝ) ≤ ‖k‖ → χ k = 0) :
    ∃ (H : Amp → Amp) (L : Phase →L[ℝ] Phase) (B : Bilinear),
      (∀ u, SmoothEnergy u → ∀ v : Label,
        HasDerivAt (fun s : ℝ => deriv (fun r : ℝ =>
          ell units (amplitude 1 v) (A.flow t r (A.y t + s • u))) t)
          (B (coordinates 6 u) (coordinates 6 (energyData units v))) 0) ∧
      ∀ u, X 0 u →
        let Hχ := weightedAmp (H (weightedAmp u χ)) χ
        SmoothEnergy Hχ ∧ coordinates 0 Hχ = L (coordinates 0 u) ∧
          ∀ v, X 0 v →
            2 * (pairAmp Hχ v).re =
              B (coordinates 6 (weightedAmp u χ)) (coordinates 6 (weightedAmp v χ)) ∧
            (pairAmp (H (weightedAmp u χ)) (weightedAmp v χ)).re =
              (pairAmp (H (weightedAmp v χ)) (weightedAmp u χ)).re := by
  obtain ⟨B, hSym, hRead⟩ := radial_selected_hamilton_reading_rate A t
  obtain ⟨H, L, hH⟩ := radial_band_hessian_of_form B χ hχ hχB n hχS
  refine ⟨H, L, B, hRead, fun u hu => ?_⟩
  obtain ⟨hSmooth, hL, hPair⟩ := hH u hu
  exact ⟨hSmooth, hL, fun v hv => ⟨hPair v hv, by
    have huv := hPair v hv
    have hvu := (hH v hv).2.2 u hu
    rw [radial_band_pair] at huv hvu
    rw [hSym] at huv
    linarith⟩⟩

end QG.Scalar.Geometry.Dirichlet
