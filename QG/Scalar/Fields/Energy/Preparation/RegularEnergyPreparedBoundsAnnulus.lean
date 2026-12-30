import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsError

/-! The annular correction has a Fourier price at its fixed annular
ceiling, independently of the native stage band. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private taperedDilatedEnergy from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh
open private dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private regularEnergyPrepared_taper_error regularEnergyPrepared_tapered_xNorm_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsError

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 900000

/-- The stage taper is a contraction in every Fourier energy order.
For an annular shift the weight is controlled by the fixed upper
annular radius even if the mesh band tends to infinity. -/
theorem regularEnergyPrepared_annularShift_xNorm_le {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) (m : ℕ) (z : Amp) :
    X m (taperedDilatedEnergy S L (regularEnergyAnnularShift A z)) ∧
      xNorm m (taperedDilatedEnergy S L (regularEnergyAnnularShift A z)) ≤
        2 * 4 ^ m * (Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi)) *
          normAmp (regularEnergyAnnularShift A z) := by
  let f := regularEnergyAnnularShift A z
  let K : Set Space3 := {k | ‖k‖ ≤ hi}
  let W₀ (k : Space3) := bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)
  let W := K.indicator W₀
  let D := Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi)
  have hTaper : Continuous S.taper := by
    have h : Continuous (fun r => 1 - (1 - S.taper r)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hW₀ : Measurable W₀ := by unfold W₀ bracket; fun_prop
  have hW : Measurable W := hW₀.indicator (measurableSet_le measurable_norm measurable_const)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hBound (k : Space3) : |W k| ≤ D * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ K
    · rw [show W k = W₀ k from indicator_of_mem hk _]
      have hkb : ‖k‖ ≤ hi := hk
      have ht := taper_interval S ‖k‖
      have hBracket : bracket k ≤ Real.sqrt (1 + hi ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hkb 2) _)
      have hRoot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkb units.quantum.le)
      have hNonneg : 0 ≤ W₀ k :=
        mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (mul_nonneg (Real.sqrt_nonneg _) ht.1)
      rw [abs_of_nonneg hNonneg]
      exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket m)
        ((mul_le_of_le_one_right (Real.sqrt_nonneg _) ht.2).trans hRoot)
        (mul_nonneg (Real.sqrt_nonneg _) ht.1) (by positivity)
    · rw [show W k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hD
  have hZero : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  have hf₀ : X 0 f := by simpa only [X, hZero] using regularEnergyAnnularShift_valid A z
  let b := toEnergy units (weightedAmp f fun k => S.taper ‖k‖)
  have he : xWeight m b = weightedAmp f W := by
    funext k
    by_cases hk : k ∈ K
    · simp only [b, xWeight, toEnergy, weightedAmp, W, W₀, indicator_of_mem hk, smul_smul]
    · have hf : f k = 0 :=
        regularEnergyAnnularShift_support A z k (fun h => hk h.2)
      simp only [b, xWeight, toEnergy, weightedAmp, W, indicator_of_notMem hk, hf, smul_zero]
  have hWeighted : X m b ∧ xNorm m b ≤ D * normAmp f := by
    simpa only [X, xNorm, he, hZero] using weighted_amplitude_of_X hf₀ hW hBound
  obtain ⟨hb, hNorm⟩ := dilatedEnergy_X_active hL hWeighted.1
  exact ⟨hb, hNorm.trans ((mul_le_mul_of_nonneg_left hWeighted.2 (by positivity)).trans_eq
    (by dsimp only [D]; ring))⟩

/-- The original prepared mesh has the stage-band price only on
the mesh approximation. The correction at the uncompressed reference
and its Lipschitz error use the fixed annulus price. -/
theorem regularEnergyPrepared_xNorm_le_fixedAnnulus_errors {s : Schedule} {j : ℕ}
    (S : Stage s j) {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) (m : ℕ)
    (p : EuclideanSpace ℂ (Fin S.modes.d)) {w : Amp}
    (hw : Amplitude w) (hEnergy : SmoothEnergy (toEnergy units w)) :
    let b := s.band j
    let C := 2 * 4 ^ m * (Real.sqrt (1 + b ^ 2) ^ m * Real.sqrt (units.hbar * b))
    let H := 2 * 4 ^ m * (Real.sqrt (1 + hi ^ 2) ^ m * Real.sqrt (units.hbar * hi))
    let v := S.project (S.modes.vector p)
    let y := dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A) v)
    let M := (12 / units.hbar) * ‖A.form‖ * (normAmp v + normAmp w)
    xNorm m (y - dilatedEnergy L (toEnergy units w)) ≤
      C * normAmp (v - w) + H * (M * normAmp (v - w) + normAmp (regularEnergyAnnularShift A w)) +
        (2 * 4 ^ m) * ((2 / b) * xNorm (m + 1) (toEnergy units w)) := by
  intro b C H v y M
  let T := taperedDilatedEnergy S L
  let f := regularEnergyAnnularShift A v
  let g := regularEnergyAnnularShift A w
  have hv : Amplitude v := stage_project_amplitude S (S.modes.vector p)
  have hf : Amplitude f := regularEnergyAnnularShift_valid A v
  have hg : Amplitude g := regularEnergyAnnularShift_valid A w
  have hTriangle : normAmp f ≤ normAmp (f - g) + normAmp g := by
    rw [← ampLp_norm hf, ← ampLp_norm hg, ← ampLp_norm (amplitude_sub hf hg), ampLp_sub hf hg]
    simpa only [sub_add_cancel] using norm_add_le (ampLp f - ampLp g) (ampLp g)
  have hShear : normAmp f ≤ M * normAmp (v - w) + normAmp g :=
    hTriangle.trans (add_le_add (regularEnergyPrepared_annularShift_lipschitz A hv hw) le_rfl)
  have he : y - dilatedEnergy L (toEnergy units w) =
      (T (v - w) - T f) + (T w - dilatedEnergy L (toEnergy units w)) := by
    change T (v - f) - dilatedEnergy L (toEnergy units w) = _
    simp only [map_sub]
    abel
  rw [he]
  obtain ⟨hVW, hVWNorm⟩ := regularEnergyPrepared_tapered_xNorm_le S hL m (amplitude_sub hv hw)
  obtain ⟨hF, hFNorm⟩ := regularEnergyPrepared_annularShift_xNorm_le S A hL m v
  obtain ⟨hTail, hTailNorm⟩ := regularEnergyPrepared_taper_error (m := m) S (hEnergy (m + 1))
  obtain ⟨hTailD, hTailDNorm⟩ := dilatedEnergy_X_active hL hTail
  change X m (dilatedEnergy L (toEnergy units (weightedAmp w fun k => S.taper ‖k‖) -
    toEnergy units w)) at hTailD
  rw [dilatedEnergy_sub] at hTailD hTailDNorm
  change X m (T w - dilatedEnergy L (toEnergy units w)) at hTailD
  change xNorm m (T w - dilatedEnergy L (toEnergy units w)) ≤ _ at hTailDNorm
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hSubtract : xNorm m (T (v - w) - T f) ≤
      C * normAmp (v - w) + H * (M * normAmp (v - w) + normAmp g) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    refine (xNorm_add_le hVW (x_smul (-1 : ℝ) hF)).trans ?_
    rw [xNorm_smul (-1 : ℝ) hF, abs_neg, abs_one, one_mul]
    exact add_le_add hVWNorm (hFNorm.trans (mul_le_mul_of_nonneg_left hShear hH))
  exact (xNorm_add_le (x_sub hVW hF) hTailD).trans
    (add_le_add hSubtract (hTailDNorm.trans (mul_le_mul_of_nonneg_left hTailNorm (by positivity))))

end QG.Scalar.Fields
