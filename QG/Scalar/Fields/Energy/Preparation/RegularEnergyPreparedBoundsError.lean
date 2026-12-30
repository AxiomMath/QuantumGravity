import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBounds
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsShear

/-! Free chart error of the full prepared amplitude in the original
Fourier norms. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private taperedDilatedEnergy
  from QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularMesh

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 950000

private theorem regularEnergyPrepared_taper_error {s : Schedule} {j m : ℕ}
    (S : Stage s j) {w : Amp} (hw : X (m + 1) (toEnergy units w)) :
    let y := toEnergy units (weightedAmp w fun k => S.taper ‖k‖) - toEnergy units w
    X m y ∧ xNorm m y ≤ (2 / s.band j) * xNorm (m + 1) (toEnergy units w) := by
  intro y
  let W (k : Space3) := bracket k ^ m * (S.taper ‖k‖ - 1)
  have hb : 0 < s.band j := (s.slow _ (by simp)).2.2 j
  have hcont : Continuous S.taper := by
    have h : Continuous (fun r => 1 - (1 - S.taper r)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hW : Measurable W := by
    change Measurable (fun k => bracket k ^ m * (S.taper ‖k‖ - 1))
    exact (QG.Geometry.continuous_bracket.pow m).measurable.mul
      ((hcont.comp continuous_norm).measurable.sub measurable_const)
  have hBound (k : Space3) : |W k| ≤ (2 / s.band j) * bracket k ^ (m + 1) := by
    have hk₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
    have ht := taper_interval S ‖k‖
    by_cases hk : ‖k‖ ≤ s.band j / 2
    · have he : S.taper ‖k‖ - 1 = 0 := by linarith [S.taperStep.2.2.2.1 _ hk]
      simp only [W, he, mul_zero, abs_zero]
      positivity
    · have hkb : ‖k‖ ≤ bracket k := by
        unfold bracket
        exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
      have hHigh : 1 ≤ (2 / s.band j) * bracket k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hb, one_mul]
        linarith [lt_of_not_ge hk]
      simp only [W, abs_mul, abs_of_nonneg (pow_nonneg hk₀ m),
        abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, pow_succ]
      calc
        _ ≤ bracket k ^ m * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) (pow_nonneg hk₀ _)
        _ ≤ bracket k ^ m * ((2 / s.band j) * bracket k) :=
          mul_le_mul_of_nonneg_left hHigh (pow_nonneg hk₀ _)
        _ = _ := by ring
  have he : xWeight m y = weightedAmp (toEnergy units w) W := by
    funext k i
    simp only [y, W, xWeight, toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  simpa only [X, xNorm, he] using weighted_amplitude_of_X hw hW hBound

private theorem regularEnergyPrepared_tapered_xNorm_le {s : Schedule} {j : ℕ}
    (S : Stage s j) {L : ℝ} (hL : L ∈ Icc (1 / 4 : ℝ) 4)
    (m : ℕ) {f : Amp} (hf : Amplitude f) :
    let b := s.band j
    let C := 2 * 4 ^ m * (Real.sqrt (1 + b ^ 2) ^ m * Real.sqrt (units.hbar * b))
    X m (taperedDilatedEnergy S L f) ∧ xNorm m (taperedDilatedEnergy S L f) ≤ C * normAmp f := by
  intro b C
  let W (k : Space3) := bracket k ^ m * (Real.sqrt (units.hbar * ‖k‖) * S.taper ‖k‖)
  let D := Real.sqrt (1 + b ^ 2) ^ m * Real.sqrt (units.hbar * b)
  have hTaper : Continuous S.taper := by
    have h : Continuous (fun r => 1 - (1 - S.taper r)) :=
      continuous_const.sub (S.taperStep.2.1 0).continuous
    simpa only [sub_sub_cancel] using h
  have hW : Measurable W := by
    unfold W bracket
    fun_prop
  have hBound (k : Space3) : |W k| ≤ D * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : b ≤ ‖k‖
    · have he : S.taper ‖k‖ = 0 := by linarith [S.taperStep.2.2.2.2 _ hk]
      simpa only [W, he, mul_zero, abs_zero] using (show 0 ≤ D from by dsimp [D]; positivity)
    · have hkb := le_of_not_ge hk
      have ht := taper_interval S ‖k‖
      have hBracket : bracket k ≤ Real.sqrt (1 + b ^ 2) :=
        Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hkb 2) _)
      have hRoot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkb units.quantum.le)
      have hNonneg : 0 ≤ W k := by
        exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (mul_nonneg (Real.sqrt_nonneg _) ht.1)
      rw [abs_of_nonneg hNonneg]
      exact mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket m)
        ((mul_le_of_le_one_right (Real.sqrt_nonneg _) ht.2).trans hRoot)
        (mul_nonneg (Real.sqrt_nonneg _) ht.1) (by positivity)
  have hZero : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  have hf₀ : X 0 f := by simpa only [X, hZero] using hf
  let z := toEnergy units (weightedAmp f fun k => S.taper ‖k‖)
  have he : xWeight m z = weightedAmp f W := by
    funext k
    simp only [z, xWeight, toEnergy, weightedAmp, W, smul_smul]
  have hWeighted : X m z ∧ xNorm m z ≤ D * normAmp f := by
    simpa only [X, xNorm, he, hZero] using weighted_amplitude_of_X hf₀ hW hBound
  obtain ⟨hz, hn⟩ := dilatedEnergy_X_active hL hWeighted.1
  exact ⟨hz, hn.trans ((mul_le_mul_of_nonneg_left hWeighted.2 (by positivity)).trans_eq
    (by dsimp [C, D]; ring))⟩

/-- The distance to a native entrance after dilation is bounded by three
terms on the full amplitudes. These are the unweighted mesh error,
the literal annular shift, and the high tail of the reference. The band constant is common
to all coherent coordinates and reference amplitudes at this stage. -/
theorem regularEnergyPrepared_xNorm_le_errors {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) (m : ℕ) :
    let b := s.band j
    let C := 2 * 4 ^ m * (Real.sqrt (1 + b ^ 2) ^ m * Real.sqrt (units.hbar * b))
    ∀ (p : EuclideanSpace ℂ (Fin S.modes.d)) {w : Amp},
      Amplitude w → SmoothEnergy (toEnergy units w) →
      let v := S.project (S.modes.vector p)
      let y := dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A) v)
      xNorm m (y - dilatedEnergy L (toEnergy units w)) ≤
        C * (normAmp (v - w) + normAmp (regularEnergyAnnularShift A v)) +
          (2 * 4 ^ m) * ((2 / s.band j) * xNorm (m + 1) (toEnergy units w)) := by
  intro b C p w hw hEnergy v y
  let T := taperedDilatedEnergy S L
  have hT {f : Amp} (hf : Amplitude f) : X m (T f) ∧ xNorm m (T f) ≤ C * normAmp f :=
    regularEnergyPrepared_tapered_xNorm_le S hL m hf
  have hv : Amplitude v := stage_project_amplitude S (S.modes.vector p)
  let a := regularEnergyAnnularShift A v
  have he : y - dilatedEnergy L (toEnergy units w) =
      (T (v - w) - T a) + (T w - dilatedEnergy L (toEnergy units w)) := by
    change T (v - a) - dilatedEnergy L (toEnergy units w) = _
    simp only [map_sub]
    abel
  rw [he]
  obtain ⟨hVW, hVWNorm⟩ := hT (amplitude_sub hv hw)
  obtain ⟨hA, hANorm⟩ := hT (regularEnergyAnnularShift_valid A v)
  obtain ⟨hTail, hTailNorm⟩ := regularEnergyPrepared_taper_error (m := m) S (hEnergy (m + 1))
  obtain ⟨hTailD, hTailDNorm⟩ := dilatedEnergy_X_active hL hTail
  change X m (dilatedEnergy L (toEnergy units (weightedAmp w fun k => S.taper ‖k‖) -
    toEnergy units w)) at hTailD
  rw [dilatedEnergy_sub] at hTailD hTailDNorm
  change X m (T w - dilatedEnergy L (toEnergy units w)) at hTailD
  change xNorm m (T w - dilatedEnergy L (toEnergy units w)) ≤ _ at hTailDNorm
  calc
    _ ≤ xNorm m (T (v - w) - T a) + xNorm m (T w - dilatedEnergy L (toEnergy units w)) :=
      xNorm_add_le (x_sub hVW hA) hTailD
    _ ≤ (C * normAmp (v - w) + C * normAmp a) +
        (2 * 4 ^ m) * ((2 / s.band j) * xNorm (m + 1) (toEnergy units w)) := by
      apply add_le_add
      · rw [sub_eq_add_neg, ← neg_one_smul ℝ]
        refine (xNorm_add_le hVW (x_smul (-1 : ℝ) hA)).trans ?_
        rw [xNorm_smul (-1 : ℝ) hA, abs_neg, abs_one, one_mul]
        exact add_le_add hVWNorm hANorm
      · exact hTailDNorm.trans (mul_le_mul_of_nonneg_left hTailNorm (by positivity))
    _ = _ := by rw [mul_add]

/-- The shear term in the Fourier chart estimate can be taken at the
uncompressed reference. The mesh error is multiplied by the explicit
Lipschitz loss of the fixed annulus. -/
theorem regularEnergyPrepared_xNorm_le_centre_errors {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi L : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (hL : L ∈ Icc (1 / 4 : ℝ) 4) (m : ℕ)
    (p : EuclideanSpace ℂ (Fin S.modes.d)) {w : Amp}
    (hw : Amplitude w) (hEnergy : SmoothEnergy (toEnergy units w)) :
    let b := s.band j
    let C := 2 * 4 ^ m * (Real.sqrt (1 + b ^ 2) ^ m * Real.sqrt (units.hbar * b))
    let v := S.project (S.modes.vector p)
    let y := dilatedEnergy L (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A) v)
    let H := (12 / units.hbar) * ‖A.form‖ * (normAmp v + normAmp w)
    xNorm m (y - dilatedEnergy L (toEnergy units w)) ≤
      C * ((1 + H) * normAmp (v - w) + normAmp (regularEnergyAnnularShift A w)) +
        (2 * 4 ^ m) * ((2 / b) * xNorm (m + 1) (toEnergy units w)) := by
  intro b C v y H
  have hv : Amplitude v := stage_project_amplitude S (S.modes.vector p)
  let f := regularEnergyAnnularShift A v
  let g := regularEnergyAnnularShift A w
  have hf : Amplitude f := regularEnergyAnnularShift_valid A v
  have hg : Amplitude g := regularEnergyAnnularShift_valid A w
  have hTriangle : normAmp f ≤ normAmp (f - g) + normAmp g := by
    rw [← ampLp_norm hf, ← ampLp_norm hg, ← ampLp_norm (amplitude_sub hf hg), ampLp_sub hf hg]
    exact (by simpa only [sub_add_cancel] using norm_add_le (ampLp f - ampLp g) (ampLp g))
  have hShear : normAmp f ≤ H * normAmp (v - w) + normAmp g :=
    hTriangle.trans (add_le_add (regularEnergyPrepared_annularShift_lipschitz A hv hw) le_rfl)
  refine (regularEnergyPrepared_xNorm_le_errors S A hL m p hw hEnergy).trans ?_
  change C * (normAmp (v - w) + normAmp f) +
      (2 * 4 ^ m) * ((2 / b) * xNorm (m + 1) (toEnergy units w)) ≤ _
  refine add_le_add ?_ le_rfl
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine mul_le_mul_of_nonneg_left ?_ hC
  calc
    _ ≤ normAmp (v - w) + (H * normAmp (v - w) + normAmp g) := add_le_add le_rfl hShear
    _ = _ := by ring

end QG.Scalar.Fields
