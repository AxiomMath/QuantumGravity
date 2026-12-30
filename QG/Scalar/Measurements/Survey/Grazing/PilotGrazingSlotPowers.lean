import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingFrequencyCompact
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingOddTransfer
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalizedFourier

/-! Smooth radial half-powers for the two ordinary Fourier slots. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.Boson QG.Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap

open private grazingComplexFourier_eq_faceFlat from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularVolume

set_option autoImplicit false
set_option maxHeartbeats 1000000

private abbrev Aperture := 𝓢(Space3, ℂ)

private def cutBump : ContDiffBump (257/32 : ℝ) :=
  ⟨8, 513/64, by norm_num, by norm_num⟩

private def cutoff (k : Space3) : ℝ := cutBump (‖k‖^2)

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := cutBump.contDiff.comp (contDiff_norm_sq ℝ)

private theorem cutoff_range (k : Space3) : cutoff k ∈ Icc (0:ℝ) 1 :=
  ⟨cutBump.nonneg, cutBump.le_one⟩

private theorem cutoff_one (k : Space3) (hk : ‖k‖ ∈ Icc (1/4:ℝ) 4) : cutoff k = 1 := by
  apply cutBump.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq]
  apply abs_le.mpr
  have hLo := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hk.1 2
  have hHi := pow_le_pow_left₀ (norm_nonneg k) hk.2 2
  dsimp only [cutBump]
  constructor <;> linarith

private theorem cutoff_neg (k : Space3) : cutoff (-k) = cutoff k := by simp only [cutoff, norm_neg]

private theorem cutoff_zero_small (k : Space3) (hk : ‖k‖^2 ≤ 1/128) : cutoff k = 0 := by
  apply cutBump.zero_of_le_dist
  rw [Real.dist_eq]
  have h : cutBump.rOut ≤ -(‖k‖^2 - (257/32 : ℝ)) := by dsimp only [cutBump]; linarith
  exact h.trans (neg_le_abs _)

private theorem cutoff_zero_large (k : Space3) (hk : 5 ≤ ‖k‖) : cutoff k = 0 := by
  apply cutBump.zero_of_le_dist
  rw [Real.dist_eq]
  have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) hk 2
  have h : cutBump.rOut ≤ ‖k‖^2 - (257/32 : ℝ) := by dsimp only [cutBump]; linarith
  exact h.trans (le_abs_self _)

/-- The extra bump gives a positive scalar under the square roots only where
the multiplier already vanishes. -/
private def innerBump : ContDiffBump (0 : ℝ) :=
  ⟨1/256, 1/128, by norm_num, by norm_num⟩

private def paddedSquare (u : ℝ) : ℝ := u^2 + innerBump u

private theorem paddedSquare_pos (u : ℝ) : 0 < paddedSquare u := by
  by_cases hu : u = 0
  · subst u
    simpa only [paddedSquare, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add,
      innerBump.one_of_mem_closedBall (mem_closedBall_self innerBump.rIn_pos.le)] using zero_lt_one
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) innerBump.nonneg

private def halfPower (u : ℝ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (paddedSquare u)))

private theorem halfPower_pos (u : ℝ) : 0 < halfPower u :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 (paddedSquare_pos u)))

private theorem halfPower_smooth : ContDiff ℝ ∞ halfPower := by
  have h0 : ContDiff ℝ ∞ paddedSquare := (contDiff_id.pow 2).add innerBump.contDiff
  exact ((h0.sqrt (fun u => (paddedSquare_pos u).ne')).sqrt
    (fun u => (Real.sqrt_pos.2 (paddedSquare_pos u)).ne')).sqrt
    (fun u => (Real.sqrt_pos.2 (Real.sqrt_pos.2 (paddedSquare_pos u))).ne')

private def multiplierScalar (s : Bool) (u : ℝ) : ℂ :=
  (cutBump u * (if s then halfPower u else (halfPower u)⁻¹) : ℝ)

private theorem multiplierScalar_smooth (s : Bool) : ContDiff ℝ ∞ (multiplierScalar s) := by
  cases s
  · exact Complex.ofRealCLM.contDiff.comp
      (cutBump.contDiff.mul (halfPower_smooth.inv fun u => (halfPower_pos u).ne'))
  · exact Complex.ofRealCLM.contDiff.comp (cutBump.contDiff.mul halfPower_smooth)

private def multiplier (s : Bool) (k : Space3) : ℂ := multiplierScalar s (‖k‖^2)

private theorem multiplier_smooth (s : Bool) : ContDiff ℝ ∞ (multiplier s) :=
  (multiplierScalar_smooth s).comp (contDiff_norm_sq ℝ)

private theorem multiplier_eq (s : Bool) (k : Space3) :
    multiplier s k = ((cutoff k * (if s then Real.sqrt ‖k‖ else (Real.sqrt ‖k‖)⁻¹) : ℝ) : ℂ) := by
  change ((cutoff k * (if s then halfPower (‖k‖^2) else (halfPower (‖k‖^2))⁻¹) : ℝ) : ℂ) = _
  by_cases hk : ‖k‖^2 ≤ 1/128
  · simp only [cutoff_zero_small k hk, zero_mul]
  have hInner : innerBump (‖k‖^2) = 0 := by
    apply innerBump.zero_of_le_dist
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    exact le_of_not_ge hk
  have hPower : halfPower (‖k‖^2) = Real.sqrt ‖k‖ := by
    rw [halfPower, paddedSquare, hInner, add_zero, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  rw [hPower]

private theorem multiplier_compact (s : Bool) : HasCompactSupport (multiplier s) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) 5) fun k hk => ?_
  rw [multiplier_eq, cutoff_zero_large]
  · simp
  · exact (not_le.mp (fun h => hk (by simpa only [mem_closedBall, dist_zero_right] using h))).le

private theorem multiplier_radial (s : Bool) (k : Space3) :
    ∃ a : ℂ, ∀ i, grazingD i (multiplier s) k = a * (k i : ℂ) := by
  let a := deriv (multiplierScalar s) (‖k‖^2)
  have hScalar : HasDerivAt (multiplierScalar s) a (‖k‖^2) :=
    ((multiplierScalar_smooth s).differentiable (by simp) _).hasDerivAt
  have h := hScalar.hasFDerivAt.comp k (hasStrictFDerivAt_norm_sq k).hasFDerivAt
  refine ⟨2*a, fun i => ?_⟩
  change fderiv ℝ ((multiplierScalar s) ∘ fun z : Space3 => ‖z‖^2) k (axis i) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    two_smul, add_apply, innerSL_apply_apply, Complex.real_smul, Complex.ofReal_add]
  simp only [axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  ring

private theorem slot_multiplier_factor (s : Bool) {K : ℝ} (hK : 0 < K) (k : Space3) :
    let l := Real.sqrt K
    let a := if s then l else l⁻¹
    let weight := if s then (1:ℝ) else ‖k‖
    (weight : ℂ) * (a : ℂ) * multiplier s (K⁻¹ • k) =
      ((cutoff (K⁻¹ • k) * Real.sqrt ‖k‖ : ℝ) : ℂ) := by
  intro l a weight
  let ξ : Space3 := K⁻¹ • k
  have hl : 0 < l := Real.sqrt_pos.mpr hK
  have hlK : l^2 = K := Real.sq_sqrt hK.le
  have hNorm : ‖k‖ = l^2 * ‖ξ‖ := by
    rw [hlK, show ‖ξ‖ = K⁻¹ * ‖k‖ by
      change ‖K⁻¹ • k‖ = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le)],
      ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
  have hSqrt : Real.sqrt ‖k‖ = l * Real.sqrt ‖ξ‖ := by
    rw [hNorm, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
  change (weight : ℂ) * (a : ℂ) * multiplier s ξ = ((cutoff ξ * Real.sqrt ‖k‖ : ℝ) : ℂ)
  rw [multiplier_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [hSqrt]
  cases s
  · change ‖k‖ * l⁻¹ * (cutoff ξ * (Real.sqrt ‖ξ‖)⁻¹) = cutoff ξ * (l * Real.sqrt ‖ξ‖)
    calc
      _ = cutoff ξ * (l * ((l * l⁻¹) * (‖ξ‖ / Real.sqrt ‖ξ‖))) := by
        rw [hNorm, div_eq_mul_inv]
        ring
      _ = _ := by rw [mul_inv_cancel₀ hl.ne', one_mul, Real.div_sqrt]
  · change 1 * l * (cutoff ξ * Real.sqrt ‖ξ‖) = cutoff ξ * (l * Real.sqrt ‖ξ‖)
    ring

/-- Cut the half-powered ordinary slots to the normalized annulus and realize
each one by envelopes in a single compact family. -/
theorem pilotGrazingSlotPowers {U : Set 𝓢(Space3, ℂ)} (hU : IsCompact U) :
    ∃ χ : Space3 → ℝ, Continuous χ ∧ (∀ k, χ k ∈ Icc (0:ℝ) 1) ∧
      (∀ k, ‖k‖ ∈ Icc (1/4:ℝ) 4 → χ k = 1) ∧
    ∃ V : Set 𝓢(Space3, ℂ), IsCompact V ∧
    ∀ (q N : ℕ) {K : ℝ}, 1 ≤ K → Real.sqrt K ≤ (N:ℝ)^2 →
    ∀ (y p : Space3) (s : Bool) (H : Axis → Axis → 𝓢(Space3, ℂ)), (∀ i j, H i j ∈ U) →
    PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H i j)) →
    ∃ G : Axis → Axis → 𝓢(Space3, ℂ), (∀ i j, G i j ∈ V) ∧
      PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (G i j)) ∧
      let Z := pilotGrazingSlotSpectrum N q K y p H
      let Z' := pilotGrazingSlotSpectrum N (q+2) K y p G
      (if s then Z' else weightedAmp Z' (fun k => ‖k‖)) =
        weightedAmp (weightedAmp Z (fun k => Real.sqrt ‖k‖)) (fun k => χ (K⁻¹ • k)) := by
  choose W hW hMultiply using fun s =>
    pilotGrazingFrequencyCompact hU (multiplier_smooth s) (multiplier_compact s)
  let scale (x : ℝ × Aperture) : Aperture := (x.1 : ℂ) • x.2
  have hScale : Continuous scale :=
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  refine ⟨cutoff, cutoff_smooth.continuous, cutoff_range, cutoff_one,
    scale '' (Icc (0:ℝ) 1 ×ˢ (W false ∪ W true)),
    (isCompact_Icc.prod ((hW false).union (hW true))).image hScale, ?_⟩
  intro q N K hK hN y p s H hH hOdd
  let l := Real.sqrt K
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hl : 1 ≤ l := Real.one_le_sqrt.mpr hK
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hNN : 0 < (N:ℝ)^2 := hl₀.trans_le hN
  let a := if s then l else l⁻¹
  have ha₀ : 0 ≤ a := by
    cases s
    · exact inv_nonneg.mpr hl₀.le
    · exact hl₀.le
  have haN : a ≤ (N:ℝ)^2 := by
    cases s
    · exact (inv_le_one_of_one_le₀ hl).trans (hl.trans hN)
    · exact hN
  let t := a / (N:ℝ)^2
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha₀ hNN.le, (div_le_one hNN).mpr haN⟩
  have htN : (N:ℝ)^2 * t = a := mul_div_cancel₀ a hNN.ne'
  have htC : (N:ℂ)^2 * (t:ℂ) = (a:ℂ) := by exact_mod_cast htN
  choose B hBW hB using fun i j => hMultiply s (H i j) (hH i j) hl p
  let G (i j : Axis) : Aperture := (t:ℂ) • B i j
  have hBOdd := pilotGrazingOddTransfer hl₀ y p H B hOdd (multiplier s)
    (multiplier_smooth s) (multiplier_radial s) hB
  have hGOdd : PilotGrazingOddTensor (fun i j => pilotGrazingModulate l y p (G i j)) := by
    convert hBOdd.mul (t:ℂ) using 1
    funext i j x
    simp only [G, pilotGrazingModulate, smul_apply, smul_eq_mul]
    rw [mul_left_comm]
  refine ⟨G, fun i j => ⟨(t, B i j), ⟨ht, ?_⟩, rfl⟩, hGOdd, ?_⟩
  · cases s
    · exact Or.inl (hBW i j)
    · exact Or.inr (hBW i j)
  intro Z Z'
  let ζ (k : Space3) := l⁻¹ • (k-K • p)
  have hArg (k : Space3) : p + l⁻¹ • ζ k = K⁻¹ • k := by
    have hSq : l^2 = K := Real.sq_sqrt hK₀.le
    change p + l⁻¹ • (l⁻¹ • (k-K • p)) = _
    rw [smul_smul, ← pow_two, inv_pow, hSq, smul_sub, smul_smul,
      inv_mul_cancel₀ hK₀.ne', one_smul]
    abel
  have hF (k : Space3) (i j : Axis) :
      faceFlatComplexFourier (G i j) (ζ k) =
        (t:ℂ) * (multiplier s (K⁻¹ • k) * faceFlatComplexFourier (H i j) (ζ k)) := by
    rw [← grazingComplexFourier_eq_faceFlat, ← grazingComplexFourier_eq_faceFlat]
    simp only [G, map_smul, smul_apply, smul_eq_mul, hB, hArg]
  let z (n : ℕ) (T : Axis → Axis → Aperture) (k : Space3) (i j : Axis) :=
    ((l⁻¹ ^ 3 : ℝ) : ℂ) * (N:ℂ)^n * grazingCarrierPhase (-k) y *
      faceFlatComplexFourier (T i j) (ζ k)
  let weight (k : Space3) := if s then (1:ℝ) else ‖k‖
  let w (k : Space3) := cutoff (K⁻¹ • k) * Real.sqrt ‖k‖
  have hz (k : Space3) (i j : Axis) :
      (weight k : ℂ) * z (q+2) G k i j = (w k : ℂ) * z q H k i j := by
    change (weight k : ℂ) * (((l⁻¹ ^ 3 : ℝ) : ℂ) * (N:ℂ)^(q+2) *
      grazingCarrierPhase (-k) y * faceFlatComplexFourier (G i j) (ζ k)) = (w k : ℂ) * z q H k i j
    rw [hF, pow_add]
    calc
      _ = ((weight k : ℂ) * ((N:ℂ)^2 * (t:ℂ)) * multiplier s (K⁻¹ • k)) * z q H k i j := by
        dsimp only [z]
        ring
      _ = _ := by rw [htC, slot_multiplier_factor s hK₀ k]
  have hWeightEven (k : Space3) : weight (-k) = weight k := by simp only [weight, norm_neg]
  have hwEven (k : Space3) : w (-k) = w k := by simp only [w, smul_neg, cutoff_neg, norm_neg]
  have hWeight : (if s then Z' else weightedAmp Z' (fun k => ‖k‖)) = weightedAmp Z' weight := by
    cases s
    · rfl
    · funext k
      change Z' k = (1:ℝ) • Z' k
      rw [one_smul]
  rw [hWeight]
  funext k σ
  rcases σ with ⟨i, j⟩ | ⟨⟩
  · simp only [weightedAmp, Pi.smul_apply, Complex.real_smul]
    change (weight k : ℂ) * ((z (q+2) G k i j + conj (z (q+2) G (-k) i j))/2) =
      (cutoff (K⁻¹ • k) : ℂ) * ((Real.sqrt ‖k‖ : ℂ) *
        ((z q H k i j + conj (z q H (-k) i j))/2))
    have hConj := congrArg (fun v : ℂ => conj v) (hz (-k) i j)
    change conj ((weight (-k) : ℂ) * z (q+2) G (-k) i j) =
      conj ((w (-k) : ℂ) * z q H (-k) i j) at hConj
    simp only [map_mul, Complex.conj_ofReal, hWeightEven, hwEven] at hConj
    calc
      _ = ((weight k : ℂ) * z (q+2) G k i j + (weight k : ℂ) * conj (z (q+2) G (-k) i j))/2 := by ring
      _ = _ := by
        rw [hz, hConj]
        simp only [w, Complex.ofReal_mul]
        ring
  · simp [weightedAmp, Z, Z', pilotGrazingSlotSpectrum]

end QG.Scalar.Measurements.Stations
