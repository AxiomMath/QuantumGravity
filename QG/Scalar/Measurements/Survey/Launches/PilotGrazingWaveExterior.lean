import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWave
import QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

/-! Weighted Lebesgue L² exterior bounds for a normalized single grazing carrier. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Set MeasureTheory
open scoped SchwartzMap
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private exteriorDensity exteriorDensity_sq_shift_integrable exteriorDensity_sq_integral
  from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem grazingWave_exterior_of_decay
    (j m : ℕ) {d P L B : ℝ} (hd : 0 < d) (hP : 0 < P) (hL : 0 ≤ L)
    (c : Space3) (F : 𝓢(Space3, ℂ)) (e : Space3 → ℂ) (w : Space3 → ℝ)
    (hw : Continuous w) (hw₀ : ∀ z, 0 ≤ w z)
    (profile : ∀ z, ‖F z‖ = (d * Real.sqrt d) * ‖e (d • (z - c))‖)
    (decay : ∀ u, (1 + ‖u‖)^(j + m + 2) * ‖e u‖ ≤ B)
    (U : Set Space3) (hU : MeasurableSet U)
    (weight : ∀ z ∈ U, w z ≤ L * (1 + ‖d • (z - c)‖))
    (separation : ∀ z ∈ U, P ≤ d * ‖z - c‖) :
    IntegrableOn (fun z => (w z ^ j * ‖F z‖)^2) U ∧
      (∫ z in U, (w z ^ j * ‖F z‖)^2) ≤
        (L^j * B * Real.sqrt (∫ u, exteriorDensity u ^ 2) / P^m)^2 := by
  let M := ∫ u, exteriorDensity u ^ 2
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  let C := L^j * B
  let major (z : Space3) := ((d * Real.sqrt d) * (C / P^m))^2 *
    exteriorDensity (d • (z - c))^2
  have hMaj : Integrable major := (exteriorDensity_sq_shift_integrable c hd).const_mul _
  have hPoint (z : Space3) (hz : z ∈ U) : (w z ^ j * ‖F z‖)^2 ≤ major z := by
    let u := d • (z - c)
    let t := 1 + ‖u‖
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hPt : P ≤ t := by
      dsimp only [t, u]
      rw [norm_smul, Real.norm_of_nonneg hd.le]
      linarith only [separation z hz]
    have hD : 1 + ‖u‖^2 ≤ t^2 := by
      dsimp only [t]
      nlinarith only [norm_nonneg u]
    have hProd : (w z ^ j * ‖e u‖) * (P^m * (1 + ‖u‖^2)) ≤ C := by
      calc
        _ ≤ ((L * t)^j * ‖e u‖) * (t^m * t^2) := by
          have hW : w z ≤ L * t := weight z hz
          have hW₀ := hw₀ z
          gcongr
        _ = L^j * (t^(j + m + 2) * ‖e u‖) := by
          rw [mul_pow, pow_add, pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (decay u) (pow_nonneg hL j)
    have hBound : w z ^ j * ‖e u‖ ≤ (C / P^m) * exteriorDensity u := by
      refine ((le_div_iff₀ (by positivity : 0 < P^m * (1 + ‖u‖^2))).2 hProd).trans_eq ?_
      simp only [exteriorDensity, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [profile]
    change (w z ^ j * ((d * Real.sqrt d) * ‖e u‖))^2 ≤ major z
    calc
      _ = ((d * Real.sqrt d) * (w z ^ j * ‖e u‖))^2 := by ring
      _ ≤ ((d * Real.sqrt d) * ((C / P^m) * exteriorDensity u))^2 := by
        have hWeight₀ := hw₀ z
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hBound (by positivity)) _
      _ = major z := by
        change _ = ((d * Real.sqrt d) * (C / P^m))^2 * exteriorDensity u ^ 2
        ring
  refine ⟨?_, ?_⟩
  · apply hMaj.integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem hU] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hPoint z hz
  rw [← integral_indicator hU]
  calc
    _ ≤ ∫ z, major z := by
      refine integral_mono_of_nonneg (.of_forall fun z => ?_) hMaj (.of_forall fun z => ?_)
      · exact indicator_nonneg (fun _ _ => sq_nonneg _) _
      · by_cases hz : z ∈ U
        · simpa only [indicator_of_mem hz] using hPoint z hz
        · rw [indicator_of_notMem hz]
          dsimp [major]
          positivity
    _ = _ := by
      change (∫ z, ((d * Real.sqrt d) * (C / P^m))^2 * exteriorDensity (d • (z - c))^2) =
        (C * Real.sqrt M / P^m)^2
      rw [integral_const_mul, exteriorDensity_sq_integral c hd]
      change ((d * Real.sqrt d) * (C / P^m))^2 * ((d^3)⁻¹ * M) = _
      simp only [div_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hM]
      field_simp

/-- Weighted squared L² leakage in position and reciprocal coordinates, with
one constant uniform over the test family, scales, centers and measurable sets. -/
theorem pilotGrazingWave_exterior (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {V : ℝ} (hV : 0 ≤ V) (j m : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ {l K P : ℝ}, 0 < l → l ≤ K → 0 < P →
    ∀ (y ξ : Space3) (a : (Fin 3 → ℝ) → ℂ) (g f : 𝓢(Space3, ℂ)),
    ‖ξ‖ ≤ V*K → (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q g ≤ S q) →
    (∀ X, g X = a (fun i => X i)) →
    (∀ z, f z = pilotGrazingWave l y ξ a z) →
    ∀ U : Set Space3, MeasurableSet U →
    ((∀ z ∈ U, P ≤ l * ‖z-y‖) →
      IntegrableOn (fun z => ((1+l * ‖z-y‖)^j * ‖f z‖)^2) U ∧
      (∫ z in U, ((1+l * ‖z-y‖)^j * ‖f z‖)^2) ≤ (A/P^m)^2) ∧
    ((∀ k ∈ U, P ≤ l⁻¹ * ‖k-ξ‖) →
      IntegrableOn (fun k => ((1+‖k‖/K)^j * ‖faceFlatComplexFourier f k‖)^2) U ∧
      (∫ k in U, ((1+‖k‖/K)^j * ‖faceFlatComplexFourier f k‖)^2) ≤ (A/P^m)^2) := by
  let N := j + m + 2
  let I := Finset.Iic (N, 0)
  let D := ∑ q ∈ I, S q
  have hD : 0 ≤ D := Finset.sum_nonneg (fun q _ => hS q)
  obtain ⟨Bf, hBf, fourierDecay⟩ := grazingEnvelope_fourier_decay S hS N
  let B := max (2^N * D) Bf
  have hB : 0 ≤ B := hBf.trans (le_max_right _ _)
  refine ⟨(V + 2)^j * B * Real.sqrt (∫ u, exteriorDensity u ^ 2), by positivity, ?_⟩
  intro l K P hl hlK hP y ξ a g f hξ hSem hg hf U hU
  have hK : 0 < K := hl.trans_le hlK
  constructor
  · intro separation
    have hSup : (I.sup (schwartzSeminormFamily ℝ Space3 ℂ)) g ≤ D := by
      apply Seminorm.finset_sup_apply_le hD
      intro q hq
      exact (hSem q).trans (Finset.single_le_sum (fun i _ => hS i) hq)
    have decay (u : Space3) : (1 + ‖u‖)^N * ‖g u‖ ≤ B := by
      have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl g u
      rw [norm_iteratedFDeriv_zero] at h
      exact (h.trans (mul_le_mul_of_nonneg_left hSup (by positivity))).trans (le_max_left _ _)
    have profile (z : Space3) : ‖f z‖ = (l * Real.sqrt l) * ‖g (l • (z - y))‖ := by
      rw [hf, pilotGrazingWave, ← hg (l • (z - y))]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ l * Real.sqrt l by
        positivity), phase_norm, mul_one]
    exact grazingWave_exterior_of_decay j m hl hP (by positivity) y f g (fun z => 1 + l * ‖z - y‖)
      (by fun_prop) (fun z => by positivity) profile decay U hU (fun z _ => by
        rw [norm_smul, Real.norm_of_nonneg hl.le]
        have h : 1 ≤ V + 2 := by linarith only [hV]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h
          (show 0 ≤ 1 + l * ‖z - y‖ by positivity)) separation
  · intro separation
    have hd : 0 < l⁻¹ := inv_pos.mpr hl
    have hKd : 1 ≤ K * l⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hl, one_mul]
      exact hlK
    obtain ⟨f', hf', hFourier⟩ := pilotGrazingWave_fourier hl y ξ a g hg
    have hEq : f' = f := SchwartzMap.ext (fun z => (hf' z).trans (hf z).symm)
    subst f'
    have profile (k : Space3) :
        ‖faceFlatComplexFourier f k‖ = (l⁻¹ * Real.sqrt l⁻¹) *
          ‖faceFlatComplexFourier g (l⁻¹ • (k - ξ))‖ := by
      rw [hFourier k]
      have hAmp : (l * Real.sqrt l)⁻¹ = l⁻¹ * Real.sqrt l⁻¹ := by
        rw [Real.sqrt_inv, mul_inv_rev, mul_comm]
      rw [hAmp]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ l⁻¹ * Real.sqrt l⁻¹ by
        positivity), phase_norm, mul_one]
    have decay (u : Space3) : (1 + ‖u‖)^N * ‖faceFlatComplexFourier g u‖ ≤ B := by
      have h := fourierDecay (d := 1) zero_lt_one g (fun q => by simpa using hSem q) u
      rw [div_one] at h
      exact h.trans (le_max_right _ _)
    exact grazingWave_exterior_of_decay j m hd hP (by positivity) ξ (faceFlatComplexFourier f)
      (faceFlatComplexFourier g) (fun k => 1 + ‖k‖ / K)
      (by fun_prop) (fun k => by positivity) profile decay U hU (fun k _ => by
        let u := l⁻¹ • (k - ξ)
        have hNorm : ‖k‖ ≤ ‖k - ξ‖ + V * K := by
          calc
            _ = ‖k - ξ + ξ‖ := by rw [sub_add_cancel]
            _ ≤ ‖k - ξ‖ + ‖ξ‖ := norm_add_le _ _
            _ ≤ _ := add_le_add_right hξ _
        have hFraction : ‖k‖ / K ≤ ‖u‖ + V := by
          apply (div_le_iff₀ hK).2
          dsimp only [u]
          rw [norm_smul, Real.norm_of_nonneg hd.le]
          nlinarith only [hNorm, mul_le_mul_of_nonneg_right hKd (norm_nonneg (k - ξ))]
        change 1 + ‖k‖ / K ≤ (V + 2) * (1 + ‖u‖)
        nlinarith only [hFraction, hV, norm_nonneg u, mul_nonneg hV (norm_nonneg u)]
      ) separation

end QG.Scalar.Measurements.Stations
