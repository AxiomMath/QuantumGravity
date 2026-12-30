import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated

/-! Fixed-scale weighted bounds for the full matrix Fourier action. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ContDiff SchwartzMap

open private grazingIntegrated_temperate grazingIntegrated_scaled_slice
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
open private grazingRemainder_slice
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingRemainder
open private grazingZeroSymbolBounds
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMatrixSymbol

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Phase" => Space3 × Space3

private theorem grazingEnvelope_scaled_bound {l c : ℝ} (hl : 1 ≤ l)
    {k d : ℕ} (hd : d ≤ 2) {m : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n)
    (F : Phase → ℂ) (hF : PilotGrazingSymbolBounds l c k d m T F) (n : ℕ) (p : Phase) :
    ‖iteratedFDeriv ℝ n (pilotGrazingScaledSymbol l d F) p‖ ≤
      l^2 * l^(m n) * T n * (1+‖p‖)^(k+3) := by
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hInv₀ : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀
  have hInv₁ : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have hRadius : ‖l⁻¹ • p‖ ≤ ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg hInv₀]
    exact mul_le_of_le_one_left (norm_nonneg _) hInv₁
  have hWeight : (1+‖l⁻¹ • p‖)^(d+k+1) ≤ (1+‖p‖)^(k+3) := by
    calc
      _ ≤ (1+‖p‖)^(d+k+1) :=
        pow_le_pow_left₀ (by positivity) (add_le_add (le_refl _) hRadius) _
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)
  have hCoeff : l^d * (l⁻¹)^n ≤ l^2 :=
    (mul_le_of_le_one_right (pow_nonneg hl₀ _) (pow_le_one₀ hInv₀ hInv₁)).trans
      (pow_le_pow_right₀ hl hd)
  have hUnscaled : ‖iteratedFDeriv ℝ n F (l⁻¹ • p)‖ ≤
      l^(m n) * T n * (1+‖p‖)^(k+3) := by
    rcases le_total ‖(l⁻¹ • p).2‖ c with hNear | hFar
    · refine (hF.2.1 n _ hNear).trans ?_
      calc
        T n ≤ l^(m n) * T n := le_mul_of_one_le_left (hT n) (one_le_pow₀ hl)
        _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg hl₀ _) (hT n))
          (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
    · exact (hF.2.2 n _ hFar).trans
        (mul_le_mul_of_nonneg_left hWeight (mul_nonneg (pow_nonneg hl₀ _) (hT n)))
  rw [pilotGrazingScaledSymbol_iteratedFDeriv l d n F hF.1, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul hCoeff hUnscaled (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)

-- The two symbol estimates cover all frequencies regardless of the sign of the cutoff.
theorem pilotGrazingEnvelopeAction_bound (τ : Type) [Fintype τ] [DecidableEq τ]
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (k j : ℕ) {l c : ℝ} (hl : 1 ≤ l) (_hc : 0 < c) (m : ℕ → ℕ)
    (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) :
    ∃ K ≥ (0:ℝ), ∀ (g : τ → 𝓢(Space3, ℂ)),
    (∀ b q, schwartzSeminormFamily ℝ Space3 ℂ q (g b) ≤ S q) →
    ∀ (F : Phase → ℂ) (G : τ → τ → Phase → ℂ), PilotGrazingSymbolBounds l c k 2 m T F →
    (∀ a d, PilotGrazingSymbolBounds l c k 0 m T (G a d)) →
    ∀ a X, (1+‖X‖)^j * ‖pilotGrazingEnvelopeAction l F G g a X‖ ≤ K := by
  let M (n : ℕ) := 2 * l^2 * l^(m n) * T n
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hM (n : ℕ) : 0 ≤ M n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg l)) (pow_nonneg hl₀ _)) (hT n)
  obtain ⟨K, hK, hFourier⟩ :=
    pilotGrazingSymbol_bound S hS (fun _ => k+3) M hM (j+(k+3))
  refine ⟨(Fintype.card τ : ℝ) * K, mul_nonneg (Nat.cast_nonneg _) hK, ?_⟩
  intro g hg F G hF hG a X
  let δ := (1+‖X‖)^(k+3)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hWeight (z : Space3) :
      (1+‖(X,z)‖)^(k+3) ≤ δ * (1+‖z‖)^(k+3) := by
    have hProd : 1+‖(X,z)‖ ≤ (1+‖X‖) * (1+‖z‖) := by
      rw [Prod.norm_def]
      have hMax : max ‖X‖ ‖z‖ ≤ ‖X‖ + ‖z‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      nlinarith only [hMax, mul_nonneg (norm_nonneg X) (norm_nonneg z)]
    simpa only [δ, mul_pow] using pow_le_pow_left₀ (by positivity) hProd (k+3)
  let R (b : τ) (z : Space3) :=
    pilotGrazingScaledSymbol l 2 (if a = b then F else 0) (X,z) +
    pilotGrazingScaledSymbol l 0 (G a b) (X,z)
  let E (b : τ) := faceFlatComplexFourier
    (SchwartzMap.smulLeftCLM ℂ (R b) (faceFlatComplexFourier (g b))) (-X)
  have hEach (b : τ) : (1+‖X‖)^j * ‖E b‖ ≤ K := by
    let P : Phase → ℂ := if a = b then F else 0
    have hP : PilotGrazingSymbolBounds l c k 2 m T P := by
      by_cases hab : a = b
      · simpa only [P, ite_eq_left hab] using hF
      · simpa only [P, ite_eq_right hab] using grazingZeroSymbolBounds l c k 2 m T hl₀ hT
    let A := pilotGrazingScaledSymbol l 2 P
    let B := pilotGrazingScaledSymbol l 0 (G a b)
    have hA : (fun z : Space3 => A (X,z)).HasTemperateGrowth :=
      grazingIntegrated_scaled_slice l 2 P (grazingIntegrated_temperate hl hT P hP) X
    have hB : (fun z : Space3 => B (X,z)).HasTemperateGrowth :=
      grazingIntegrated_scaled_slice l 0 (G a b)
        (grazingIntegrated_temperate hl hT (G a b) (hG a b)) X
    have hR : (R b).HasTemperateGrowth := hA.add hB
    have hASmooth : ContDiff ℝ ∞ A :=
      (hP.1.comp (contDiff_id.const_smul l⁻¹)).const_smul (l^2)
    have hBSmooth : ContDiff ℝ ∞ B :=
      ((hG a b).1.comp (contDiff_id.const_smul l⁻¹)).const_smul (l^0)
    have hDeriv (n : ℕ) (z : Space3) :
        ‖iteratedFDeriv ℝ n (R b) z‖ ≤ δ * M n * (1+‖z‖)^(k+3) := by
      change ‖iteratedFDeriv ℝ n ((fun ζ : Space3 => A (X,ζ)) + fun ζ => B (X,ζ)) z‖ ≤ _
      rw [iteratedFDeriv_add_apply (hA.1.of_le (by simp)).contDiffAt
        (hB.1.of_le (by simp)).contDiffAt]
      calc
        _ ≤ ‖iteratedFDeriv ℝ n (fun ζ => A (X,ζ)) z‖ +
            ‖iteratedFDeriv ℝ n (fun ζ => B (X,ζ)) z‖ := norm_add_le _ _
        _ ≤ ‖iteratedFDeriv ℝ n A (X,z)‖ + ‖iteratedFDeriv ℝ n B (X,z)‖ :=
          add_le_add (grazingRemainder_slice hASmooth n X z) (grazingRemainder_slice hBSmooth n X z)
        _ ≤ l^2 * l^(m n) * T n * (1+‖(X,z)‖)^(k+3) +
            l^2 * l^(m n) * T n * (1+‖(X,z)‖)^(k+3) :=
          add_le_add (grazingEnvelope_scaled_bound hl le_rfl hT P hP n (X,z))
            (grazingEnvelope_scaled_bound hl (Nat.zero_le _) hT (G a b) (hG a b) n (X,z))
        _ = M n * (1+‖(X,z)‖)^(k+3) := by dsimp only [M]; ring
        _ ≤ M n * (δ * (1+‖z‖)^(k+3)) := mul_le_mul_of_nonneg_left (hWeight z) (hM n)
        _ = _ := by ring
    have hBound := hFourier (g b) (hg b) hδ.le (R b) hR hDeriv X
    apply (mul_le_mul_iff_of_pos_right hδ).mp
    calc
      _ = (1+‖X‖)^(j+(k+3)) * ‖E b‖ := by dsimp only [δ]; rw [pow_add]; ring
      _ ≤ _ := hBound
  change (1+‖X‖)^j * ‖∑ b, E b‖ ≤ _
  calc
    _ ≤ (1+‖X‖)^j * ∑ b, ‖E b‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ b, (1+‖X‖)^j * ‖E b‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _b : τ, K := Finset.sum_le_sum fun b _ => hEach b
    _ = _ := by simp

end QG.Scalar.Measurements.Stations
