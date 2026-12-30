import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingGeneratorRow

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Phase" => Space3 × Space3

open private complexFourierCLM from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private grazingZeroSymbolBounds from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMatrixSymbol
open private grazingIntegrated_temperate grazingIntegrated_scaled_slice
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
open private grazingSymbol_weightedConstant grazingSymbol_weightedConstant_nonneg
  grazingSymbol_weighted_deriv from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolBound

theorem flight_frame_envelope_price (k : ℕ) {c : ℝ} (hc : 0 < c)
    (m : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (S : ℕ × ℕ → ℝ) (hS : ∀ n, 0 ≤ S n) :
    ∃ J ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ g : Component → 𝓢(Space3, ℂ),
    (∀ a i, schwartzSeminormFamily ℝ Space3 ℂ i (g a) ≤ S i) →
    ∀ {F : Phase → ℂ} {G : Component → Component → Phase → ℂ},
    PilotGrazingSymbolBounds l c k 2 m T F →
    (∀ a b, PilotGrazingSymbolBounds l c k 0 m T (G a b)) →
    ∀ a X, (1+‖X‖)^3 * ‖pilotGrazingEnvelopeAction l F G g a X‖ ≤ J*l^2 := by
  obtain ⟨U, hU, hSchwartz⟩ := pilotGrazingSymbolSchwartz (k + 2) hc m T hT S hS
  let C := grazingSymbol_weightedConstant U 3 0
  have hC : 0 ≤ C := grazingSymbol_weightedConstant_nonneg U hU _ _
  let N : ℝ := Fintype.card Component
  let J := max 1 (N * (C + C))
  refine ⟨J, le_max_left _ _, ?_⟩
  intro l hl g hg F G hF hG a X
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hl₂ : 1 ≤ l ^ 2 := one_le_pow₀ hl
  let W := (1 + ‖X‖) ^ 3
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let A (R : Space3 → ℂ) (b : Component) :=
    faceFlatComplexFourier (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier (g b))) (-X)
  have hApply (R : Phase → ℂ) (hR : PilotGrazingSymbolBounds l c (k + 2) 0 m T R)
      (b : Component) :
      W * ‖A (fun z => pilotGrazingScaledSymbol l 0 R (X, z)) b‖ ≤ C := by
    obtain ⟨f, hf, hAction⟩ := hSchwartz hl R hR (g b) (hg b)
    have hDecay := grazingSymbol_weighted_deriv U hU (δ := 1) zero_le_one f
      (fun i => by simpa only [mul_one] using hf i) 3 0 X
    rw [norm_iteratedFDeriv_zero, hAction, mul_one] at hDecay
    exact hDecay
  let P (b : Component) : Phase → ℂ := if a = b then F else 0
  let P₀ (b : Component) (z : Space3) := pilotGrazingScaledSymbol l 0 (P b) (X, z)
  let G₀ (b : Component) (z : Space3) := pilotGrazingScaledSymbol l 0 (G a b) (X, z)
  let R (b : Component) (z : Space3) :=
    pilotGrazingScaledSymbol l 2 (P b) (X, z) + G₀ b z
  have hP (b : Component) : PilotGrazingSymbolBounds l c k 2 m T (P b) := by
    by_cases hab : a = b
    · simpa only [P, ite_eq_left hab] using hF
    · simpa only [P, ite_eq_right hab] using grazingZeroSymbolBounds l c k 2 m T hl₀ hT
  have hP₀ (b : Component) : PilotGrazingSymbolBounds l c (k + 2) 0 m T (P b) := by
    refine ⟨(hP b).1, (hP b).2.1, fun n p hp => ?_⟩
    simpa only [zero_add, add_comm 2 k] using (hP b).2.2 n p hp
  have hG₀ (b : Component) : PilotGrazingSymbolBounds l c (k + 2) 0 m T (G a b) := by
    refine ⟨(hG a b).1, (hG a b).2.1, fun n p hp => ((hG a b).2.2 n p hp).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg p)) (by omega))
      (mul_nonneg (pow_nonneg hl₀ _) (hT n))
  have hSplit (b : Component) : A (R b) b = l ^ 2 • A (P₀ b) b + A (G₀ b) b := by
    have hgP := grazingIntegrated_temperate hl hT (P b) (hP b)
    have hgG := grazingIntegrated_temperate hl hT (G a b) (hG a b)
    have hRP := grazingIntegrated_scaled_slice l 2 (P b) hgP X
    have hRP₀ : (P₀ b).HasTemperateGrowth := grazingIntegrated_scaled_slice l 0 (P b) hgP X
    have hRG₀ : (G₀ b).HasTemperateGrowth := grazingIntegrated_scaled_slice l 0 (G a b) hgG X
    let f := faceFlatComplexFourier (g b)
    have hMul : SchwartzMap.smulLeftCLM ℂ (R b) f =
        l ^ 2 • SchwartzMap.smulLeftCLM ℂ (P₀ b) f + SchwartzMap.smulLeftCLM ℂ (G₀ b) f := by
      have hR : (R b).HasTemperateGrowth := hRP.add hRG₀
      ext1 z
      rw [add_apply, smul_apply, SchwartzMap.smulLeftCLM_apply_apply hR,
        SchwartzMap.smulLeftCLM_apply_apply hRP₀, SchwartzMap.smulLeftCLM_apply_apply hRG₀]
      simp only [R, P₀, pilotGrazingScaledSymbol, pow_zero, one_smul, add_smul, smul_assoc]
    change complexFourierCLM (SchwartzMap.smulLeftCLM ℂ (R b) f) (-X) =
      l ^ 2 • complexFourierCLM (SchwartzMap.smulLeftCLM ℂ (P₀ b) f) (-X) +
        complexFourierCLM (SchwartzMap.smulLeftCLM ℂ (G₀ b) f) (-X)
    simp only [hMul, map_add, map_smul, add_apply, smul_apply]
  have hEntry (b : Component) : W * ‖A (R b) b‖ ≤ (C + C) * l ^ 2 := by
    rw [hSplit]
    calc
      _ ≤ W * (l ^ 2 * ‖A (P₀ b) b‖ + ‖A (G₀ b) b‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) hW
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
      _ = l ^ 2 * (W * ‖A (P₀ b) b‖) + W * ‖A (G₀ b) b‖ := by ring
      _ ≤ l ^ 2 * C + C :=
        add_le_add (mul_le_mul_of_nonneg_left (hApply (P b) (hP₀ b) b) (sq_nonneg l))
          (hApply (G a b) (hG₀ b) b)
      _ ≤ l ^ 2 * C + l ^ 2 * C :=
        add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hl₂ hC)
      _ = _ := by ring
  change W * ‖∑ b, A (R b) b‖ ≤ J * l ^ 2
  calc
    _ ≤ W * ∑ b, ‖A (R b) b‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW
    _ = ∑ b, W * ‖A (R b) b‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _ : Component, (C + C) * l ^ 2 := Finset.sum_le_sum (fun b _ => hEntry b)
    _ = (N * (C + C)) * l ^ 2 := by simp only [Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, N, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg l)

end QG.Scalar.Fields
