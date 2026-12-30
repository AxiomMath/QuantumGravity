import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantizedSymbol
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingWord

noncomputable section

namespace QG.Scalar.Fields

open MeasureTheory ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped Matrix SchwartzMap ContDiff

set_option autoImplicit false

open private grazingTemperateSymbols grazingWordSymbol grazingWordSymbol_apply
  grazingQuantization grazingQuantization_word
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingQuantized

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Width" => Matrix Axis Axis ℂ
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Phase" => Space3 × Space3

theorem flight_frame_time_taylor {Z : Width} (hZ : Zᵀ = Z) {P : Poly}
    {g : Env} (hg : ∀ X : Space3, g X = pilotGrazingEval Z P (fun i => X i))
    (k j : ℕ) {T : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {F : Phase → ℂ},
      PilotGrazingSymbolBounds l 1 k 0 0 T F → ∀ X : Space3,
        let H := fun z : Space3 => F (l⁻¹ • (X,z))
        let h := faceFlatComplexFourier
          (SchwartzMap.smulLeftCLM ℂ H (faceFlatComplexFourier g)) (-X)
        let z := fun j => X j
        let tail := ∑ i ∈ Finset.range k, ∑ v : Fin (i+1) → PilotGrazingCoordinate,
          (((l⁻¹:ℝ):ℂ)^(i+1) * pilotGrazingJet F (i+1) v) *
            pilotGrazingEval Z (pilotGrazingWord Z (pilotGrazingXWord v) (pilotGrazingPWord v) P) z
        (1+‖X‖)^j * ‖h - (F 0 * g X + tail)‖ ≤ C * (l⁻¹)^(k+1) := by
  let S (q : ℕ × ℕ) := schwartzSeminormFamily ℝ Space3 ℂ q g
  have hS (q : ℕ × ℕ) : 0 ≤ S q := apply_nonneg _ _
  obtain ⟨C, hC, hBound⟩ :=
    pilotGrazingScaledSymbol_bound S hS 0 k j (Nat.zero_le _) (by norm_num : 0 < (1 : ℝ)) 0 T hT
  refine ⟨C, hC, ?_⟩
  intro l hl F hF X H h z tail
  let G := pilotGrazingScaledSymbol l 0 F
  let R (ξ : Space3) := G (X, ξ) - pilotGrazingTaylor G k (X, ξ)
  have hResidual : R.HasTemperateGrowth ∧
      (1 + ‖X‖)^j * ‖faceFlatComplexFourier
        (SchwartzMap.smulLeftCLM ℂ R (faceFlatComplexFourier g)) (-X)‖ ≤ C * (l⁻¹)^(k+1) := by
    simpa only [Nat.zero_add] using hBound hl g (fun _ => le_rfl) F hF.1 hF.2.1 hF.2.2 X
  let U : grazingTemperateSymbols :=
    F 0 • grazingWordSymbol [] +
      ∑ i ∈ Finset.range k, ∑ v : Fin (i+1) → PilotGrazingCoordinate,
        (((l⁻¹ : ℝ) : ℂ)^(i+1) * pilotGrazingJet F (i+1) v *
          ((pilotGrazingXWord v).map (fun a => (X a : ℂ))).prod) •
            grazingWordSymbol (pilotGrazingPWord v)
  have hTaylor : (U : Space3 → ℂ) = fun ξ => pilotGrazingTaylor G k (X, ξ) := by
    funext ξ
    unfold pilotGrazingTaylor
    rw [show k + 1 = 1 + k by omega, Finset.sum_range_add]
    simp only [U, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, Pi.add_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, grazingWordSymbol_apply, List.map_nil,
      List.prod_nil, mul_one, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul, iteratedFDeriv_zero_apply, G, pilotGrazingScaledSymbol, pow_zero, smul_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 1 + i = i + 1 by omega]
    have hWord := pilotGrazingScaledSymbol_word hl 0 (i+1) F hF.1 X ξ
    dsimp only at hWord
    rw [Nat.zero_add] at hWord
    rw [hWord, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  let E : grazingTemperateSymbols := ⟨R, hResidual.1⟩
  have hSymbol : H = ((U + E : grazingTemperateSymbols) : Space3 → ℂ) := by
    funext ξ
    rw [Submodule.coe_add, Pi.add_apply, hTaylor]
    change F (l⁻¹ • (X, ξ)) = pilotGrazingTaylor G k (X, ξ) +
      (G (X, ξ) - pilotGrazingTaylor G k (X, ξ))
    rw [add_comm, sub_add_cancel]
    simp only [G, pilotGrazingScaledSymbol, pow_zero, one_smul]
  have hAction : grazingQuantization g X U = F 0 * g X + tail := by
    dsimp only [U, tail, z]
    simp only [map_add, map_smul, map_sum, grazingQuantization_word g (pilotGrazingEval Z P) hg X,
      List.foldr_nil, smul_eq_mul, ← hg X, pilotGrazingWord_eval Z hZ, mul_assoc]
  have hSplit : h = grazingQuantization g X U + grazingQuantization g X E := by
    dsimp only [h]
    rw [hSymbol]
    exact map_add (grazingQuantization g X) U E
  rw [hSplit, hAction, add_sub_cancel_left]
  exact hResidual.2

end QG.Scalar.Fields
