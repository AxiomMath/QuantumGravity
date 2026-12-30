import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchySymbol
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateActualMovingSymbolJet

noncomputable section

open QG.Boson QG.ScalarModel
open scoped ContDiff
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalActualShearSymbol
open QG.Scalar.Binding.PressureFillingWeylTraceRemainder (fillingTT_gate fillingTT_gate_smooth_compact)
open QG.Scalar.Binding.PressureFillingSemiclassical (radialGate radialGate_support)
open QG.Scalar.Binding.PressureFillingDifferentialTT (weightedGate)
open QG.Scalar.Binding (collarDerivativeSymbol)

namespace QG.Scalar.Laboratory

open private collarDerivativeGate from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarPotentialTail

set_option maxHeartbeats 900000

private def wickIncoming (s : ℝ) : Plane →L[ℝ] Space3 :=
  -s • (ContinuousLinearMap.fst ℝ Space3 Space3 + ContinuousLinearMap.snd ℝ Space3 Space3)

private theorem wickIncoming_apply (s : ℝ) (q : Plane) :
    wickIncoming s q = s • (-q.1-q.2) := by
  change (-s) • (q.1+q.2) = s • (-q.1-q.2)
  rw [neg_smul, ← smul_neg, neg_add, sub_eq_add_neg]

private theorem wickIncoming_norm_le {s : ℝ} (hs : 0 ≤ s) : ‖wickIncoming s‖ ≤ 2*s := by
  apply (wickIncoming s).opNorm_le_bound (by positivity)
  intro q
  rw [wickIncoming_apply, norm_smul, Real.norm_of_nonneg hs, sub_eq_add_neg, ← neg_add, norm_neg]
  have hq₁ : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
  have hq₂ : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
  calc
    _ ≤ s * (‖q.1‖+‖q.2‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
    _ ≤ s * (‖q‖+‖q‖) := mul_le_mul_of_nonneg_left (add_le_add hq₁ hq₂) hs
    _ = _ := by ring

/-- The original tapered incoming projection, composed with the exact
physical sum chart shared by the two free Wick legs. -/
theorem whiteWickIncomingGate_fderiv_le (u : ℝ) (hu : 0 ≤ u) (i j : Component) :
    ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧ ∀ {L s : ℝ}, 0 < L → L ≤ 1 → 0 < s →
      let G := fun q : Plane => fillingTT_gate (L/2) (2*u) (L^2/2) (s • (-q.1-q.2)) i j
      ContDiff ℝ ∞ G ∧
      (∀ q, ‖q.1+q.2‖ < (L/2)/s → G q = 0) ∧
      ∀ n q, ‖iteratedFDeriv ℝ n G q‖ ≤
        D n * (L/2)^(-9/2 : ℝ) * (2*s * ((L/2)^2)⁻¹)^n := by
  choose D hD hBound using fun n => oneDate_actualMovingSymbol_jet u 0 hu (by norm_num) [] i j n
  refine ⟨D, hD, ?_⟩
  intro L s hL hL₁ hs G
  let F := fun p : Space3 => fillingTT_gate (L/2) (2*u) (L^2/2) p i j
  have hF : ContDiff ℝ ∞ F :=
    (fillingTT_gate_smooth_compact (by positivity : 0 < L/2) (by positivity : 0 ≤ 2*u)
      (by positivity : 0 < L^2/2) i j).1
  have hEq : collarDerivativeGate (L/2) (2*u) (L^2/2) 0 [] i j = F := by
    funext p
    simp [F, collarDerivativeGate, collarDerivativeSymbol, weightedGate]
  have he : G = fun q => F (wickIncoming s q) := by
    funext q
    rw [wickIncoming_apply]
  refine ⟨he ▸ hF.comp (wickIncoming s).contDiff, ?_, ?_⟩
  · intro q hq
    have h : ‖s • (-q.1-q.2)‖ < L/2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, sub_eq_add_neg, ← neg_add, norm_neg, mul_comm]
      exact (lt_div_iff₀ hs).mp hq
    have hz : radialGate (L/2) (2*u) (L^2/2) ‖s • (-q.1-q.2)‖ = 0 := by
      by_contra hn
      exact (not_lt_of_ge h.le) (radialGate_support (by positivity : 0 ≤ 2*u)
        (by positivity : 0 < L^2/2) (norm_nonneg _) hn).1
    simp [G, fillingTT_gate, hz]
  · intro n q
    have hh := hBound n hL hL₁ n le_rfl (wickIncoming s q)
    rw [hEq] at hh
    have hAff := wick_fderiv_affine_le (wickIncoming s) 0 q n (f := F) hF.contDiffAt
    simp only [zero_add] at hAff
    rw [he]
    refine hAff.trans ((mul_le_mul hh
      (pow_le_pow_left₀ (norm_nonneg _) (wickIncoming_norm_le hs.le) _)
      (by positivity) (by positivity [hD n])).trans_eq ?_)
    rw [mul_pow (2*s) (((L/2)^2)⁻¹) n]
    ring

/-- Joint derivative bound and compact support for the original gated shear
with both screened inverse Cauchy entries. The incoming lower edge is L/(2s)
and s is the physical chart length divided by K. -/
theorem whiteWickCauchyPair_actualGate_fderiv_le (c : Constants) (cut : ShearCut)
    (a : Spins 3) (i₁ i₂ j : Component) (u : ℝ) (hu : 0 ≤ u) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {L s : ℝ}, 0 < L → L ≤ 1 → 0 < s →
        let t := (L/2)/s
        let S := 2/t
        let U := S * Real.sqrt (Real.log (2+S))
        let V := (L/2)^(-9/2 : ℝ)
        let P := max (2*U) (2*s * ((L/2)^2)⁻¹)
        let G := fun q : Plane => fillingTT_gate (L/2) (2*u) (L^2/2) (s • (-q.1-q.2)) (a 0) j
        let M := fun q : Plane =>
          whiteWickCauchyInverseEntry c.hbar i₁ (a 1) q.1 *
          whiteWickCauchyInverseEntry c.hbar i₂ (a 2) q.2 *
            (whiteWickPairSymbol c cut a q.1 q.2 * G q)
        1 ≤ U → ContDiff ℝ ∞ M ∧ HasCompactSupport M ∧
        ∀ n q, ‖iteratedFDeriv ℝ n M q‖ ≤
          C n * ((U^5 * U^5) * ((S ^ (1/2 : ℝ) * Real.log (2+S))*V)) * P^n := by
  obtain ⟨D, hD, hGate⟩ := whiteWickIncomingGate_fderiv_le u hu (a 0) j
  obtain ⟨C, hC, h⟩ := whiteWickCauchyPair_gated_fderiv_le c cut a i₁ i₂ hD
  refine ⟨C, hC, ?_⟩
  intro L s hL hL₁ hs t S U V P G M hU
  obtain ⟨hGs, hBelow, hDj⟩ := hGate hL hL₁ hs
  have hV : 0 ≤ V := Real.rpow_nonneg (by positivity) _
  exact h (div_pos (by positivity) hs) hV hU (le_max_left _ _) G hGs hBelow
    (fun n q => (hDj n q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (mul_nonneg (hD _) hV)))

end QG.Scalar.Laboratory
