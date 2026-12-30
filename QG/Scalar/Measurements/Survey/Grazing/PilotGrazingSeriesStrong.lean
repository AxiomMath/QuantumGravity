import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingEnvelopeBound
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingWaveLpDerivative

/-! Strong time differentiation of the physical grazing series on a common interval. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MvPolynomial Set MeasureTheory
open scoped ContDiff InnerProductSpace SchwartzMap ENNReal

open private grazingIntegrated_series_continuous
  from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesIntegrated
open private grazingSymbol_weightedConstant grazingSymbol_weightedConstant_nonneg
  grazingSymbol_weighted_deriv from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolBound

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial (Fin 3) ℂ

theorem pilotGrazingSeries_strong {τ : Type} [Fintype τ] [DecidableEq τ]
    {l c B R : ℝ} (hl : 1 ≤ l) (hc : 0 < c) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {I : Set ℝ} (hI : IsOpen I) (hConv : Convex ℝ I)
    {k : ℕ} {m : ℕ → ℕ} {T : ℕ → ℝ} (hT : ∀ i, 0 ≤ T i)
    (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    (y p : ℝ → Space3) (Z : ℝ → Mat) (q : ℝ → ℕ → τ → Poly)
    (F : ℝ → Phase → ℂ) (G : ℝ → τ → τ → Phase → ℂ)
    (hy : ∀ t ∈ I, ‖y t‖ ≤ R)
    (h : ∀ t ∈ I, PilotGrazingSymbolBounds l c k 2 m T (F t) ∧
      (∀ a d, PilotGrazingSymbolBounds l c k 0 m T (G t a d)) ∧
      ∃ g : ℕ → τ → 𝓢(Space3, ℂ),
      (∀ i ≤ k, ∀ d, (∀ x : Space3, g i d x = pilotGrazingEval (Z t) (q t i d) (fun j => x j)) ∧
        ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i d) ≤ S j) ∧
      ∀ a z, DifferentiableAt ℝ
          (fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a z) t ∧
        (1+‖l • (z-y t)‖)^3 * ‖pilotGrazingSeriesDefect l y p Z q k (F t) (G t) g t a z‖ ≤
          (l*Real.sqrt l)*B) (a : τ) :
    let f := fun s => pilotGrazingSeries l (y s) (p s) (Z s) (q s) k a
    ∃ u v : ℝ → Lp ℂ 2 (volume : Measure Space3), ∀ t ∈ I,
      ⇑(u t) =ᵐ[volume] f t ∧ ⇑(v t) =ᵐ[volume] (fun z => deriv (fun s => f s z) t) ∧
        HasDerivAt u (v t) t := by
  intro f
  obtain ⟨K, hK, hAction⟩ := pilotGrazingEnvelopeAction_bound τ S hS k 3 hl hc m T hT
  let C := grazingSymbol_weightedConstant S 3 0
  have hC : 0 ≤ C := grazingSymbol_weightedConstant_nonneg S hS 3 0
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  let A := l * Real.sqrt l
  have hA : 0 ≤ A := mul_nonneg hl₀ (Real.sqrt_nonneg _)
  let ε : ℂ := (l⁻¹ : ℝ)
  have hε : ‖ε‖ ≤ 1 := by
    change ‖((l⁻¹ : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hl₀)]
    exact inv_le_one_of_one_le₀ hl
  let D := A * ((k : ℝ)+1) * C + (A * B + A * ((k : ℝ)+1) * K)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine pilotGrazingWave_L2_derivative hI hConv hl hD hR y hy f ?_ ?_
  · intro t
    exact grazingIntegrated_series_continuous l (y t) (p t) (Z t) (q t) k a
  · intro t ht z
    obtain ⟨hF, hG, g, hg, hDefect⟩ := h t ht
    refine ⟨(hDefect a z).1, ?_⟩
    let X := l • (z-y t)
    let w := (1+‖X‖)^3
    have hw : 0 ≤ w := by dsimp only [w]; positivity
    let P := (A : ℂ) * grazingCarrierPhase (l^2 • p t) (z-y t)
    have hP : ‖P‖ = A := by
      dsimp only [P]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA, grazingCarrierPhase,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hSum (L : ℝ) (v : ℕ → ℂ) (hv : ∀ i ≤ k, w * ‖v i‖ ≤ L) :
        w * ‖P * ∑ i ∈ Finset.range (k+1), ε^i * v i‖ ≤ A * ((k : ℝ)+1) * L := by
      have hTerm (i : ℕ) : ‖ε^i * v i‖ ≤ ‖v i‖ := by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε)
      rw [norm_mul, hP, mul_left_comm w A, mul_assoc A]
      apply mul_le_mul_of_nonneg_left _ hA
      calc
        _ ≤ w * ∑ i ∈ Finset.range (k+1), ‖ε^i * v i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
        _ = ∑ i ∈ Finset.range (k+1), w * ‖ε^i * v i‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ Finset.range (k+1), L := by
          exact Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hTerm i) hw).trans
            (hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        _ = _ := by simp
    have hRep : f t z = P * ∑ i ∈ Finset.range (k+1), ε^i * g i a X := by
      change pilotGrazingSeries l (y t) (p t) (Z t) (q t) k a z = _
      rw [pilotGrazingSeries, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a).1 X]
      change ε^i * (P * pilotGrazingEval (Z t) (q t i a) (fun j => X j)) =
        P * (ε^i * pilotGrazingEval (Z t) (q t i a) (fun j => X j))
      rw [mul_left_comm]
    have hWave : w * ‖f t z‖ ≤ A * ((k : ℝ)+1) * C := by
      rw [hRep]
      apply hSum
      intro i hi
      have hSeminorm := (hg i hi a).2
      simpa only [w, C, mul_one, norm_iteratedFDeriv_zero] using
        grazingSymbol_weighted_deriv S hS (δ := 1) zero_le_one (g i a)
          (fun j => by simpa only [mul_one] using hSeminorm j) 3 0 X
    let op := P * ∑ i ∈ Finset.range (k+1), ε^i *
      pilotGrazingEnvelopeAction l (F t) (G t) (g i) a X
    have hOp : w * ‖op‖ ≤ A * ((k : ℝ)+1) * K :=
      hSum K _ fun i hi => hAction (g i) (fun b => (hg i hi b).2) (F t) (G t) hF hG a X
    let d := pilotGrazingSeriesDefect l y p Z q k (F t) (G t) g t a z
    have hSplit : Complex.I * deriv (fun s => f s z) t = d + op := by
      change Complex.I * deriv (fun s => f s z) t =
        Complex.I * deriv (fun s => f s z) t - op + op
      rw [sub_add_cancel]
    have hDeriv : w * ‖deriv (fun s => f s z) t‖ ≤ A * B + A * ((k : ℝ)+1) * K := by
      calc
        _ = w * ‖Complex.I * deriv (fun s => f s z) t‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ = w * ‖d + op‖ := by rw [hSplit]
        _ ≤ w * (‖d‖ + ‖op‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
        _ = w * ‖d‖ + w * ‖op‖ := mul_add _ _ _
        _ ≤ _ := add_le_add (hDefect a z).2 hOp
    change w * (‖f t z‖ + ‖deriv (fun s => f s z) t‖) ≤ D
    rw [mul_add]
    exact add_le_add hWave hDeriv

end QG.Scalar.Measurements.Stations
