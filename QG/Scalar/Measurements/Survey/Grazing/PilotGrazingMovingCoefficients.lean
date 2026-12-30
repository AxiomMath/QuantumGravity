import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMatrixSymbol

/-! Continuity and common bounds for the moving matrix symbol coefficients. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open scoped ContDiff Matrix

set_option autoImplicit false

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Phase" => Space3 × Space3

private theorem movingJet_continuousOn {I : Set ℝ} {H : ℝ → Phase → ℂ}
    (hH : ∀ n, ContinuousOn (fun t => iteratedFDeriv ℝ n (H t) 0) I)
    {d k : ℕ} (i : ℕ) (j : PilotGrazingJets d k) :
    ContinuousOn (fun t => pilotGrazingJetD (H t) i j) I := by
  by_cases hj : j.1.val = i
  · simp only [pilotGrazingJetD, ite_eq_left hj, pilotGrazingJet]
    exact ((hH (d+(j.1.val+1))).eval_const (fun a => pilotGrazingBasis (j.2 a))).const_smul
        (((d+(j.1.val+1)).factorial:ℝ)⁻¹)
  · simpa only [pilotGrazingJetD, ite_eq_right hj] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) I)

theorem pilotGrazingMovingCoefficients {τ : Type} [Fintype τ] [DecidableEq τ]
    {I : Set ℝ} {F : ℝ → Phase → ℂ} {G : ℝ → τ → τ → Phase → ℂ} {B : ℝ → Mat}
    (hB : ∀ i j, ContinuousOn (fun t => B t i j) I)
    (hF : ∀ n, ContinuousOn (fun t => iteratedFDeriv ℝ n (F t) 0) I)
    (hG : ∀ a d n, ContinuousOn (fun t => iteratedFDeriv ℝ n (G t a d) 0) I) :
    (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (B t) a d) I) ∧
    ∀ k i : ℕ, ∀ h : PilotGrazingPair k, ∀ a d,
      ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) i h a d) I := by
  constructor
  · intro a d
    have hValue : ContinuousOn (fun t => G t a d 0) I := by
      simpa only [iteratedFDeriv_zero_apply] using
        (hG a d 0).eval_const (fun _ : Fin 0 => (0:Phase))
    have hTrace : ContinuousOn (fun t => (B t).trace) I := by
      simpa only [Matrix.trace, Matrix.diag_apply] using
        (continuousOn_finsetSum Finset.univ fun i _ => hB i i)
    by_cases had : a = d
    · simp only [pilotGrazingConstant, Matrix.of_apply, ite_eq_left had]
      exact hValue.add (hTrace.const_mul (Complex.I/2))
    · simpa only [pilotGrazingConstant, Matrix.of_apply, ite_eq_right had, add_zero] using hValue
  · intro k i h a d
    cases h with
    | inl j =>
      by_cases had : a = d
      · simpa only [pilotGrazingCoefficients, Matrix.of_apply, pilotGrazingPairD,
          Sum.elim_inl, ite_eq_left had] using movingJet_continuousOn hF i j
      · simpa only [pilotGrazingCoefficients, Matrix.of_apply, pilotGrazingPairD,
          Sum.elim_inl, ite_eq_right had] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => pilotGrazingJetD 0 i j) I)
    | inr j =>
      simpa only [pilotGrazingCoefficients, Matrix.of_apply, pilotGrazingPairD, Sum.elim_inr] using
        movingJet_continuousOn (hG a d) i j

theorem pilotGrazingMovingBounds {l c : ℝ} (hl : 1 ≤ l) {k : ℕ} {m : ℕ → ℕ}
    {T U : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) (hU : ∀ n, 0 ≤ U n)
    {F G : Phase → ℂ} (hf : ContDiff ℝ ∞ F) (hBound : ∀ n w, ‖iteratedFDeriv ℝ n F w‖ ≤ T n)
    (hg : PilotGrazingSymbolBounds l c k 0 m U G) :
    PilotGrazingSymbolBounds l c k 2 m (T+U) F ∧ PilotGrazingSymbolBounds l c k 0 m (T+U) G := by
  have hPrincipal (n : ℕ) : T n ≤ (T+U) n := le_add_of_nonneg_right (hU n)
  have hLower (n : ℕ) : U n ≤ (T+U) n := le_add_of_nonneg_left (hT n)
  refine ⟨⟨hf, fun n w _ => (hBound n w).trans (hPrincipal n), ?_⟩,
    ⟨hg.1, fun n w hw => (hg.2.1 n w hw).trans (hLower n), ?_⟩⟩
  · intro n w _
    calc
      ‖iteratedFDeriv ℝ n F w‖ ≤ T n := hBound n w
      _ ≤ (T+U) n := hPrincipal n
      _ ≤ l^(m n) * (T+U) n :=
        le_mul_of_one_le_left (add_nonneg (hT n) (hU n)) (one_le_pow₀ hl)
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (pow_nonneg (zero_le_one.trans hl) _) (add_nonneg (hT n) (hU n)))
        (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg w)))
  · intro n w hw
    exact (hg.2.2 n w hw).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hLower n) (pow_nonneg (zero_le_one.trans hl) _)) (by positivity))

end QG.Scalar.Measurements.Stations
