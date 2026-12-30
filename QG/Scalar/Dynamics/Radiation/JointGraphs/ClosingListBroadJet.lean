import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileJet

/-! Graph bounds for the linear and quadratic coefficients of the ordered pair. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Scalar.Fields
open private profile_coefficients_bound from QG.Scalar.Fields.Newton.Profiles.NewtonProfileProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- The ordered jet coefficients satisfy the same graph bound as the full normalized pair. -/
theorem broad_profile_coefficients {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {m : ℕ} {M : ℝ} (hM : 0 ≤ M) (χ ψ : ℝ → ℝ) (a b : ℝ)
    (hDer : ∀ i ≤ 12, ∀ q, ‖iteratedDeriv i χ q‖ ≤ M ∧ ‖iteratedDeriv i ψ q‖ ≤ M)
    (A R B S : Module.End ℂ (movingEnergyCore E))
    (hLeft : ∀ k ≤ m+44, movingCoreBound A k (k+2) 1 ∧ movingCoreBound R k (k+2) 1)
    (hRight : ∀ k ≤ m+44, movingCoreBound B k (k+2) 1 ∧ movingCoreBound S k (k+2) 1) :
    movingCoreBound (broadProfileFirst χ ψ a b R S) m (m+44) ((12*M)^2) ∧
      movingCoreBound (broadProfileSecond χ ψ a b A R B S) m (m+44) ((12*M)^2) := by
  have hχ (i : ℕ) (hi : i ≤ 11) : ‖iteratedDeriv i χ a‖ ≤ M := (hDer i (by omega) a).1
  have hψ (i : ℕ) (hi : i ≤ 11) : ‖iteratedDeriv i ψ b‖ ≤ M := (hDer i (by omega) b).2
  obtain ⟨hT₀, hT₁, hT₂⟩ := profile_coefficients_bound hE (m := m) (n := 11) (D := 1)
    (by omega) hM le_rfl χ a hχ A R (hLeft m (by omega)).1 (hLeft m (by omega)).2
    (hLeft (m+2) (by omega)).2
  obtain ⟨hU₀, hU₁, hU₂⟩ := profile_coefficients_bound hE (m := m+22) (n := 11) (D := 1)
    (by omega) hM le_rfl ψ b hψ B S (hRight (m+22) (by omega)).1 (hRight (m+22) (by omega)).2
    (hRight (m+24) (by omega)).2
  simp only [Complex.ofReal_one, one_pow, inv_one, one_smul] at hT₁ hT₂ hU₁ hU₂
  have hCost : 0 ≤ 2*M := by positivity
  have hFirst := movingCoreBound_add (movingCoreBound_mul hCost hT₀ hU₁)
    (movingCoreBound_mul hCost hT₁ hU₀)
  have hSecond := movingCoreBound_add
    (movingCoreBound_add (movingCoreBound_mul hCost hT₀ hU₂)
      (movingCoreBound_mul hCost hT₁ hU₁)) (movingCoreBound_mul hCost hT₂ hU₀)
  exact ⟨movingCoreBound_mono (by nlinarith only [sq_nonneg M]) hFirst,
    movingCoreBound_mono (by nlinarith only [sq_nonneg M]) hSecond⟩

end QG.Scalar.Dynamics.Radiation
