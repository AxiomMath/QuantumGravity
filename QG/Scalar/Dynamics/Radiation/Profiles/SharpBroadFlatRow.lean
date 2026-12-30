import QG.Scalar.Dynamics.Radiation.Profiles.BroadLowGraph
import QG.Scalar.Dynamics.Radiation.Profiles.BroadTaylorRow
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftPlateau

/-! For small weighted centres the occupation factors have constant jets. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields QG.Spectral Scattering

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- On either occupation plateau the Taylor row retains exactly its contractions. -/
theorem broad_taylor_of_bound {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) {K : ℝ} (hK : 0 < K) :
    ∃ ε > (0 : ℝ), ∀ {l : ℝ} (hl : 1 ≤ l) (i : ℕ) (B : ℝ) {f : Amp} (hf : Amplitude f),
      ∀ {d : ℝ}, (∀ t, 0 ≤ newtonProfileCentre c l B t f ∧
        newtonProfileCentre c l B t f ≤ K*d^2) →
      d^2 * Real.sqrt (1 + w.J i) ≤ ε →
      ∀ {T}, BroadTaylorRow C w i δ a B hl hf T → BroadLowRow C w i hl hf T := by
  obtain ⟨ε, hε, plateau⟩ := broad_plateau_of_bound w hδ ha hK
  refine ⟨ε, hε, ?_⟩
  intro l hl i B f hf d hBound hn T hT
  obtain ⟨hχ, hψ⟩ := plateau l B i hBound hn
  obtain ⟨G, Q, hG, P, V, hRow⟩ := hT
  refine ⟨G, Q, hG, ?_⟩
  simp only [broadTaylor, broadProfileFirst, broadProfileSecond, newtonProfileLinearCoefficient,
    newtonProfileQuadraticCoefficient, newtonCubicFirst, newtonCubicSecond,
    hχ.eq_of_nhds, hψ.eq_of_nhds, hχ.deriv_eq, hψ.deriv_eq,
    hχ.iteratedDeriv_eq 2, hψ.iteratedDeriv_eq 2] at hRow
  simpa [iteratedDeriv_const] using hRow

open private broad_profile_weighted_square from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftPlateau

/-- On the small weighted plateau the Taylor row retains exactly its contractions. -/
theorem broad_soft_taylor {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ ε > (0 : ℝ), ∀ {l : ℝ} (hl : 1 ≤ l) (i : ℕ) (B : ℝ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (labelWeight 2) f) →
      normAmp (weightAmp (labelWeight 2) f)^2 * Real.sqrt (1 + w.J i) ≤ ε →
      ∀ {T}, BroadTaylorRow C w i δ a B hl hf T → BroadLowRow C w i hl hf T := by
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  obtain ⟨ε,hε,hRow⟩ := broad_taylor_of_bound C w hδ ha (sq_pos_of_pos hLength)
  exact ⟨ε,hε,fun {l} hl i B {f} hf hw hn =>
    hRow hl i B hf (fun t => broad_profile_weighted_square c l B t hf hw) hn⟩

end QG.Scalar.Dynamics.Radiation
