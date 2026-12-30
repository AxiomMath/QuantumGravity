import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSignedHamilton
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMovingCoefficients

/-! The signed Hamiltonian and its moving matrix coefficients on each shorter interval. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric QG.ScalarModel QG.ScalarModel.Null
open Canonical.Stations QG.Scalar.Laboratory
open Geometry.Dirichlet (StationaryEnergy)
open scoped ContDiff Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option maxHeartbeats 300000

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- Restrict the signed Hamiltonian to a chosen interval and combine its
symbol estimates with the lower matrix symbol along the same ray. -/
theorem SeedPilotAnnulus.movingHamilton (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ Δ₀ ∈ Ioc 0 (min J.T τ), ∃ R ≥ (1:ℝ), ∃ r > (0:ℝ), ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧
    ∀ Δ ∈ Ioc 0 Δ₀, ∀ θ ∈ closedBall center B.r, ∀ t₀ ∈ Ioc 0 Δ, ∀ y p : ℝ → Space3,
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∃ (Y P v w : ℝ → Space3) (F : ℝ → Space3 × Space3 → ℂ)
      (A D C' Z : ℝ → Mat), EqOn Y y (Icc 0 t₀) ∧ EqOn P p (Icc 0 t₀) ∧
      ScalarModel.Stations.ray (B.D θ).g (-Δ) Δ Y P ∧
      (∀ t ∈ Icc (-Δ) Δ, ‖Y t‖ ∈ Ioo (J.lo/2) (2*J.hi) ∧ ‖P t‖ ∈ Ioo (1/4:ℝ) 4 ∧
        ∀ u ∈ ball (0:Space3 × Space3) r, F t u =
          (ScalarModel.Stations.coneFrequency (B.D θ).g t (Y t+u.1) (P t+u.2) : ℂ)) ∧
      Z 0 = Complex.I • 1 ∧
      (∀ i j, ContinuousOn (fun t => D t i j) (Icc (-Δ) Δ) ∧
        ContinuousOn (fun t => C' t i j) (Icc (-Δ) Δ)) ∧
      ∀ {l c' : ℝ}, 1 ≤ l → ∀ (k : ℕ) (m : ℕ → ℕ) (U : ℕ → ℝ), (∀ n, 0 ≤ U n) →
      ∀ (G : ℝ → Component → Component → Space3 × Space3 → ℂ),
      (∀ a d n, ContinuousOn (fun t => iteratedFDeriv ℝ n (G t a d) 0) (Icc (-Δ) Δ)) →
      (∀ t ∈ Icc (-Δ) Δ, ∀ a d, PilotGrazingSymbolBounds l c' k 0 m U (G t a d)) →
      (∀ a d, ContinuousOn (fun t => pilotGrazingConstant (G t) (D t) a d) (Icc (-Δ) Δ)) ∧
      (∀ i < k, ∀ h : PilotGrazingPair k, ∀ a d,
        ContinuousOn (fun t => pilotGrazingCoefficients (F t) (G t) i h a d) (Icc (-Δ) Δ)) ∧
      (∀ t ∈ Icc (-Δ) Δ, HasDerivAt Y (v t) t ∧ HasDerivAt P (w t) t ∧
        PilotGrazingSymbolBounds l c' k 2 m (T+U) (F t) ∧
        (∀ a d, PilotGrazingSymbolBounds l c' k 0 m (T+U) (G t a d)) ∧
        PilotGrazingHamiltonJets (F t) (P t) (v t) (w t) (A t) (D t) (C' t) ∧
        (C' t)ᵀ = C' t ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖D t i j‖ ≤ R ∧ ‖C' t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
        (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (D t) (C' t) (Z t) i j) t) ∧
        (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x)) := by
  obtain ⟨δ, hδ, R, hR, r, hr, T, hT, hHamilton⟩ := J.signedHamilton hτ V hI E hLift hRadius
  let Δ₀ := min δ τ
  have hΔ₀ : Δ₀ ∈ Ioc 0 (min J.T τ) :=
    ⟨lt_min hδ.1 hτ, le_min ((min_le_left _ _).trans hδ.2) (min_le_right _ _)⟩
  refine ⟨Δ₀, hΔ₀, R, hR, r, hr, T, hT, ?_⟩
  intro Δ hΔ θ hθ t₀ ht₀ y p hForward hAnnulus
  have hΔδ : Δ ≤ δ := hΔ.2.trans (min_le_left _ _)
  have hDates : Icc (-Δ) Δ ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_le_neg hΔδ) hΔδ
  obtain ⟨Y, P, v, w, F, A, D, C', Z, hY, hP, hRay, hZ₀, hMatrices, hF, hAt⟩ :=
    hHamilton θ hθ t₀ ⟨ht₀.1, ht₀.2.trans hΔδ⟩ y p hForward hAnnulus
  have hMatrixCont (i j : Fin 3) :
      ContinuousOn (fun t => D t i j) (Icc (-Δ) Δ) ∧
      ContinuousOn (fun t => C' t i j) (Icc (-Δ) Δ) :=
    ⟨(hMatrices i j).1.mono hDates, (hMatrices i j).2.mono hDates⟩
  refine ⟨Y, P, v, w, F, A, D, C', Z, hY, hP, fun t ht => hRay t (hDates ht),
    ?_, hZ₀, hMatrixCont, ?_⟩
  · intro t ht
    obtain ⟨hYt, hPt, _, _, hSymbol, _⟩ := hAt t (hDates ht)
    exact ⟨hYt, hPt, hSymbol⟩
  · intro l c' hl k m U hU G hG hGBounds
    obtain ⟨hConstant, hCoefficients⟩ := pilotGrazingMovingCoefficients
      (fun i j => (hMatrixCont i j).1) (fun n => (hF n).mono hDates) hG
    refine ⟨hConstant, fun i _ h a d => hCoefficients k i h a d, ?_⟩
    intro t ht
    obtain ⟨_, _, hYv, hPw, _, hSmooth, hFBound, hJets, hC's, hZs, hEntry, hRiccati, hImag⟩ :=
      hAt t (hDates ht)
    have hBounds (a d : Component) :=
      pilotGrazingMovingBounds hl hT hU hSmooth hFBound (hGBounds t ht a d)
    exact ⟨hYv, hPw, (hBounds sc sc).1, fun a d => (hBounds a d).2,
      hJets, hC's, hZs, hEntry, hRiccati, hImag⟩

end QG.Scalar.Measurements.Stations
