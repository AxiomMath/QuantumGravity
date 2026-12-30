import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSignedCone
import QG.Scalar.Measurements.Survey.Rim.PilotGrazingSignedRay
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingConeCut
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingConeHamilton

/-! Signed canonical rays with a uniformly controlled translated Hamiltonian. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open Canonical.Stations QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Geometry.Dirichlet (StationaryEnergy)
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

open private gaussianEntry from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati

set_option autoImplicit false
set_option maxHeartbeats 300000

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

private theorem signedHamilton_isCompact_annulus (lo hi : ℝ) :
    IsCompact {u : Space3 | ‖u‖ ∈ Icc lo hi} := by
  have h : {u : Space3 | ‖u‖ ∈ Icc lo hi} =
      closedBall (0 : Space3) hi ∩ {u : Space3 | lo ≤ ‖u‖} := by
    ext u
    simp only [mem_ofPred_eq, mem_Icc, mem_inter_iff, mem_closedBall_zero_iff, and_comm]
  rw [h]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- A common signed time for the predicted rays, their translated symbol,
and the Gaussian width driven by its quadratic coefficients. -/
theorem SeedPilotAnnulus.signedHamilton (J : SeedPilotAnnulus B) (hτ : 0 < τ)
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse H (B.D θ) true C)
    {I : Band} (hI : I.B ≤ 7*b/8)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ Δ ∈ Ioc 0 J.T, ∃ R ≥ (1:ℝ), ∃ r > (0:ℝ), ∃ T : ℕ → ℝ, (∀ n, 0 ≤ T n) ∧
    ∀ θ ∈ closedBall center B.r, ∀ t₀ ∈ Ioc 0 Δ, ∀ y p : ℝ → Space3,
    ScalarModel.Stations.ray (B.D θ).g 0 t₀ y p →
    (∀ t ∈ Icc 0 t₀, ‖y t‖ ∈ Ioo J.lo J.hi ∧ 1/2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2) →
    ∃ (Y P v w : ℝ → Space3) (F : ℝ → Space3 × Space3 → ℂ)
      (A D C' Z : ℝ → Mat), EqOn Y y (Icc 0 t₀) ∧ EqOn P p (Icc 0 t₀) ∧
      ScalarModel.Stations.ray (B.D θ).g (-Δ) Δ Y P ∧ Z 0 = Complex.I • 1 ∧
      (∀ i j, ContinuousOn (fun t => D t i j) (Icc (-Δ) Δ) ∧
        ContinuousOn (fun t => C' t i j) (Icc (-Δ) Δ)) ∧
      (∀ n, ContinuousOn (fun t => iteratedFDeriv ℝ n (F t) 0) (Icc (-Δ) Δ)) ∧
      ∀ t ∈ Icc (-Δ) Δ, ‖Y t‖ ∈ Ioo (J.lo/2) (2*J.hi) ∧ ‖P t‖ ∈ Ioo (1/4:ℝ) 4 ∧
        HasDerivAt Y (v t) t ∧ HasDerivAt P (w t) t ∧
        (∀ u ∈ ball (0:Space3 × Space3) r, F t u =
          (ScalarModel.Stations.coneFrequency (B.D θ).g t (Y t+u.1) (P t+u.2) : ℂ)) ∧
        ContDiff ℝ ∞ (F t) ∧ (∀ n u, ‖iteratedFDeriv ℝ n (F t) u‖ ≤ T n) ∧
        PilotGrazingHamiltonJets (F t) (P t) (v t) (w t) (A t) (D t) (C' t) ∧
        (C' t)ᵀ = C' t ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖D t i j‖ ≤ R ∧ ‖C' t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
        (∀ i j, HasDerivAt (fun s => Z s i j) (grazingGaussianRate (A t) (D t) (C' t) (Z t) i j) t) ∧
        (∀ x : Space3, (1/2:ℝ)*‖x‖^2 ≤ grazingGaussianImag (Z t) x) := by
  obtain ⟨U, hU, hBox, hAnnulus, hSymbol, hEuler⟩ := J.signedCone hτ V hI E hLift hRadius
  let K : Set PilotRayState :=
    closedBall center B.r ×ˢ Icc (-J.T) J.T ×ˢ
      {y : Space3 | ‖y‖ ∈ Icc J.lo J.hi} ×ˢ {p : Space3 | ‖p‖ ∈ Icc (1/2:ℝ) 2}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod
      ((signedHamilton_isCompact_annulus _ _).prod (signedHamilton_isCompact_annulus _ _)))
  have hKU : K ⊆ U := by
    rintro ⟨θ, t, y, p⟩ ⟨hθ, ht, hy, hp⟩
    exact hBox θ hθ t ht y p hy hp.1 hp.2
  obtain ⟨S, hS, hKS, hSU, r, hr, cutoff, T, hT, hCut, hSmooth, hJetCont, hJetBound⟩ :=
    pilotGrazingConeCut hK hU hKU hSymbol
  obtain ⟨A, D, C', hA, hD, hC', hAs, hC's, hJets⟩ :=
    pilotGrazingConeHamilton (g := fun θ => (B.D θ).g) hU hSymbol hEuler
  have hp : ∀ a ∈ S, a.2.2.2 ≠ 0 := fun a ha =>
    norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/4).trans (hAnnulus a (hSU ha)).2.1)
  have hSpray : ContDiffOn ℝ 1 (pilotParamConeSpray (fun θ => (B.D θ).g)) S :=
    (pilotParamConeSpray_contDiffOn (g := fun θ => (B.D θ).g) hU (hSymbol.of_le (by simp))).mono hSU
  obtain ⟨δ, hδ, R, hR, hRay⟩ := pilotGrazingSignedRay hK hS hKS hp hSpray
    (hA.mono hSU) (hD.mono hSU) (hC'.mono hSU)
    (fun a ha => hAs a (hSU ha)) (fun a ha => hC's a (hSU ha))
  let Δ := min J.T δ
  have hΔ : 0 < Δ := lt_min J.posTime hδ
  have hΔJ : Δ ≤ J.T := min_le_left _ _
  have hΔδ : Δ ≤ δ := min_le_right _ _
  have hShrink : Icc (-Δ) Δ ⊆ Icc (-δ) δ := Icc_subset_Icc (neg_le_neg hΔδ) hΔδ
  refine ⟨Δ, ⟨hΔ, hΔJ⟩, R, hR, r, hr, T, hT, ?_⟩
  intro θ hθ t₀ ht₀ y p hForward hForwardAnnulus
  have hForwardK (t : ℝ) (ht : t ∈ Icc 0 t₀) : (θ, t, y t, p t) ∈ K := by
    obtain ⟨hy, hp⟩ := hForwardAnnulus t ht
    exact ⟨hθ, ⟨(neg_nonpos.mpr J.posTime.le).trans ht.1, ht.2.trans (ht₀.2.trans hΔJ)⟩,
      ⟨hy.1.le, hy.2.le⟩, hp⟩
  obtain ⟨Y, P, Z, hY, hP, hSigned, hZ₀, hWidth⟩ :=
    hRay (θ := θ) (t₀ := t₀) ⟨ht₀.1, ht₀.2.trans hΔδ⟩ y p hForward (hForwardK 0 ⟨le_rfl, ht₀.1.le⟩)
      (fun t ht => hKS (hForwardK t ht))
  let a (t : ℝ) : PilotRayState := (θ, t, Y t, P t)
  let vec (t : ℝ) := pilotConeVector (B.D θ).g t (Y t) (P t)
  have hPath (t : ℝ) (ht : t ∈ Icc (-Δ) Δ) : a t ∈ S := (hWidth t (hShrink ht)).1
  have hInU : MapsTo a (Icc (-Δ) Δ) U := fun t ht => hSU (hPath t ht)
  have hYcont : ContinuousOn Y (Icc (-Δ) Δ) :=
    fun t ht => (hSigned t (hShrink ht)).2.1.continuousAt.continuousWithinAt
  have hPcont : ContinuousOn P (Icc (-Δ) Δ) :=
    fun t ht => (hSigned t (hShrink ht)).2.2.continuousAt.continuousWithinAt
  have hPathCont : ContinuousOn a (Icc (-Δ) Δ) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk (hYcont.prodMk hPcont))
  refine ⟨Y, P, fun t => (vec t).1, fun t => (vec t).2, fun t => cutoff (a t),
    A ∘ a, D ∘ a, C' ∘ a, Z, hY, hP, fun t ht => hSigned t (hShrink ht), hZ₀, ?_, ?_, ?_⟩
  · intro i j
    exact ⟨(gaussianEntry i j).continuous.comp_continuousOn (hD.continuousOn.comp hPathCont hInU),
      (gaussianEntry i j).continuous.comp_continuousOn (hC'.continuousOn.comp hPathCont hInU)⟩
  · intro n
    exact (hJetCont n).comp_continuousOn hPathCont
  · intro t ht
    obtain ⟨hIn, hSym, hBounds, hRiccati, hImag⟩ := hWidth t (hShrink ht)
    have hAt := hSU hIn
    have hLocal (u : Space3 × Space3) (hu : u ∈ ball (0:Space3 × Space3) r) :
        cutoff (a t) u = (ScalarModel.Stations.coneFrequency (B.D θ).g t (Y t+u.1) (P t+u.2) : ℂ) :=
      hCut (a t) hIn u hu
    have hGerm : cutoff (a t) =ᶠ[𝓝 (0:Space3 × Space3)] (fun u =>
        (ScalarModel.Stations.coneFrequency (B.D θ).g t (Y t+u.1) (P t+u.2) : ℂ)) := by
      filter_upwards [ball_mem_nhds (0 : Space3 × Space3) hr] with u hu
      exact hLocal u hu
    exact ⟨(hAnnulus (a t) hAt).1, (hAnnulus (a t) hAt).2, (hSigned t (hShrink ht)).2.1,
      (hSigned t (hShrink ht)).2.2, hLocal, hSmooth (a t), hJetBound (a t),
      hJets (a t) hAt (cutoff (a t)) hGerm, hC's (a t) hAt, hSym, hBounds, hRiccati, hImag⟩

end QG.Scalar.Measurements.Stations
