import QG.Scalar.Geometry.MassVariation.MassRayCompactAffineRates
import QG.Scalar.Geometry.MassVariation.MassRayCompactAffineValueJets
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactCriterion

/-! A common residual and stationary graph with no remaining derivative-supplier premise. -/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped ContDiff NNReal ENNReal InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open private phaseSixAuxiliary_zero phaseSixSchwartzAuxiliary_zero weakVariation_phaseSix_congr
  nativeAuxiliaryIncrement_zero_phaseSix from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual

@[reducible] private local instance uniformResidualWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance uniformResidualWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- On one open completed ball the family of exact strong residuals has
uniform operator bounds for all parameter derivatives through order `n`.
The weak tests retain the original spatial Lebesgue pairing. -/
theorem continuationCentre_phaseSixUniformResidual_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ F : K → StrongPhaseSixParameter → StrongAux,
      UniformFrechetBounds n (ball 0 r) F ∧
      ∀ t : K, PhaseSixResidualOn (A.y t) (A.a t) n r (F t) := by
  classical
  obtain ⟨R,hR⟩ := continuation_centre_value_margin_on_compact A hK
  let hA (t : K) := continuation_centre_value_spatialJetMemLp A t
  obtain ⟨r,hr,m,M,hm,hM,hdet⟩ := phaseSixCompletedValue_det_range_family
    (ι := K) hA zero_lt_one (fun t => hR t t.2)
  let U := ball (0 : StrongPhaseSixParameter) r
  let Realizable (t : K) (z : StrongPhaseSixParameter) :=
    ∃ Y : Amp, SmoothEnergy Y ∧ coordinates 6 (A.y t) + z.1 = coordinates 6 Y
  let S (t : K) := {z ∈ U | PhaseSixSchwartzAuxiliary z ∧ Realizable t z}
  let Y (t : K) (z : StrongPhaseSixParameter) :=
    if z = 0 then A.y t else if h : Realizable t z then h.choose else A.y t
  have hy (t : K) : SmoothEnergy (A.y t) := (A.lift t).2.1
  have hY (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ S t) :
      SmoothEnergy (Y t z) ∧ coordinates 6 (A.y t) + z.1 = coordinates 6 (Y t z) := by
    by_cases h : z = 0
    · subst z
      simpa only [Y, ite_eq_left rfl, Prod.fst_zero, add_zero] using
        (show SmoothEnergy (A.y t) ∧ coordinates 6 (A.y t) = coordinates 6 (A.y t) from ⟨hy t,rfl⟩)
    · have hz' : Realizable t z := hz.2.2
      simpa only [Y, ite_eq_right h, dite_eq_left hz'] using hz'.choose_spec
  have hb (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ S t) : PhaseSixSchwartzAuxiliary z := hz.2.1
  have hphysdet (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ S t) (x : Space3) :
      m ≤ (baseDensityValues units (Y t z) (phaseSixAuxiliary (A.a t) z) x).metric.det ∧
        (baseDensityValues units (Y t z) (phaseSixAuxiliary (A.a t) z) x).metric.det ≤ M := by
    have h := hdet t z hz.1 x
    dsimp only at h
    rw [phaseSixCompletedValue_eq (hy t) (hY t z hz).1 (hA t) (hY t z hz).2 x] at h
    exact h
  obtain ⟨hV,hTop,h₆⟩ := continuation_phaseSixValue_uniform A hK
    (fun t z hz => (hY t z hz).1) (fun t z hz => (hY t z hz).2) hb n r
  obtain ⟨hRates,hRateMem⟩ := continuation_phaseSixRate_uniform A hK
    (fun t z hz => (hY t z hz).1) (fun t z hz => (hY t z hz).2) hb n r
  let _ : Fact (UniqueDiffOn ℝ U) := ⟨isOpen_ball.uniqueDiffOn⟩
  obtain ⟨F,hF,hpair,hzero⟩ := uniformCanonicalStrongResidual_of_value_coordinates
    units Y (fun t => phaseSixAuxiliary (A.a t)) hm hM hphysdet hV hTop h₆ hRates
    (fun t z hz i => (hRateMem t z hz i).1) (fun t z hz i => (hRateMem t z hz i).2)
  refine ⟨r,hr,F,hF,fun t => ?_⟩
  obtain ⟨_, _, _, _, _, hstat, _⟩ := A.lift t
  have hz₀ : (0 : StrongPhaseSixParameter) ∈ S t :=
    ⟨mem_ball_self hr, phaseSixSchwartzAuxiliary_zero, A.y t, hy t, by rw [Prod.fst_zero, add_zero]⟩
  have hF₀ : F t 0 = 0 := hzero t 0 hz₀
    (by simpa only [Y, ite_eq_left rfl, phaseSixAuxiliary_zero] using hstat) (hY t 0 hz₀).1
  have pair_all (z : StrongPhaseSixParameter) (hz : z ∈ U) (W : Amp) (hW : SmoothEnergy W)
      (he : coordinates 6 (A.y t) + z.1 = coordinates 6 W) (v : TestAux) (hv : compactAux v) :
      ⟪strongAuxiliaryForget (F t z), includeWeakAux v⟫_ℝ =
        weakVariation units W (phaseSixAuxiliary (A.a t) z) (testAux v) := by
    let σ (p : StrongRayParameter) : StrongPhaseSixParameter := (z.1,p.2)
    let D := σ ⁻¹' U
    have hcσ : Continuous σ := continuous_const.prodMk continuous_snd
    have hD : IsOpen D := isOpen_ball.preimage hcσ
    have hdet' (p : StrongRayParameter) (hp : p ∈ D) (x : Space3) :
        m ≤ (baseDensityValues units (W + p.1 • (0 : Amp))
          (strongRayAuxiliary (A.a t) p) x).metric.det ∧
        (baseDensityValues units (W + p.1 • (0 : Amp))
          (strongRayAuxiliary (A.a t) p) x).metric.det ≤ M := by
      have h := hdet t (σ p) hp x
      dsimp only at h
      rw [phaseSixCompletedValue_eq (hy t) hW (hA t) (show coordinates 6 (A.y t) + (σ p).1 =
        coordinates 6 W from he) x] at h
      rw [smul_zero, add_zero]
      exact h
    have hWc : Continuous (fun x => (baseDensityValues units W (A.a t) x).coords) := by
      have h := (phaseSixCompletedValue (hA t) (z.1,0)).continuous
      refine h.congr fun x => ?_
      rw [phaseSixCompletedValue_eq (hy t) hW (hA t) (z := (z.1,0)) he x,
        phaseSixAuxiliary, nativeAuxiliaryIncrement_zero_phaseSix, add_zero]
    have hc := weakVariation_continuousOn_strongRay hW x_zero (A.a t)
      (fun q => (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 2) hWc hm hM hdet' v hv
    have hPair := strongResidual_pairing_extend hD (F t ∘ σ)
      ((hF.smooth t).continuousOn.comp hcσ.continuousOn (fun _ hp => hp)) _ hc v
      (fun p hp hpS => by
        have hs' : σ p ∈ S t := ⟨hp,hpS,W,hW,he⟩
        have hh := (hpair t (σ p) hs' v hv).trans
          (weakVariation_phaseSix_congr (hY t (σ p) hs').1 hW ((hY t (σ p) hs').2.symm.trans he) _ _)
        simpa only [Function.comp_apply, smul_zero, add_zero, phaseSixAuxiliary,
          strongRayAuxiliary, σ, Prod.snd] using hh)
      (0,z.2) (show (0,z.2) ∈ D from hz)
    simpa only [Function.comp_apply, Prod.fst, Prod.snd, zero_smul, add_zero,
      phaseSixAuxiliary, strongRayAuxiliary, σ, Prod.mk.eta] using hPair
  exact ⟨hF.smooth t,hF₀,pair_all, fun z hz W hW he =>
    strongResidual_zero_iff_weakVariation (F t z) (pair_all z hz W hW he)⟩

/-- The compact-date stationary graph of the actual order-six ADM
residual on the physical continuation. -/
theorem continuationCentre_phaseSixStationaryGraph_uniform_lipschitz
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ε ≤ ρ ∧
      ∃ Lg : ℝ≥0, ∀ t : K, ∃ Z : Phase → StrongAux, Z 0 = 0 ∧
        ContDiffOn ℝ n Z (ball 0 ε) ∧ LipschitzOnWith Lg Z (ball 0 ε) ∧
        (∀ x ∈ ball (0 : Phase) ε, Z x ∈ closedBall (0 : StrongAux) ρ) ∧
        ∀ x ∈ ball (0 : Phase) ε, ∀ u ∈ closedBall (0 : StrongAux) ρ,
          ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + x = coordinates 6 Y →
            (Z x = u ↔ ∀ v, QG.ScalarModel.variation v →
              weakVariation units Y (phaseSixAuxiliary (A.a t) (x,u)) v = 0) := by
  obtain ⟨r,hr,F,hF,hphys⟩ := continuationCentre_phaseSixUniformResidual_on_compact A hK (max n 2)
  obtain ⟨B,hB,h⟩ := hF.bounds
  have hfirst (t : K) : ‖fderiv ℝ (F t) 0‖ ≤ B := by
    have H := h t 0 (mem_ball_self hr) 1 (by omega)
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball (mem_ball_self hr),norm_iteratedFDeriv_one] at H
    exact H
  have hsecond (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ ball 0 r) :
      ‖iteratedFDeriv ℝ 2 (F t) z‖ ≤ B := by
    have H := h t z hz 2 (le_max_right n 2)
    rwa [iteratedFDerivWithin_of_isOpen _ isOpen_ball hz] at H
  obtain ⟨ε,hε,ρ,hρ,hερ,_,Lg,hZ⟩ := continuationCentre_phaseSixStationaryGraph_of_derivative_bounds_lipschitz
    A hK n hr F hphys hB hfirst hsecond
  exact ⟨ε,hε,ρ,hρ,hερ,Lg,hZ⟩

/-- The compact-date graph in its centre regularity form. -/
theorem continuationCentre_phaseSixStationaryGraph_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ε ≤ ρ ∧
      ∀ t : K, ∃ Z : Phase → StrongAux, Z 0 = 0 ∧ ContDiffAt ℝ n Z 0 ∧
        (∀ x ∈ ball (0 : Phase) ε, Z x ∈ closedBall (0 : StrongAux) ρ) ∧
        ∀ x ∈ ball (0 : Phase) ε, ∀ u ∈ closedBall (0 : StrongAux) ρ,
          ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + x = coordinates 6 Y →
            (Z x = u ↔ ∀ v, QG.ScalarModel.variation v →
              weakVariation units Y (phaseSixAuxiliary (A.a t) (x,u)) v = 0) := by
  obtain ⟨ε,hε,ρ,hρ,hερ,_,hZ⟩ :=
    continuationCentre_phaseSixStationaryGraph_uniform_lipschitz A hK n
  refine ⟨ε,hε,ρ,hρ,hερ,fun t => ?_⟩
  obtain ⟨Z,hZ₀,hSmooth,_,hball,hunique⟩ := hZ t
  exact ⟨Z,hZ₀,hSmooth.contDiffAt (ball_mem_nhds _ hε),hball,hunique⟩

end QG.Scalar.Geometry.Dirichlet
