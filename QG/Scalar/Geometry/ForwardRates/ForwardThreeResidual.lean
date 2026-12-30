import QG.Scalar.Geometry.ForwardRates.ForwardThreePairing
import QG.Scalar.Geometry.ForwardRates.ForwardThreeDeterminant
import QG.Scalar.Geometry.ForwardRates.ForwardThreeUniformRate
import QG.Scalar.Geometry.ForwardRates.ForwardThreeUniformValue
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

open private phaseThreeAuxiliary_zero phaseThreeSchwartzAuxiliary_zero weakVariation_phaseThree_congr
  threeAuxiliaryIncrement_zero_phaseThree from QG.Scalar.Geometry.ForwardRates.ForwardThreeDeterminant

@[reducible] private local instance uniformResidualWeakNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance uniformResidualWeakInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 3)

/-- On one open completed ball the family of exact strong residuals has
uniform operator bounds for all parameter derivatives through order `n`.
The weak tests retain the original spatial Lebesgue pairing. -/
theorem continuationCentre_phaseThreeUniformResidual_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ r > (0 : ℝ), ∃ F : K → StrongPhaseThreeParameter → StrongAux,
      UniformFrechetBounds n (ball 0 r) F ∧
      ∀ t : K, ForwardLowerResidualOn 0 (A.y t) (A.a t) n r (F t) := by
  classical
  obtain ⟨R,hR⟩ := continuation_centre_value_margin_on_compact A hK
  let hA (t : K) := continuation_centre_value_spatialJetMemLp A t
  obtain ⟨r,hr,m,M,hm,hM,hdet⟩ := phaseThreeCompletedValue_det_range_family
    (ι := K) hA zero_lt_one (fun t => hR t t.2)
  let U := ball (0 : StrongPhaseThreeParameter) r
  let Realizable (t : K) (z : StrongPhaseThreeParameter) :=
    ∃ Y : Amp, SmoothEnergy Y ∧ coordinates 3 (A.y t) + z.1 = coordinates 3 Y
  let S (t : K) := {z ∈ U | PhaseThreeSchwartzAuxiliary z ∧ Realizable t z}
  let Y (t : K) (z : StrongPhaseThreeParameter) :=
    if z = 0 then A.y t else if h : Realizable t z then h.choose else A.y t
  have hy (t : K) : SmoothEnergy (A.y t) := (A.lift t).2.1
  have hY (t : K) (z : StrongPhaseThreeParameter) (hz : z ∈ S t) :
      SmoothEnergy (Y t z) ∧ coordinates 3 (A.y t) + z.1 = coordinates 3 (Y t z) := by
    by_cases h : z = 0
    · subst z
      simpa only [Y, ite_eq_left rfl, Prod.fst_zero, add_zero] using
        (show SmoothEnergy (A.y t) ∧ coordinates 3 (A.y t) = coordinates 3 (A.y t) from ⟨hy t,rfl⟩)
    · have hz' : Realizable t z := hz.2.2
      simpa only [Y, ite_eq_right h, dite_eq_left hz'] using hz'.choose_spec
  have hb (t : K) (z : StrongPhaseThreeParameter) (hz : z ∈ S t) : PhaseThreeSchwartzAuxiliary z := hz.2.1
  have hphysdet (t : K) (z : StrongPhaseThreeParameter) (hz : z ∈ S t) (x : Space3) :
      m ≤ (baseDensityValues units (Y t z) (phaseThreeAuxiliary (A.a t) z) x).metric.det ∧
        (baseDensityValues units (Y t z) (phaseThreeAuxiliary (A.a t) z) x).metric.det ≤ M := by
    have h := hdet t z hz.1 x
    dsimp only at h
    rw [phaseThreeCompletedValue_eq (hy t) (hY t z hz).1 (hA t) (hY t z hz).2 x] at h
    exact h
  obtain ⟨hV,hTop,h₆⟩ := continuation_phaseThreeValue_uniform A hK
    (fun t z hz => (hY t z hz).1) (fun t z hz => (hY t z hz).2) hb n r
  obtain ⟨hRates,hRateMem⟩ := continuation_phaseThreeRate_uniform A hK
    (fun t z hz => (hY t z hz).1) (fun t z hz => (hY t z hz).2) hb n r
  let _ : Fact (UniqueDiffOn ℝ U) := ⟨isOpen_ball.uniqueDiffOn⟩
  obtain ⟨F,hF,hpair,hzero⟩ := threeUniformCanonicalResidual_of_value_coordinates
    units Y (fun t => phaseThreeAuxiliary (A.a t)) hm hM hphysdet hV hTop h₆ hRates
    (fun t z hz i => (hRateMem t z hz i).1) (fun t z hz i => (hRateMem t z hz i).2)
  refine ⟨r,hr,F,hF,fun t => ?_⟩
  obtain ⟨_, _, _, _, _, hstat, _⟩ := A.lift t
  have hz₀ : (0 : StrongPhaseThreeParameter) ∈ S t :=
    ⟨mem_ball_self hr, phaseThreeSchwartzAuxiliary_zero, A.y t, hy t, by rw [Prod.fst_zero, add_zero]⟩
  have hF₀ : F t 0 = 0 := hzero t 0 hz₀
    (by simpa only [Y, ite_eq_left rfl, phaseThreeAuxiliary_zero] using hstat) (hY t 0 hz₀).1
  have pair_all (z : StrongPhaseThreeParameter) (hz : z ∈ U) (W : Amp) (hW : SmoothEnergy W)
      (he : coordinates 3 (A.y t) + z.1 = coordinates 3 W) (v : TestAux) (hv : compactAux v) :
      ⟪forwardStrongForget (F t z), includeWeakAux v⟫_ℝ =
        weakVariation units W (phaseThreeAuxiliary (A.a t) z) (testAux v) := by
    let σ (p : ThreeRayParameter) : StrongPhaseThreeParameter := (z.1,p.2)
    let D := σ ⁻¹' U
    have hcσ : Continuous σ := continuous_const.prodMk continuous_snd
    have hD : IsOpen D := isOpen_ball.preimage hcσ
    have hdet' (p : ThreeRayParameter) (hp : p ∈ D) (x : Space3) :
        m ≤ (baseDensityValues units (W + p.1 • (0 : Amp))
          (threeRayAuxiliary (A.a t) p) x).metric.det ∧
        (baseDensityValues units (W + p.1 • (0 : Amp))
          (threeRayAuxiliary (A.a t) p) x).metric.det ≤ M := by
      have h := hdet t (σ p) hp x
      dsimp only at h
      rw [phaseThreeCompletedValue_eq (hy t) hW (hA t) (show coordinates 3 (A.y t) + (σ p).1 =
        coordinates 3 W from he) x] at h
      rw [smul_zero, add_zero]
      exact h
    have hWc : Continuous (fun x => (baseDensityValues units W (A.a t) x).coords) := by
      have h := (phaseThreeCompletedValue (hA t) (z.1,0)).continuous
      refine h.congr fun x => ?_
      rw [phaseThreeCompletedValue_eq (hy t) hW (hA t) (z := (z.1,0)) he x,
        phaseThreeAuxiliary, threeAuxiliaryIncrement_zero_phaseThree, add_zero]
    have hc := weakVariation_continuousOn_threeRay hW x_zero (A.a t)
      (fun q => (hstat.regular _ (auxiliarySlot_mem (A.a t) q)).1 2) hWc hm hM hdet' v hv
    have hPair := threeResidual_pairing_extend hD (F t ∘ σ)
      ((hF.smooth t).continuousOn.comp hcσ.continuousOn (fun _ hp => hp)) _ hc v
      (fun p hp hpS => by
        have hs' : σ p ∈ S t := ⟨hp,hpS,W,hW,he⟩
        have hh := (hpair t (σ p) hs' v hv).trans
          (weakVariation_phaseThree_congr (hY t (σ p) hs').1 hW ((hY t (σ p) hs').2.symm.trans he) _ _)
        simpa only [Function.comp_apply, smul_zero, add_zero, phaseThreeAuxiliary,
          threeRayAuxiliary, σ, Prod.snd] using hh)
      (0,z.2) (show (0,z.2) ∈ D from hz)
    simpa only [Function.comp_apply, Prod.fst, Prod.snd, zero_smul, add_zero,
      phaseThreeAuxiliary, threeRayAuxiliary, σ, Prod.mk.eta] using hPair
  exact ⟨hF.smooth t,hF₀,fun z hz W hW he v hv => by
    simpa only [phaseThreeAuxiliary_eq_forward] using pair_all z hz W hW he v hv⟩


end QG.Scalar.Geometry.Dirichlet
