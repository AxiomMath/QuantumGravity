import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixResidual
import QG.Scalar.Geometry.MassVariation.MassRayEntranceImplicit

/-! The original order-six auxiliary equation has a strong local graph
over the entire completed free phase at the physical radial entrance. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000

open private nativeAuxiliaryIncrement_test from QG.Scalar.Geometry.MassVariation.MassRayEntranceImplicit

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)
@[reducible] private local instance : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- The vertical derivative of any exact completed residual is the
strong restriction of the actual stationary Hessian. -/
theorem continuationCentre_phaseSixResidual_verticalDerivative
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {n : ℕ} (hn : n ≠ 0)
    {r : ℝ} (hr : 0 < r) (F : StrongPhaseSixParameter → StrongAux)
    (hres : PhaseSixResidualOn (A.y t) (A.a t) n r F) :
    ∀ u : StrongAux,
      strongAuxiliaryForget ((fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux) u) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget u) := by
  obtain ⟨hF,_,hpair,_⟩ := hres
  have hU := Metric.ball_mem_nhds (0 : StrongPhaseSixParameter) hr
  have hF₀d : ContDiffAt ℝ n F (0,0) := hF.contDiffAt hU
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  let ι : StrongRayParameter →L[ℝ] StrongPhaseSixParameter :=
    (0 : StrongRayParameter →L[ℝ] Phase).prod (ContinuousLinearMap.snd ℝ ℝ StrongAux)
  let G := F ∘ ι
  have hι : ι (0,0) = (0,0) := rfl
  have hFd : HasFDerivAt F (fderiv ℝ F (0,0)) (ι (0,0)) := by
    rw [hι]
    exact (hF₀d.differentiableAt hn').hasFDerivAt
  have hGd : HasFDerivAt G (fderiv ℝ F (0,0) ∘L ι) (0,0) := by
    change HasFDerivAt (F ∘ ⇑ι) ((fderiv ℝ F (0,0)).comp ι) (0 : StrongRayParameter)
    apply HasFDerivAt.comp (𝕜 := ℝ) (f := ⇑ι) (f' := ι) (g := F) (g' := fderiv ℝ F (0,0))
    · exact hFd
    · exact ι.hasFDerivAt
  have hD := continuation_strongResidual_partialDerivative A t G 0 hGd.differentiableAt
    (fun v w _ hw => by
      let d := fun q => includeScalar 6 (testSlot q v)
      let line (s : ℝ) : StrongPhaseSixParameter := (0,s • d)
      have hline₀ : line 0 = 0 := by simp [line]
      have hc : Continuous line := continuous_const.prodMk (continuous_id.smul continuous_const)
      have hline : Metric.ball (0 : StrongPhaseSixParameter) r ∈ 𝓝 (line 0) := by
        rw [hline₀]
        exact hU
      filter_upwards [(hc.continuousAt (x := 0)).eventually hline] with s hs
      have hy := (A.lift t).2.1
      have he : coordinates 6 (A.y t) + (line s).1 = coordinates 6 (A.y t) := by
        change coordinates 6 (A.y t) + 0 = _
        exact add_zero _
      have H := hpair (line s) hs (A.y t) hy he w hw
      simp only [zero_add]
      change ⟪strongAuxiliaryForget (F (line s)), includeWeakAux w⟫_ℝ = _
      simpa only [line, phaseSixAuxiliary, Prod.snd, d, nativeAuxiliaryIncrement_test] using H)
  intro u
  have H := hD u
  rw [show fderiv ℝ G (0,0) = fderiv ℝ F (0,0) ∘L ι from hGd.fderiv] at H
  exact H

/-- An entrance with the physical weak inverse bound admits a local
order-six strong stationary graph. On every smooth free input represented
in the completed parameter, its equation is the original weak variation
on the full auxiliary fiber. -/
theorem continuationCentre_phaseSixStationaryGraph
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C) (n : ℕ) (hn : n ≠ 0) :
    ∃ Z : Phase → StrongAux, Z 0 = 0 ∧ ContDiffAt ℝ n Z 0 ∧
      ∀ᶠ z in 𝓝 (0 : StrongPhaseSixParameter),
        ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + z.1 = coordinates 6 Y →
          (Z z.1 = z.2 ↔ ∀ v, QG.ScalarModel.variation v →
            weakVariation units Y (phaseSixAuxiliary (A.a t) z) v = 0) := by
  obtain ⟨r,hr,F,hres⟩ := continuationCentre_phaseSixStrongResidual A t n
  have hD' := continuationCentre_phaseSixResidual_verticalDerivative A t hn hr F hres
  obtain ⟨hF,hF₀,_,hweak⟩ := hres
  have hU := Metric.ball_mem_nhds (0 : StrongPhaseSixParameter) hr
  have hF₀d : ContDiffAt ℝ n F (0,0) := hF.contDiffAt hU
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  obtain ⟨Z,hZ₀,hZ,_,hUnique⟩ :=
    continuation_centre_strong_residual_parametric A t hC hn' F 0 0 hF₀d hF₀ hD'
  refine ⟨Z,hZ₀,hZ,?_⟩
  filter_upwards [hU,hUnique] with z hz hu
  exact fun Y hY he => hu.symm.trans (hweak z hz Y hY he)

end QG.Scalar.Geometry.Dirichlet
