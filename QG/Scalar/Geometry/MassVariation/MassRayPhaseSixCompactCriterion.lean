import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactGraph
import QG.Scalar.Geometry.MassVariation.MassRayCompactValueRates
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform first and second derivative bounds for the physical residual
supply the compact-date graph. -/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped ContDiff NNReal InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

private theorem norm_fderiv_sub_ball_of_second_bound
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {R B : ℝ} (hR : 0 < R) (hf : ContDiffOn ℝ 2 f (ball 0 R))
    (h₂ : ∀ z ∈ ball 0 R, ‖iteratedFDeriv ℝ 2 f z‖ ≤ B) (z : E) (hz : z ∈ ball 0 R) :
    ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ B * ‖z‖ := by
  have hd (x : E) (hx : x ∈ ball 0 R) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right_succ (n := 1)).differentiableAt_one
  have hb (x : E) (hx : x ∈ ball 0 R) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ B := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h₂ x hx
  simpa only [sub_zero] using
    (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le hd hb (mem_ball_self hR) hz

/-- Bounds on the first two parameter derivatives of the exact residual give
a common stationary graph on any compact set of dates. -/
theorem continuationCentre_phaseSixStationaryGraph_of_derivative_bounds_lipschitz
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (n : ℕ) {R : ℝ} (hR : 0 < R)
    (F : K → StrongPhaseSixParameter → StrongAux)
    (hF : ∀ t : K, PhaseSixResidualOn (A.y t) (A.a t) (max n 2) R (F t))
    {B : ℝ} (hB : 0 ≤ B)
    (hfirst : ∀ t : K, ‖fderiv ℝ (F t) 0‖ ≤ B)
    (hsecond : ∀ (t : K) z, z ∈ ball (0 : StrongPhaseSixParameter) R →
      ‖iteratedFDeriv ℝ 2 (F t) z‖ ≤ B) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ε ≤ ρ ∧ ρ < R ∧
      ∃ Lg : ℝ≥0, ∀ t : K, ∃ Z : Phase → StrongAux, Z 0 = 0 ∧
        ContDiffOn ℝ n Z (ball 0 ε) ∧ LipschitzOnWith Lg Z (ball 0 ε) ∧
        (∀ x ∈ ball (0 : Phase) ε, Z x ∈ closedBall (0 : StrongAux) ρ) ∧
        ∀ x ∈ ball (0 : Phase) ε, ∀ u ∈ closedBall (0 : StrongAux) ρ,
          ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + x = coordinates 6 Y →
            (Z x = u ↔ ∀ v, QG.ScalarModel.variation v →
              weakVariation units Y (phaseSixAuxiliary (A.a t) (x,u)) v = 0) := by
  have hn : max n 2 ≠ 0 := by omega
  obtain ⟨C,hC,hInv⟩ := continuation_centre_uniform_strong_inverse_on_compact A hK
  have hLower (t : K) (u : StrongAux) : ‖u‖ ≤ C *
      ‖(fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux) u‖ := by
    obtain ⟨T,hT,hTi⟩ := hInv t t.2
    have hVert := continuationCentre_phaseSixResidual_verticalDerivative A t hn hR (F t) (hF t) u
    have hAu : (fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux) u = T u :=
      strongAuxiliaryForget_injective (hVert.trans (hT u).symm)
    rw [hAu]
    have hp := T.symm.toContinuousLinearMap.le_opNorm (T u)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right hTi (norm_nonneg _))
  have hmod (t : K) (z : StrongPhaseSixParameter) (hz : z ∈ ball 0 R) :
      ‖fderiv ℝ (F t) z - fderiv ℝ (F t) 0‖ ≤ B * ‖z‖ :=
    norm_fderiv_sub_ball_of_second_bound hR
      ((hF t).1.of_le (by exact_mod_cast (le_max_right n 2))) (hsecond t) z hz
  obtain ⟨ε,hε,ρ,hρ,hερ,hρR,Lg,hZ⟩ :=
    continuationCentre_phaseSixStationaryGraph_on_compact_lipschitz A hK hn hR F hF hC hB hLower hfirst hmod
  refine ⟨ε,hε,ρ,hρ,hερ,hρR,Lg,fun t => ?_⟩
  obtain ⟨Z,hZ₀,hZd,hLip,hZball,hZe⟩ := hZ t
  exact ⟨Z,hZ₀,hZd.of_le (by exact_mod_cast (le_max_left n 2)),hLip,hZball,hZe⟩

/-- The compact-date graph in its centre regularity form. -/
theorem continuationCentre_phaseSixStationaryGraph_of_derivative_bounds
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (n : ℕ) {R : ℝ} (hR : 0 < R)
    (F : K → StrongPhaseSixParameter → StrongAux)
    (hF : ∀ t : K, PhaseSixResidualOn (A.y t) (A.a t) (max n 2) R (F t))
    {B : ℝ} (hB : 0 ≤ B)
    (hfirst : ∀ t : K, ‖fderiv ℝ (F t) 0‖ ≤ B)
    (hsecond : ∀ (t : K) z, z ∈ ball (0 : StrongPhaseSixParameter) R →
      ‖iteratedFDeriv ℝ 2 (F t) z‖ ≤ B) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ε ≤ ρ ∧ ρ < R ∧
      ∀ t : K, ∃ Z : Phase → StrongAux, Z 0 = 0 ∧ ContDiffAt ℝ n Z 0 ∧
        (∀ x ∈ ball (0 : Phase) ε, Z x ∈ closedBall (0 : StrongAux) ρ) ∧
        ∀ x ∈ ball (0 : Phase) ε, ∀ u ∈ closedBall (0 : StrongAux) ρ,
          ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + x = coordinates 6 Y →
            (Z x = u ↔ ∀ v, QG.ScalarModel.variation v →
              weakVariation units Y (phaseSixAuxiliary (A.a t) (x,u)) v = 0) := by
  obtain ⟨ε,hε,ρ,hρ,hερ,hρR,_,hZ⟩ :=
    continuationCentre_phaseSixStationaryGraph_of_derivative_bounds_lipschitz A hK n hR F hF hB hfirst hsecond
  refine ⟨ε,hε,ρ,hρ,hερ,hρR,fun t => ?_⟩
  obtain ⟨Z,hZ₀,hSmooth,_,hball,hunique⟩ := hZ t
  exact ⟨Z,hZ₀,hSmooth.contDiffAt (ball_mem_nhds _ hε),hball,hunique⟩

end QG.Scalar.Geometry.Dirichlet
