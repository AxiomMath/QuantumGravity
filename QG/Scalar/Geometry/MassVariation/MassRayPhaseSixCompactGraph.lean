import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixCompactResidual
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixImplicit
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixQuantitativeIFT

/-! A common stationary graph for the physical order-six residual
under uniform strong derivative and inverse estimates. -/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped ContDiff NNReal InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- The compact-date weak inverse from the continuation suffices for
pointwise invertibility. A uniform lower bound in the completed norm,
together with bounded first derivatives and their uniform variation,
gives one stationary graph radius and one uniqueness radius. On smooth
free representatives, the graph solves the original weak equation. -/
theorem continuationCentre_phaseSixStationaryGraph_on_compact_lipschitz
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    (F : K → StrongPhaseSixParameter → StrongAux)
    (hF : ∀ t : K, PhaseSixResidualOn (A.y t) (A.a t) n R (F t))
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hLower : ∀ (t : K) (u : StrongAux), ‖u‖ ≤ C *
      ‖(fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux) u‖)
    (hD : ∀ t : K, ‖fderiv ℝ (F t) 0‖ ≤ L)
    (hmod : ∀ (t : K) z, z ∈ ball (0 : StrongPhaseSixParameter) R →
      ‖fderiv ℝ (F t) z - fderiv ℝ (F t) 0‖ ≤ L * ‖z‖) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ε ≤ ρ ∧ ρ < R ∧
      ∃ Lg : ℝ≥0, ∀ t : K, ∃ Z : Phase → StrongAux, Z 0 = 0 ∧
        ContDiffOn ℝ n Z (ball 0 ε) ∧ LipschitzOnWith Lg Z (ball 0 ε) ∧
        (∀ x ∈ ball (0 : Phase) ε, Z x ∈ closedBall (0 : StrongAux) ρ) ∧
        ∀ x ∈ ball (0 : Phase) ε, ∀ u ∈ closedBall (0 : StrongAux) ρ,
          ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + x = coordinates 6 Y →
            (Z x = u ↔ ∀ v, QG.ScalarModel.variation v →
              weakVariation units Y (phaseSixAuxiliary (A.a t) (x,u)) v = 0) := by
  classical
  obtain ⟨_,_,B,hB⟩ := A.stationary K hK 6
  have hT (t : K) : ∃ T : StrongAux ≃L[ℝ] StrongAux,
      T.toContinuousLinearMap = fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux := by
    obtain ⟨T,hT,_,T₆,hT₆,_,_⟩ :=
      continuation_centre_hessian_strong_linear_inverse A t ((hB t t.2).2.2.1)
    refine ⟨T₆,?_⟩
    ext u : 1
    apply strongAuxiliaryForget_injective
    rw [ContinuousLinearEquiv.coe_coe, hT₆, ← ContinuousLinearEquiv.coe_coe T, hT]
    exact (continuationCentre_phaseSixResidual_verticalDerivative A t hn hR (F t) (hF t) u).symm
  choose T hT using hT
  have hTinverse (t : K) : ‖(T t).symm.toContinuousLinearMap‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro w
    have h := hLower t ((T t).symm w)
    rw [← hT] at h
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h
  obtain ⟨ε,hε,ρ,hρ,hεr,hρR,Lg,hgraph⟩ := phaseSix_quantitativeImplicit_lipschitz F n hn hR hC hL
    (fun t => (hF t).1) (fun t => (hF t).2.1) T hT hTinverse hD (fun t z hz => hmod t z hz)
  refine ⟨ε,hε,ρ,hρ,hεr,hρR,Lg,fun t => ?_⟩
  obtain ⟨Z,hZ₀,hZ,hLip,hball,hzero⟩ := hgraph t
  refine ⟨Z,hZ₀,hZ,hLip,hball,fun x hx u hu Y hY heq => ?_⟩
  have hxu : (x,u) ∈ ball (0 : StrongPhaseSixParameter) R := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    rw [mem_ball,dist_zero_right] at hx
    rw [mem_closedBall,dist_zero_right] at hu
    exact ⟨hx.trans_le (hεr.trans hρR.le),hu.trans_lt hρR⟩
  exact (hzero x hx u hu).symm.trans ((hF t).2.2.2 _ hxu Y hY heq)

/-- The compact-date graph in its centre regularity form. -/
theorem continuationCentre_phaseSixStationaryGraph_on_compact
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {n : ℕ} (hn : n ≠ 0) {R : ℝ} (hR : 0 < R)
    (F : K → StrongPhaseSixParameter → StrongAux)
    (hF : ∀ t : K, PhaseSixResidualOn (A.y t) (A.a t) n R (F t))
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hLower : ∀ (t : K) (u : StrongAux), ‖u‖ ≤ C *
      ‖(fderiv ℝ (F t) 0 ∘L ContinuousLinearMap.inr ℝ Phase StrongAux) u‖)
    (hD : ∀ t : K, ‖fderiv ℝ (F t) 0‖ ≤ L)
    (hmod : ∀ (t : K) z, z ∈ ball (0 : StrongPhaseSixParameter) R →
      ‖fderiv ℝ (F t) z - fderiv ℝ (F t) 0‖ ≤ L * ‖z‖) :
    ∃ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ε ≤ ρ ∧ ρ < R ∧
      ∀ t : K, ∃ Z : Phase → StrongAux, Z 0 = 0 ∧ ContDiffAt ℝ n Z 0 ∧
        (∀ x ∈ ball (0 : Phase) ε, Z x ∈ closedBall (0 : StrongAux) ρ) ∧
        ∀ x ∈ ball (0 : Phase) ε, ∀ u ∈ closedBall (0 : StrongAux) ρ,
          ∀ Y : Amp, SmoothEnergy Y → coordinates 6 (A.y t) + x = coordinates 6 Y →
            (Z x = u ↔ ∀ v, QG.ScalarModel.variation v →
              weakVariation units Y (phaseSixAuxiliary (A.a t) (x,u)) v = 0) := by
  obtain ⟨ε,hε,ρ,hρ,hερ,hρR,_,hZ⟩ :=
    continuationCentre_phaseSixStationaryGraph_on_compact_lipschitz A hK hn hR F hF hC hL hLower hD hmod
  refine ⟨ε,hε,ρ,hρ,hερ,hρR,fun t => ?_⟩
  obtain ⟨Z,hZ₀,hSmooth,_,hball,hunique⟩ := hZ t
  exact ⟨Z,hZ₀,hSmooth.contDiffAt (ball_mem_nhds _ hε),hball,hunique⟩

end QG.Scalar.Geometry.Dirichlet
