import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarGerm
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearFit
import QG.Geometry.Constraints.RayCoeff

/-! The native prepared quotient and its finite coefficients on scalar rays. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- On every scalar-only affine ray attained by the full prepared mesh,
the same glued lift gives the actual translated selected action in the native
quotient. This keeps the original taper, mesh, probes, cutoff, quadratic term
and normalization. Every finite list of the resulting directional Taylor
coefficients is therefore the list for the original selected solver. -/
theorem regularEnergyPreparedScalar_fit_coefficients
    (A : Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action units (A.y t) 0) (A.a t) C)
    {d : ℝ} {B : ℕ → ℝ} (hd : 0 < d) (chart : onBranch (A.y t) (A.a t) 6 d B (A.solve t))
    (hNonzero : 0 < xNorm 6 (A.y t)) (T : ℝ) :
    ∃ lift : Amp → Aux, ∀ {s : Schedule} {j : ℕ} (S : Stage s j) {lo hi : ℝ}
      (D : RegularEnergyAnnularCubic units lo hi) (L : ℝ) (x : Space3), ‖x‖ ≤ T →
      ∀ (w : Amp), SmoothEnergy w → ScalarOnly w →
      ∀ p : ℝ → EuclideanSpace ℂ (Fin S.modes.d),
        let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse D)
        let F (solve : Amp → Aux) (z : Amp) :=
          Energy.action units (prepare z) 0 (dilatedSolve L solve (prepare z))
        let Q (solve : Amp → Aux) := regularEnergyMeshLocal S.modes S.mesh
          (regularEnergyLocalQuotient S.probe S.cutoff (F solve) (regularEnergyNativeFree S))
        let selected (y : Amp) := shiftAuxFields x (A.solve t (DS.translate x y))
        (∀ᶠ τ in 𝓝 (0 : ℝ), DS.translate x (dilatedEnergy L⁻¹
          (prepare (S.project (S.modes.vector (p τ))))) = A.y t + τ • w) →
        (Q lift ∘ p =ᶠ[𝓝 0] Q selected ∘ p) ∧
        ∀ N : ℕ, (fun i : Fin N => rayCoeff i.val (Q lift ∘ p)) =
          (fun i : Fin N => rayCoeff i.val (Q selected ∘ p)) := by
  obtain ⟨lift,hLift⟩ := regularEnergyPreparedScalar_gluedSolver A t hC hd chart hNonzero T
  refine ⟨lift,?_⟩
  intro s j S lo hi D L x hx w hw hs p prepare F Q selected hRay
  let y (τ : ℝ) := dilatedEnergy L⁻¹ (prepare (S.project (S.modes.vector (p τ))))
  have hEq := hLift x hx w hw hs y hRay
  have hQ : Q lift ∘ p =ᶠ[𝓝 0] Q selected ∘ p := by
    filter_upwards [hEq] with τ hτ
    have hF : F lift (S.project (S.modes.vector (p τ))) =
        F selected (S.project (S.modes.vector (p τ))) := by
      exact congrArg
        (fun a => Energy.action units (prepare (S.project (S.modes.vector (p τ)))) 0
          (dilatedAux L a)) hτ
    change regularEnergyLocalQuotient _ _ (F lift) _ (S.project (S.modes.vector (p τ))) =
      regularEnergyLocalQuotient _ _ (F selected) _ (S.project (S.modes.vector (p τ)))
    simp only [regularEnergyLocalQuotient, hF]
  exact ⟨hQ,fun N => funext fun i => rayCoeff_congr i.val hQ⟩

/-- If a compact coherent localization agrees with the glued quotient at
the mesh point, the same finite ray coefficients read the selected
quotient. This uses only the restriction of the localizing function to
the entered curve and takes no derivative in transverse mesh directions. -/
theorem regularEnergyPreparedScalar_localized_coefficients
    {m : ℕ} {p : ℝ → EuclideanSpace ℂ (Fin m)}
    (hp : ContinuousAt p 0)
    {K Q Qselected : EuclideanSpace ℂ (Fin m) → ℝ}
    (hK : K =ᶠ[𝓝 (p 0)] Q)
    (hSelected : Q ∘ p =ᶠ[𝓝 0] Qselected ∘ p) (N : ℕ) :
    (fun i : Fin N => rayCoeff i.val (K ∘ p)) =
      (fun i : Fin N => rayCoeff i.val (Qselected ∘ p)) := by
  exact funext fun i => rayCoeff_congr i.val ((hK.comp_tendsto hp.tendsto).trans hSelected)

end QG.Scalar.Fields
