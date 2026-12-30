import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
import QG.Scalar.Scattering.PhaseSpace.MomentumFibreUniqueness

/-! A symmetry of a positive Fock operator passes to any momentum field
representing its lift, including the semilinear returning symmetry. -/

noncomputable section
open Set Filter MeasureTheory TopologicalSpace QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)

set_option maxHeartbeats 650000 in
/-- An intertwining symmetry of the physical isometric embedding is
inherited by the representing fibre field. The linear map on complex
pairings is identity for linear actions and conjugation for returning
actions. -/
theorem ae_fibre_covariance_of_trialPositive
    {c : Constants} (x : Realized c) (T : trialPositive x →L[ℂ] trialPositive x)
    (X : Space3 → InternalFibre →L[ℂ] InternalFibre)
    (hRep : ∀ u : MomentumBundle, trialBundleLift x T u =ᵐ[volume] fun P => X P (u P))
    (r : Space3 ≃ᵐ Space3) (hr : MeasurePreserving r volume volume)
    {σ σ' : ℂ →+* ℂ} [RingHomIsometric σ] [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (A : InternalFibre ≃SL[σ] InternalFibre)
    (V : trialPositive x → trialPositive x) (hSurj : Function.Surjective V)
    (ψ : ℂ →L[ℝ] ℂ)
    (hAInner : ∀ u v, ⟪A u, A v⟫_ℂ = ψ ⟪u, v⟫_ℂ)
    (hVInner : ∀ u v, ⟪V u, V v⟫_ℂ = ψ ⟪u, v⟫_ℂ)
    (hV : ∀ v, trialPositiveBundle x (V v) =ᵐ[volume] fun P => A (trialPositiveBundle x v (r P)))
    (hT : Function.Commute T V) :
    ∀ᵐ P : Space3 ∂volume, ∀ v, X P (A v) = A (X (r P) v) := by
  let J := (trialPositiveBundle x).toContinuousLinearMap
  let U : MomentumBundle →SL[σ] MomentumBundle :=
    (A.toContinuousLinearMap.compLpL 2 volume).comp (Lp.compMeasurePreservingₗᵢ ℂ r hr).toContinuousLinearMap
  have hU (u : MomentumBundle) : U u =ᵐ[volume] fun P => A (u (r P)) := by
    filter_upwards [A.toContinuousLinearMap.coeFn_compLpL (Lp.compMeasurePreserving r hr u),
      Lp.coeFn_compMeasurePreserving u hr] with P h₁ h₂
    exact h₁.trans (congrArg A h₂)
  have hUJ (v : trialPositive x) : U (J v) = J (V v) :=
    Lp.ext ((hU (J v)).trans (hV v).symm)
  have hUInner (u v : MomentumBundle) : ⟪U u, U v⟫_ℂ = ψ ⟪u, v⟫_ℂ := by
    have hInt := L2.integrable_inner (𝕜 := ℂ) u v
    rw [L2.inner_def, L2.inner_def, ← ψ.integral_comp_comm hInt]
    rw [← hr.integral_comp' (fun P => ψ ⟪u P, v P⟫_ℂ)]
    apply integral_congr_ae
    filter_upwards [hU u, hU v] with P hu hv
    change ⟪U u P, U v P⟫_ℂ = ψ ⟪u (r P), v (r P)⟫_ℂ
    rw [hu, hv, hAInner]
  have hAdj (u : MomentumBundle) : J.adjoint (U u) = V (J.adjoint u) := by
    apply ext_inner_left ℂ
    intro w
    obtain ⟨v, rfl⟩ := hSurj w
    rw [J.adjoint_inner_right, ← hUJ, hUInner, hVInner, J.adjoint_inner_right]
  have hL (u : MomentumBundle) : trialBundleLift x T (U u) = U (trialBundleLift x T u) := by
    change J (T (J.adjoint (U u))) = U (J (T (J.adjoint u)))
    rw [hAdj, hUJ, hT]
  have hCov (u : MomentumBundle) : ∀ᵐ P : Space3 ∂volume,
      X P (A (u (r P))) = A (X (r P) (u (r P))) := by
    filter_upwards [hU u, hRep (U u), hU (trialBundleLift x T u), hr.quasiMeasurePreserving.ae (hRep u)]
      with P h₁ h₂ h₃ h₄
    change trialBundleLift x T u (r P) = X (r P) (u (r P)) at h₄
    rw [hL u, h₃, h₄, h₁] at h₂
    exact h₂.symm
  let D (P : Space3) : InternalFibre →L[ℂ] InternalFibre :=
    A.symm.toContinuousLinearMap.comp ((X P).comp A.toContinuousLinearMap)
  have hD : ∀ᵐ P : Space3 ∂volume, D P = X (r P) := by
    apply ae_eq_of_momentumBundle_action
    intro u
    let w := Lp.compMeasurePreserving r.symm hr.symm u
    have hW := hr.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hr.symm)
    filter_upwards [hCov w, hW] with P hP hw
    change w (r P) = u (r.symm (r P)) at hw
    rw [r.symm_apply_apply] at hw
    rw [hw] at hP
    change A.symm (X P (A (u P))) = X (r P) (u P)
    rw [hP, A.symm_apply_apply]
  filter_upwards [hD] with P hP v
  have he := DFunLike.congr_fun hP v
  change A.symm (X P (A v)) = X (r P) v at he
  rw [← he, A.apply_symm_apply]

end QG.Scalar.Scattering
