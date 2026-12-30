import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRoundedReserve

noncomputable section
open Set MeasureTheory Filter QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical InnerProductSpace CStarAlgebra Topology CompactlySupported

namespace QG.Scalar.Scattering
namespace FittedRoundedSymmetry

open QG.Scalar.Binding.BoundedBlockSpectrum
open private embedReal realDiagonal realEmbed coordinate continuousCalculus_coordinate from
  QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

variable {H : Hilbert}

theorem commute_one (J : H.E ≃ₗᵢ[ℝ] H.E) : Function.Commute (1 : Op H) J :=
  fun _ => rfl

theorem commute_add (J : H.E ≃ₗᵢ[ℝ] H.E) {S T : Op H}
    (hS : Function.Commute S J) (hT : Function.Commute T J) :
    Function.Commute (S + T : Op H) J := by
  intro v
  change S (J v) + T (J v) = J (S v + T v)
  rw [hS v, hT v, map_add]

theorem commute_sub (J : H.E ≃ₗᵢ[ℝ] H.E) {S T : Op H}
    (hS : Function.Commute S J) (hT : Function.Commute T J) :
    Function.Commute (S - T : Op H) J := by
  intro v
  change S (J v) - T (J v) = J (S v - T v)
  rw [hS v, hT v, map_sub]

theorem commute_mul (J : H.E ≃ₗᵢ[ℝ] H.E) {S T : Op H}
    (hS : Function.Commute S J) (hT : Function.Commute T J) :
    Function.Commute (S * T : Op H) J :=
  hS.comp_left hT

theorem commute_real_smul (J : H.E ≃ₗᵢ[ℝ] H.E) {T : Op H}
    (hT : Function.Commute T J) (r : ℝ) :
    Function.Commute ((r : ℂ) • T : Op H) J := by
  intro v
  change r • T (J v) = J (r • T v)
  rw [hT v, map_smul]

private theorem re_inner_isometry (J : H.E ≃ₗᵢ[ℝ] H.E) (u v : H.E) :
    (⟪J u, J v⟫_ℂ).re = (⟪u, v⟫_ℂ).re := by
  let := InnerProductSpace.complexToReal (G := H.E)
  exact J.inner_map_map u v

private theorem commutes_of_re_diagonal (J : H.E ≃ₗᵢ[ℝ] H.E)
    (T : Op H) (hT : IsSelfAdjoint T)
    (hDiag : ∀ v, (⟪J v, T (J v)⟫_ℂ).re = (⟪v, T v⟫_ℂ).re) :
    Function.Commute T J := by
  have hSym (u v : H.E) : (⟪v, T u⟫_ℂ).re = (⟪u, T v⟫_ℂ).re := by
    exact (congrArg Complex.re (hT.isSymmetric v u)).symm.trans (inner_re_symm (𝕜 := ℂ) (T v) u)
  have hPair (u v : H.E) : (⟪J u, T (J v)⟫_ℂ).re = (⟪u, T v⟫_ℂ).re := by
    have h := hDiag (u + v)
    simp only [map_add, inner_add_left, inner_add_right, Complex.add_re, hSym u v,
      hSym (J u) (J v)] at h
    linarith [hDiag u, hDiag v]
  intro v
  let := InnerProductSpace.complexToReal (G := H.E)
  apply ext_inner_left ℝ
  intro w
  obtain ⟨u, rfl⟩ := J.surjective w
  change (⟪J u, T (J v)⟫_ℂ).re = (⟪J u, J (T v)⟫_ℂ).re
  rw [hPair, re_inner_isometry]

theorem bounded_real_commutes (J : H.E ≃ₗᵢ[ℝ] H.E) (S : Spectrum H)
    (hEvents : ∀ U, MeasurableSet U → Function.Commute (S.P U) J)
    {f : ℝ → ℝ} (hf : IsBoundedBorel (fun t => (f t : ℂ))) :
    Function.Commute (S.bounded (fun t => (f t : ℂ))) J := by
  have hLaw (v : H.E) : S.law (J v) = S.law v := by
    let := S.finite (J v)
    let := S.finite v
    apply finiteMeasureExt
    intro U hU
    rw [S.mass _ _ hU, S.mass _ _ hU, hEvents U hU v, J.norm_map]
  have hSelf : IsSelfAdjoint (S.bounded (fun t => (f t : ℂ))) := by
    change (S.bounded _).adjoint = S.bounded _
    rw [boundedAdj S hf]
    congr 1
    funext t
    exact Complex.conj_ofReal _
  apply commutes_of_re_diagonal J _ hSelf
  intro v
  rw [boundedDiag _ hf, boundedDiag _ hf, hLaw]

private theorem continuous_real_commutes
    (J : H.E ≃ₗᵢ[ℝ] H.E)
    {Xreal : Set ℝ} [CompactSpace Xreal] (φ : C(Xreal, ℝ) →ₐ[ℝ] Op H) (hφ : Continuous φ)
    (hCoord : Function.Commute (φ ⟨Subtype.val, continuous_subtype_val⟩) J)
    (f : C(Xreal, ℝ)) : Function.Commute (φ f) J := by
  induction f using ContinuousMap.induction_on_of_compact with
  | const r =>
    change Function.Commute (φ (algebraMap ℝ _ r)) J
    rw [AlgHomClass.commutes]
    intro v
    change r • J v = J (r • v)
    rw [map_smul]
  | id => exact hCoord
  | star_id =>
    rw [star_trivial]
    exact hCoord
  | add f g hf hg =>
    rw [map_add]
    exact commute_add J hf hg
  | mul f g hf hg =>
    rw [map_mul]
    exact commute_mul J hf hg
  | frequently f hf =>
    let S := {A : Op H | Function.Commute A J}
    have hS : IsClosed S := by
      change IsClosed {A : Op H | ∀ v : H.E, A (J v) = J (A v)}
      rw [show {A : Op H | ∀ v : H.E, A (J v) = J (A v)} =
        ⋂ v : H.E, {A : Op H | A (J v) = J (A v)} by ext; simp]
      exact isClosed_iInter fun v =>
        isClosed_eq (ContinuousLinearMap.apply ℂ _ (J v)).continuous
          (J.continuous.comp (ContinuousLinearMap.apply ℂ _ v).continuous)
    change φ f ∈ S
    rw [← hS.closure_eq]
    exact mem_closure_of_frequently_of_tendsto hf (hφ.tendsto f)

/-- Commutation with a bounded self-adjoint operator transports to every
measurable cut for a real-linear surjective isometry. -/
theorem boundedSpectrum_commutes_real (J : H.E ≃ₗᵢ[ℝ] H.E)
    (T : Op H) (hT : IsSelfAdjoint T) (hJ : Function.Commute T J)
    {U : Set ℝ} (hU : MeasurableSet U) :
    Function.Commute ((boundedSpectrum T hT).P U) J := by
  let φ := continuousCalculus T hT
  let ψ := ((φ.restrictScalars ℝ).comp (realEmbed T)).toAlgHom
  have hψ : Continuous ψ :=
    (cfcHom_continuous hT.isStarNormal).comp
      ((ContinuousMap.continuous_precomp _).comp
        (ContinuousMap.continuous_postcomp _))
  have hCoord : Function.Commute (ψ ⟨Subtype.val, continuous_subtype_val⟩) J := by
    change Function.Commute (continuousCalculus T hT (coordinate T)) J
    rwa [continuousCalculus_coordinate]
  let S := continuousSpectrum φ
  have hLaw (v : H.E) : S.law (J v) = S.law v := by
    simp only [S, continuousSpectrum_law, continuousLaw]
    congr 1
    ext f
    change (⟪J v, φ (embedReal f) (J v)⟫_ℂ).re = (⟪v, φ (embedReal f) v⟫_ℂ).re
    have hf : Function.Commute (φ (embedReal f)) J :=
      continuous_real_commutes J ψ hψ hCoord f.toContinuousMap
    rw [hf v, re_inner_isometry]
  let B : Set (spectrum ℝ T) := Subtype.val ⁻¹' U
  have hB : MeasurableSet B := measurable_subtype_coe hU
  change Function.Commute (S.P B) J
  apply commutes_of_re_diagonal J _ (S.symm _ hB)
  intro v
  rw [← boundedInd _ hB, boundedDiag _ (indBB hB), boundedDiag _ (indBB hB), hLaw]

open private trialStep trialStep_continuous from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding

theorem roundedTrialCut_commutes_real (J : H.E ≃ₗᵢ[ℝ] H.E) (T : Op H)
    (hT : IsSelfAdjoint T) (hJ : Function.Commute T J) :
    Function.Commute (roundedTrialCut T) J := by
  rw [roundedTrialCut, cfc_apply trialStep T hT trialStep_continuous.continuousOn]
  apply continuous_real_commutes J (cfcHom hT).toAlgHom (cfcHom_continuous hT) _
  change Function.Commute ((cfcHom hT) ⟨Subtype.val, continuous_subtype_val⟩) J
  rwa [show (cfcHom hT) ⟨Subtype.val, continuous_subtype_val⟩ = T from cfcHom_id hT]

end FittedRoundedSymmetry
end QG.Scalar.Scattering
