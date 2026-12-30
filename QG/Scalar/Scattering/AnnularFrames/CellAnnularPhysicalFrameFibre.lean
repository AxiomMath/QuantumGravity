import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalFrame
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution

/-! Disintegration of the newly constructed active projection on the
original Cartesian momentum measure. -/

noncomputable section

open Filter MeasureTheory
open QG.Scalar.Binding TopologicalSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay
open BindingSourceBundle (InternalFibre MomentumBundle)

open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private trialBundleLift_local trialPositiveRestrict_commutes
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private trialBundleLift_adjoint from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private physicalActiveProjection_commute
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalFrame
open private adjoint_commute_of_projection from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private isSelfAdjoint_of_idempotent_norm_le_one from QG.Scalar.Fields.Occupation.TripleForm

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
    (F : FrameSourceData x M X) (ϑ : Cutoff)

private theorem physicalActive_vacuumCommute :
    Commute (physicalActiveProjection F ϑ) (x.F.number.P {(0 : ℝ)}) := by
  let P := physicalActiveProjection F ϑ
  let N := x.F.number.P {(0 : ℝ)}
  have h₀₃ : N * numberAt x 3 = 0 := by
    change x.F.number.P {(0 : ℝ)} * x.F.number.P {(3 : ℝ)} = 0
    have hd : ({(0 : ℝ)} : Set ℝ) ∩ {3} = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (by norm_num))
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), hd,
      jointEvent_empty x.F.number]
  have hNP : N * P = 0 := by
    calc
      _ = N * (numberAt x 3 * P) := congrArg (N * ·) (physicalActiveProjection_count F ϑ).symm
      _ = _ := by rw [← mul_assoc, h₀₃, zero_mul]
  have hPN := congrArg star hNP
  rw [star_mul, (physicalActiveProjection_projection F ϑ).1.star_eq,
    (x.F.number.symm {(0 : ℝ)} (measurableSet_singleton _)).star_eq, star_zero] at hPN
  exact hPN.trans hNP.symm

/-- The actual active range, restricted to positive occupation and
extended by zero in the original labelled Cartesian bundle. -/
def physicalActiveCartesian : MomentumBundle →L[ℂ] MomentumBundle :=
  trialBundleLift x (trialPositiveRestrict x (physicalActiveProjection F ϑ)
    (physicalActive_vacuumCommute F ϑ))

/-- The physical active range is a measurable field of orthogonal
projections over the original physical momentum measure. -/
theorem physicalActiveCartesian_disintegrates :
    ∃ L : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ v, StronglyMeasurable (fun P => L P v)) ∧
      (∀ᵐ P ∂volume, IsStarProjection (L P)) ∧
      ∀ u : MomentumBundle, physicalActiveCartesian F ϑ u =ᵐ[volume] fun P => L P (u P) := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let I := F.physicalSourceInjection ϑ
  let P := physicalActiveProjection F ϑ
  let T := trialPositiveRestrict x P (physicalActive_vacuumCommute F ϑ)
  have hT (B : Set Space3) (hB : MeasurableSet B) : Commute T (trialMomentumCut x B hB) := by
    apply trialPositiveRestrict_commutes
    have hI := I.equivariant.1 B hB
    have hId := adjoint_commute_of_projection hI (x.F.charge.symm _ (measurable_snd hB))
    exact physicalActiveProjection_commute F ϑ (F.sourceEquivariant.1 B hB) hI hId
  let K := physicalActiveCartesian F ϑ
  have hTIdem : T * T = T := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    exact DFunLike.congr_fun (physicalActiveProjection_projection F ϑ).2 v.val
  have hTSymm : IsSelfAdjoint T := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro u v
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (physicalActiveProjection_projection F ϑ).1) u.val v.val
  have hKIdem : K * K = K := by
    change trialBundleLift x T * trialBundleLift x T = trialBundleLift x T
    rw [← trialBundleLift_mul, hTIdem]
  have hKSymm : IsSelfAdjoint K := by
    change (trialBundleLift x T).adjoint = trialBundleLift x T
    exact (trialBundleLift_adjoint x T).trans (congrArg (trialBundleLift x) hTSymm.adjoint_eq)
  have hKN : ‖K‖ ≤ 1 := IsStarProjection.norm_le _ ⟨hKIdem, hKSymm⟩
  obtain ⟨L, hNorm, hMeas, hAction⟩ := exists_momentum_disintegration K (trialBundleLift_local x T hT)
  have hIdem : ∀ᵐ p : Space3 ∂volume, L p * L p = L p := by
    apply ae_eq_of_momentumBundle_action
    intro u
    have hu := DFunLike.congr_fun hKIdem u
    change K (K u) = K u at hu
    filter_upwards [hAction u, hAction (K u)] with p h₁ h₂
    change L p (L p (u p)) = L p (u p)
    rw [← h₁, ← h₂, hu]
  refine ⟨L, fun v => (hMeas v).stronglyMeasurable, ?_, hAction⟩
  filter_upwards [hIdem] with p hp
  exact ⟨hp, isSelfAdjoint_of_idempotent_norm_le_one hp ((hNorm p).trans hKN)⟩

end QG.Scalar.Scattering.AnnularFrame
