import QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalFrameFibre

/-! Fibrewise transport of the actual cell source and active projections. -/

noncomputable section

open Filter MeasureTheory QG.Scalar.Binding TopologicalSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical Canonical.CellFrame Canonical.LogMass Canonical.RadialDelay
open BindingSourceBundle (InternalFibre MomentumBundle)

open private physical_metric_source physicalInjection_commutes_energy
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalFrame
open private physicalActive_vacuumCommute from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalFrameFibre
open private trialBundleLift_local trialPositiveRestrict_commutes
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreResolution
open private charge_count_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBundleCuts
open private adjoint_commute_of_projection from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {M : UpperMesh} {X : Op x.H}
    (F : FrameSourceData x M X) (ϑ : Cutoff)

private theorem sourceCellProjection_laws (j : ℕ) :
    IsProjection (cellProjection x M j * F.Qa) ∧
      (cellProjection x M j * F.Qa) * x.F.number.P {(0 : ℝ)} = 0 ∧
      x.F.number.P {(0 : ℝ)} * (cellProjection x M j * F.Qa) = 0 := by
  let P := cellProjection x M j
  let Q := P * F.Qa
  let N := x.F.number.P {(0 : ℝ)}
  have hP := UpperClock.cellProjection_selfAdjoint x M j
  have hPQ := F.sourceCells j
  have hQstar : IsSelfAdjoint Q := by
    change star (P * F.Qa) = P * F.Qa
    rw [star_mul, F.sourceProjection.1.star_eq, hP.star_eq, hPQ.eq]
  have hQidem : Q * Q = Q := by
    change P * F.Qa * (P * F.Qa) = P * F.Qa
    rw [← mul_assoc, mul_assoc P F.Qa, hPQ.eq, ← mul_assoc P P,
      UpperClock.cellProjection_idempotent x M j, mul_assoc, F.sourceProjection.2]
  have hn : N * countCut x M j = 0 := by
    change x.F.number.P {(0 : ℝ)} * x.F.number.P (Set.Icc 4 ((1 + M.edge (j+1)) ^ 12)) = 0
    have hd : ({(0 : ℝ)} : Set ℝ) ∩ Set.Icc 4 ((1 + M.edge (j+1)) ^ 12) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, hb⟩
      rw [Set.mem_singleton_iff.mp ht] at hb
      exact (by norm_num : ¬ (4 : ℝ) ≤ 0) hb.1
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Icc, hd, jointEvent_empty]
  have hNQ : N * Q = 0 := by
    calc
      _ = N * (countCut x M j * Q) := congrArg (N * ·) (F.sourceCount j).symm
      _ = 0 := by rw [← mul_assoc, hn, zero_mul]
  have hQN := congrArg star hNQ
  have hNstar : IsSelfAdjoint N := x.F.number.symm _ (measurableSet_singleton _)
  rw [star_mul, hQstar.star_eq, hNstar.star_eq, star_zero] at hQN
  exact ⟨⟨hQstar, hQidem⟩, hQN, hNQ⟩

private theorem sourceCellProjection_vacuumCommute (j : ℕ) :
    Commute (cellProjection x M j * F.Qa) (x.F.number.P {(0 : ℝ)}) :=
  let h := (sourceCellProjection_laws F j).2
  h.1.trans h.2.symm

/-- The supplied source projection restricted to the given cell on the
original positive-occupation Cartesian bundle. -/
def sourceCellCartesian (j : ℕ) : MomentumBundle →L[ℂ] MomentumBundle :=
  trialBundleLift x (trialPositiveRestrict x (cellProjection x M j * F.Qa)
    (sourceCellProjection_vacuumCommute F j))

/-- The physical active projection on the same cell and in the same
original Cartesian bundle. -/
def activeCellCartesian (j : ℕ) : MomentumBundle →L[ℂ] MomentumBundle :=
  trialBundleLift x (trialFreeCell x M j) * physicalActiveCartesian F ϑ

/-- The source and active cell projections are fibrewise products of the
same disintegrated physical partial isometry and its reversed map. -/
theorem physicalCellCartesian_transport (j : ℕ) :
    ∃ V W : Space3 → InternalFibre →L[ℂ] InternalFibre,
      (∀ v, StronglyMeasurable (fun P => V P v)) ∧
      (∀ v, StronglyMeasurable (fun P => W P v)) ∧
      (∀ u : MomentumBundle, sourceCellCartesian F j u =ᵐ[volume]
        fun P => W P (V P (u P))) ∧
      (∀ u : MomentumBundle, activeCellCartesian F ϑ j u =ᵐ[volume]
        fun P => V P (W P (u P))) ∧
      (∀ᵐ P ∂volume, V P * (W P * V P) = V P) := by
  let : SeparableSpace InternalFibre := BindingSourceBasis.internalSeparable
  let : MeasurableSpace InternalFibre := borel InternalFibre
  let : BorelSpace InternalFibre := ⟨rfl⟩
  let P := cellProjection x M j
  let Q := P * F.Qa
  let N := x.F.number.P {(0 : ℝ)}
  let I := (F.physicalSourceInjection ϑ).map
  let U := I * Q
  let D := U.adjoint
  let A := physicalActiveProjection F ϑ
  have hQa := F.sourceCells j
  have hI : Commute I P :=
    physicalInjection_commutes_energy F ϑ (UpperClock.cellEvent_measurable c M j)
  obtain ⟨hQ, hQN, hNQ⟩ := sourceCellProjection_laws F j
  have hD : D = Q * I.adjoint := by
    change star (I * Q) = Q * I.adjoint
    rw [star_mul, hQ.1.star_eq]
    rfl
  have hmetric : I.adjoint * I * Q = Q := by
    change I.adjoint * I * (P * F.Qa) = P * F.Qa
    rw [← hQa.eq, ← mul_assoc, physical_metric_source F ϑ]
  have hDU : D * U = Q := by
    rw [hD]
    change (Q * I.adjoint) * (I * Q) = Q
    rw [mul_assoc, ← mul_assoc I.adjoint, hmetric, hQ.2]
  have hUD : U * D = P * A := by
    rw [hD]
    change (I * Q) * (Q * I.adjoint) = P * (I * F.Qa * I.adjoint)
    rw [← mul_assoc, mul_assoc I, hQ.2]
    change I * (P * F.Qa) * I.adjoint = P * (I * F.Qa * I.adjoint)
    rw [← mul_assoc, hI.eq, mul_assoc P I, mul_assoc P]
  have hUQ : U * Q = U := by
    change I * Q * Q = I * Q
    rw [mul_assoc, hQ.2]
  have hUvac : Commute U (x.F.number.P {(0 : ℝ)}) := by
    have hN3 : N * numberAt x 3 = 0 := by
      change x.F.number.P {(0 : ℝ)} * x.F.number.P {(3 : ℝ)} = 0
      have hd : ({(0 : ℝ)} : Set ℝ) ∩ {3} = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton.mpr (by norm_num))
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), hd,
        jointEvent_empty]
    have hNI : N * I = 0 := by
      calc
        _ = N * (numberAt x 3 * I) := congrArg (N * ·) (F.physicalSourceInjection ϑ).three.symm
        _ = _ := by rw [← mul_assoc, hN3, zero_mul]
    change (I * Q) * N = N * (I * Q)
    rw [mul_assoc, hQN, mul_zero, ← mul_assoc, hNI, zero_mul]
  have hDvac : Commute D (x.F.number.P {(0 : ℝ)}) :=
    adjoint_commute_of_projection hUvac (x.F.number.symm _ (measurableSet_singleton _))
  let Upos := trialPositiveRestrict x U hUvac
  let Dpos := trialPositiveRestrict x D hDvac
  let Ucart := trialBundleLift x Upos
  let Dcart := trialBundleLift x Dpos
  have hUspatial (B : Set Space3) (hB : MeasurableSet B) :
      Commute U (x.F.charge.P (Prod.snd ⁻¹' B)) := by
    let B₀ := x.F.charge.P (Prod.snd ⁻¹' B)
    have hP : Commute P B₀ := by
      change Commute (x.F.energy.P (UpperClock.cellEvent c M j)) B₀
      rw [x.F.totalEnergy _ (UpperClock.cellEvent_measurable c M j)]
      exact Recognition.projectionsCommute x.F.charge
        (measurable_fst (UpperClock.cellEvent_measurable c M j)) (measurable_snd hB)
    exact ((F.physicalSourceInjection ϑ).equivariant.1 B hB).mul_left
      (hP.mul_left (F.sourceEquivariant.1 B hB))
  have hUlocal (B : Set Space3) (hB : MeasurableSet B) : Commute Upos (trialMomentumCut x B hB) :=
    trialPositiveRestrict_commutes x hUvac
      (charge_count_commutes x (measurable_snd hB) (measurableSet_singleton _))
      (hUspatial B hB)
  have hDlocal (B : Set Space3) (hB : MeasurableSet B) : Commute Dpos (trialMomentumCut x B hB) :=
    trialPositiveRestrict_commutes x hDvac
      (charge_count_commutes x (measurable_snd hB) (measurableSet_singleton _))
      (adjoint_commute_of_projection (hUspatial B hB) (x.F.charge.symm _ (measurable_snd hB)))
  have hQcart : Dcart * Ucart = sourceCellCartesian F j := by
    rw [← trialBundleLift_mul]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun hDU v.val)
  have hPcart : Ucart * Dcart = activeCellCartesian F ϑ j := by
    change trialBundleLift x Upos * trialBundleLift x Dpos =
      trialBundleLift x (trialFreeCell x M j) *
        trialBundleLift x (trialPositiveRestrict x A (physicalActive_vacuumCommute F ϑ))
    rw [← trialBundleLift_mul, ← trialBundleLift_mul]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun hUD v.val)
  have hUcart : Ucart * sourceCellCartesian F j = Ucart := by
    change trialBundleLift x Upos *
      trialBundleLift x (trialPositiveRestrict x Q (sourceCellProjection_vacuumCommute F j)) = _
    rw [← trialBundleLift_mul]
    congr 1
    apply ContinuousLinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun hUQ v.val)
  obtain ⟨V, _, hV, hv⟩ := exists_momentum_disintegration Ucart (trialBundleLift_local x Upos hUlocal)
  obtain ⟨W, _, hW, hw⟩ := exists_momentum_disintegration Dcart (trialBundleLift_local x Dpos hDlocal)
  have hq (u : MomentumBundle) : sourceCellCartesian F j u =ᵐ[volume] fun P => W P (V P (u P)) := by
    rw [← hQcart]
    filter_upwards [hw (Ucart u), hv u] with p h₁ h₂
    change (Dcart (Ucart u)) p = _
    rw [h₁, h₂]
  have hp (u : MomentumBundle) : activeCellCartesian F ϑ j u =ᵐ[volume] fun P => V P (W P (u P)) := by
    rw [← hPcart]
    filter_upwards [hv (Dcart u), hw u] with p h₁ h₂
    change (Ucart (Dcart u)) p = _
    rw [h₁, h₂]
  refine ⟨V, W, fun v => (hV v).stronglyMeasurable, fun v => (hW v).stronglyMeasurable, hq, hp, ?_⟩
  apply ae_eq_of_momentumBundle_action
  intro u
  have hu := DFunLike.congr_fun hUcart u
  change Ucart (sourceCellCartesian F j u) = Ucart u at hu
  filter_upwards [hv (sourceCellCartesian F j u), hq u, hv u] with p h₁ h₂ h₃
  change V p (W p (V p (u p))) = V p (u p)
  rw [← h₂, ← h₁, hu, h₃]

end QG.Scalar.Scattering.AnnularFrame
