import QG.Scalar.Scattering.Reserves.MeasuredOverlapPolar
import QG.Scalar.Scattering.Reserves.MeasuredFourReserveCellSplice
import QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison

/-! Exact overlap calculus on a reducing class and its common reserve. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Recognition QG.Spectral QG.Scalar.Binding
open scoped Classical Topology

namespace QG.Scalar.Scattering

open UpperClock
open private Disk spectrumToDisk fitTest norm_fitTest_le fitTest_tendsto
  from QG.Scalar.Scattering.Reserves.MeasuredOverlapPolar
open private overlapResolution overlapResolution_coordinate overlapInverseRoot overlapInverseRoot_bb
  overlap_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperFitPolar
open private spectralContinuousHom spectralContinuousHom_continuous continuousSymbol_bounded
  from QG.Scalar.Scattering.UpperClock.Operators.RetainedAxialPolar
open private fittedOverlap_source from QG.Scalar.Scattering.UpperClock.Operators.UpperFitFreeComparison

variable {H : Hilbert}

private def overlapDiskHom (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) : C(Disk, ℂ) →⋆ₐ[ℂ] Op H :=
  (spectralContinuousHom (overlapResolution X Z hX hZ)).comp
    (ContinuousMap.compStarAlgHom' ℂ ℂ (spectrumToDisk X Z hX hZ))

private theorem overlapDiskHom_continuous (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) : Continuous (overlapDiskHom X Z hX hZ) := by
  let : CompactSpace (spectrum ℂ (X * Z * X)) := isCompact_iff_compactSpace.mp
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (X * Z * X))
  exact (spectralContinuousHom_continuous _).comp
    (ContinuousMap.continuous_precomp (spectrumToDisk X Z hX hZ))

private theorem overlapDiskHom_tendsto (X Z : Op H) (hX : CellFrame.IsProjection X)
    (hZ : CellFrame.IsProjection Z) {a : ℝ} (ha : 0 < a) (v : H.E) :
    Tendsto (fun n => overlapDiskHom X Z hX hZ (fitTest a ha n) v) atTop
      (𝓝 ((overlapResolution X Z hX hZ).bounded (overlapInverseRoot a) v)) := by
  let D := spectrumToDisk X Z hX hZ
  let : CompactSpace (spectrum ℂ (X * Z * X)) := isCompact_iff_compactSpace.mp
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℂ) (X * Z * X))
  exact boundedTendsto (overlapResolution X Z hX hZ)
    (fun n => continuousSymbol_bounded ((fitTest a ha n).comp D))
    (overlapInverseRoot_bb ha) v (C := (Real.sqrt a)⁻¹)
    (Eventually.of_forall fun n => ae_of_all _ fun z => norm_fitTest_le ha n (D z))
    (ae_of_all _ (fitTest_tendsto X Z hX hZ ha))

private theorem fittedPartial_intertwines (X Z X' Z' : Op H)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hX' : CellFrame.IsProjection X') (hZ' : CellFrame.IsProjection Z') (C : Op H)
    (hCX : C * X = X' * C) (hCZ : C * Z = Z' * C) {a : ℝ} (ha : 0 < a) :
    C * fittedPartial X Z hX hZ a = fittedPartial X' Z' hX' hZ' a * C := by
  let A := overlapDiskHom X Z hX hZ
  let B := overlapDiskHom X' Z' hX' hZ'
  have hCoordA : A (.restrict Disk (.id ℂ)) = X * Z * X := overlapResolution_coordinate X Z hX hZ
  have hCoordB : B (.restrict Disk (.id ℂ)) = X' * Z' * X' :=
    overlapResolution_coordinate X' Z' hX' hZ'
  have hCoord : C * (X * Z * X) = (X' * Z' * X') * C := by
    rw [← mul_assoc C, ← mul_assoc C, hCX, mul_assoc X', hCZ, ← mul_assoc X', mul_assoc (X' * Z'), hCX]
    rfl
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCont (f : C(Disk, ℂ)) : C * A f = B f * C := by
    induction f using ContinuousMap.induction_on_of_compact with
    | const z =>
      change C * A (algebraMap ℂ _ z) = B (algebraMap ℂ _ z) * C
      rw [AlgHomClass.commutes, AlgHomClass.commutes, Algebra.commutes]
    | id => simpa only [hCoordA, hCoordB] using hCoord
    | star_id =>
      simpa only [map_star, hCoordA, hCoordB, (overlap_selfAdjoint X Z hX hZ).star_eq,
        (overlap_selfAdjoint X' Z' hX' hZ').star_eq] using hCoord
    | add f g hf hg => simp only [map_add, mul_add, add_mul, hf, hg]
    | mul f g hf hg => rw [map_mul, map_mul, ← mul_assoc, hf, mul_assoc, hg, ← mul_assoc]
    | frequently _ hf =>
      have hClosed : IsClosed {g : C(Disk, ℂ) | C * A g = B g * C} :=
        isClosed_eq (continuous_const.mul (overlapDiskHom_continuous X Z hX hZ))
          ((overlapDiskHom_continuous X' Z' hX' hZ').mul continuous_const)
      exact hClosed.mem_of_frequently_of_tendsto hf tendsto_id
  have hRoot : C * (overlapResolution X Z hX hZ).bounded (overlapInverseRoot a) =
      (overlapResolution X' Z' hX' hZ').bounded (overlapInverseRoot a) * C := by
    apply ContinuousLinearMap.ext
    intro v
    have hl := (C.continuous.tendsto _).comp (overlapDiskHom_tendsto X Z hX hZ ha v)
    have hr := overlapDiskHom_tendsto X' Z' hX' hZ' ha (C v)
    exact tendsto_nhds_unique_of_forall hl hr fun n =>
      DFunLike.congr_fun (hCont (fitTest a ha n)) v
  unfold fittedPartial
  rw [← mul_assoc C, ← mul_assoc C, hCZ, mul_assoc Z', hCX]
  simp only [mul_assoc, hRoot]

/-- Intertwining the two input projections by a self-adjoint operator
intertwines both parts of the exact overlap polar. -/
theorem fittedPolar_intertwines (X Z X' Z' : Op H)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hX' : CellFrame.IsProjection X') (hZ' : CellFrame.IsProjection Z') (C : Op H)
    (hC : IsSelfAdjoint C) (hCX : C * X = X' * C) (hCZ : C * Z = Z' * C)
    {a : ℝ} (ha : 0 < a) :
    C * goodOverlap X Z hX hZ a = goodOverlap X' Z' hX' hZ' a * C ∧
      C * fittedPartial X Z hX hZ a = fittedPartial X' Z' hX' hZ' a * C := by
  have hL := fittedPartial_intertwines X Z X' Z' hX hZ hX' hZ' C hCX hCZ ha
  have hCX' : C * X' = X * C := by
    simpa only [star_mul, hC.star_eq, hX.1.star_eq, hX'.1.star_eq] using (congrArg star hCX).symm
  have hCZ' : C * Z' = Z * C := by
    simpa only [star_mul, hC.star_eq, hZ.1.star_eq, hZ'.1.star_eq] using (congrArg star hCZ).symm
  have hL' := fittedPartial_intertwines X' Z' X Z hX' hZ' hX hZ C hCX' hCZ' ha
  have hAdj : C * (fittedPartial X Z hX hZ a).adjoint =
      (fittedPartial X' Z' hX' hZ' a).adjoint * C := by
    change C * star (fittedPartial X Z hX hZ a) = star (fittedPartial X' Z' hX' hZ' a) * C
    simpa only [star_mul, hC.star_eq] using (congrArg star hL').symm
  refine ⟨?_, hL⟩
  rw [← fittedPartial_initial X Z hX hZ ha, ← fittedPartial_initial X' Z' hX' hZ' ha,
    ← mul_assoc C, hAdj, mul_assoc, hL, ← mul_assoc]

/-- Restricting the full overlap polar to one class gives its
reserve-excluded polar plus the identity on the common reserve. -/
theorem fieldPolarClass (X Z D R Q F : Op internalFibreHilbert)
    (hX : CellFrame.IsProjection X) (hZ : CellFrame.IsProjection Z)
    (hD : IsStarProjection D) {a : ℝ} (hp : FourReserveCellPolar (D * X) (D * Z) R Q F a)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    D * goodOverlap X Z hX hZ a = R + Q ∧
      D * fittedPartial X Z hX hZ a = R + F := by
  have hDX : Commute D X :=
    (IsSelfAdjoint.commute_iff hD.isSelfAdjoint hX.1).mpr hp.trialProjection.isSelfAdjoint
  have hDZ : Commute D Z :=
    (IsSelfAdjoint.commute_iff hD.isSelfAdjoint hZ.1).mpr hp.freeProjection.isSelfAdjoint
  have hDR : D * R = R := by
    calc
      D * R = D * ((D * X) * R) := congrArg (D * ·) hp.trialReserve.symm
      _ = D * D * X * R := by simp only [mul_assoc]
      _ = R := by rw [hD.isIdempotentElem.eq, hp.trialReserve]
  have hXR : X * R = R := by
    rw [← hDR, ← mul_assoc, ← hDX.eq, mul_assoc D, hDR]
    exact hp.trialReserve
  have hZR : Z * R = R := by
    rw [← hDR, ← mul_assoc, ← hDZ.eq, mul_assoc D, hDR]
    exact hp.freeReserve
  have hRX : Commute R X := by
    rw [commute_iff_eq, hXR]
    simpa only [star_mul, hX.1.star_eq, hp.reserveProjection.isSelfAdjoint.star_eq] using congrArg star hXR
  have hRZ : Commute R Z := by
    rw [commute_iff_eq, hZR]
    simpa only [star_mul, hZ.1.star_eq, hp.reserveProjection.isSelfAdjoint.star_eq] using congrArg star hZR
  let C := D - R
  have hC : IsStarProjection C := hp.reserveProjection.sub_of_mul_eq_right hD hDR
  let X' := D * X - R
  let Z' := D * Z - R
  let hX' : CellFrame.IsProjection X' :=
    reserveExcludedProjection hp.trialProjection hp.reserveProjection hp.trialReserve
  let hZ' : CellFrame.IsProjection Z' :=
    reserveExcludedProjection hp.freeProjection hp.reserveProjection hp.freeReserve
  have hCX : C * X = X' := by simp only [C, X', sub_mul, hRX.eq, hXR]
  have hCZ : C * Z = Z' := by simp only [C, Z', sub_mul, hRZ.eq, hZR]
  have hXC := hDX.sub_left hRX
  have hZC := hDZ.sub_left hRZ
  have hX'C : X' * C = X' := by
    rw [← hCX, mul_assoc, ← hXC.eq, ← mul_assoc, hC.isIdempotentElem.eq]
  have hZ'C : Z' * C = Z' := by
    rw [← hCZ, mul_assoc, ← hZC.eq, ← mul_assoc, hC.isIdempotentElem.eq]
  have hC' := fittedPolar_intertwines X Z X' Z' hX hZ hX' hZ' C hC.isSelfAdjoint
    (hCX.trans hX'C.symm) (hCZ.trans hZ'C.symm) ha.1
  have hqEq : Q = goodOverlap X' Z' hX' hZ' a := hp.retained
  have hfEq : F = fittedPartial X' Z' hX' hZ' a := hp.polar
  have hCX' : C * X' = X' := by rw [← hCX, ← mul_assoc, hC.isIdempotentElem.eq]
  have hCq : C * Q = Q := by
    have hXq : X' * Q = Q := by
      rw [hqEq]
      exact fittedOverlap_source X' Z' hX' hZ' ha.1
    calc
      C * Q = C * (X' * Q) := congrArg (C * ·) hXq.symm
      _ = Q := by rw [← mul_assoc, hCX', hXq]
  have hQc : Q * C = Q := by
    have hQ : IsSelfAdjoint Q := by
      rw [hqEq]
      exact (goodOverlap_projection X' Z' hX' hZ' a).1
    simpa only [star_mul, hC.isSelfAdjoint.star_eq, hQ.star_eq] using congrArg star hCq
  have hFq : F * Q = F :=
    (congrArg₂ (· * ·) hfEq hqEq).trans
      (((fittedPartial_spaces X' Z' hX' hZ' ha.1).1).trans hfEq.symm)
  have hFc : F * C = F := by
    calc
      F * C = (F * Q) * C := congrArg (· * C) hFq.symm
      _ = F := by rw [mul_assoc, hQc, hFq]
  have hCcut : C * goodOverlap X Z hX hZ a = Q := by
    rw [hC'.1, ← hqEq, hQc]
  have hCpolar : C * fittedPartial X Z hX hZ a = F := by
    rw [hC'.2, ← hfEq, hFc]
  obtain ⟨K, _, hK⟩ := fittedPartial_defects_on_full_space X Z hX hZ ha
  have hReserve (T : Op internalFibreHilbert)
      (hT : ∀ u, ‖X u - T u‖ ≤ K * ‖X u - Z u‖) : T * R = R := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := hT (R v)
    have hx : X (R v) = R v := DFunLike.congr_fun hXR v
    have hz : Z (R v) = R v := DFunLike.congr_fun hZR v
    rw [hx, hz, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hv
    exact hv.symm
  have hRcut := hReserve (goodOverlap X Z hX hZ a) (fun u => (hK u).1)
  have hRpolar := hReserve (fittedPartial X Z hX hZ a) (fun u => (hK u).2)
  have hComm := fittedPartial_commutes_class X Z hX hZ R hp.reserveProjection hRX.symm hRZ.symm ha.1
  have hDsplit : D = R + C := by dsimp only [C]; abel
  constructor
  · rw [hDsplit, add_mul, ← hComm.1.eq, hRcut, hCcut]
  · rw [hDsplit, add_mul, ← hComm.2.eq, hRpolar, hCpolar]

end QG.Scalar.Scattering
