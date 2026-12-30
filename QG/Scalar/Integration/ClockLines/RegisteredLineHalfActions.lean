import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairs
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineTranslationCut
import QG.Scalar.Integration.ClockLines.RegisteredPutAdjoint

/-! Physical angular actions of the positive line projection before installation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson Recognition
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Microscopic.PhysicalClockResolution (AngularActions)
open private transportProjection transportProjection_project from QG.Scalar.BlackHoles.Binding.Occupation.ReachedAppliedAssembly
open private entry_adjoint from QG.Scalar.Integration.Placement.RegisteredBlockHalves
open private commute_iff_invariant_both momentum_factors rowMomentum_eq
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningPhysicalReduction
open private boost_adjoint from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
set_option quotPrecheck false

variable {c : Constants} {Z : RegisteredClockBlocks} {j : ℕ} {μ : Measure Front.Fine}

local notation "X" => (elementaryInputs c).witness

/-- The positive line cut restricts only the line vector. The pure-pair
actions therefore reduce the positive projection and give the charge,
sign and rotation commutations after inverse placement. -/
theorem LinePairs.halfActions
    {P : LineFlights X Z.s} {f : completedHilbert.E → ReleaseIndex → completedHilbert.E}
    (L : Z.LinePairs j μ P f) (hj : Z.s.floor ≤ j) (V : FactorMap (elementaryBoundary c)) :
    AngularActions (x := X) (Z.half V.map true j) := by
  let W := (Z.put j).toContinuousLinearMap
  let C := Z.halfCut true j
  let Q := transportProjection (Z.put j) C
  let A := W.comp C
  have hC : IsStarProjection C := Z.halfCut_project true j
  have hQ : Body.project Q := by
    have h := transportProjection_project (Z.put j) hC
    exact ⟨h.isSelfAdjoint, h.isIdempotentElem.eq⟩
  have hReduced (T : Op completedHilbert)
      (hPair : ∀ (u : completedHilbert.E) (a : Z.line.H.E), ∃ z,
        T (Z.put j ((Z.join j).pair u a)) = Z.put j ((Z.join j).pair z a)) :
      ∀ v, Q (T (Q v)) = T (Q v) := by
    have hFix : Q.comp (T.comp A) = T.comp A := by
      apply ContinuousLinearMap.ext_on (Z.join j).full
      rintro _ ⟨u, a, rfl⟩
      let E := Z.line.X.P (Ioi (3 * Δ Z.s j))
      have hCut (v : completedHilbert.E) :
          A ((Z.join j).pair v a) = Z.put j ((Z.join j).pair v (E a)) := by
        change Z.put j ((Z.join j).right.pull E ((Z.join j).pair v a)) = _
        rw [(Z.join j).second]
      obtain ⟨z, hz⟩ := hPair u (E a)
      change Q (T (A ((Z.join j).pair u a))) = T (A ((Z.join j).pair u a))
      rw [hCut u, hz, ← hCut z]
      change W (C (W.adjoint (W (C ((Z.join j).pair z a))))) = W (C ((Z.join j).pair z a))
      rw [show ∀ w, W.adjoint (W w) = w from adjointIso (Z.put j)]
      exact congrArg W (DFunLike.congr_fun hC.isIdempotentElem.eq ((Z.join j).pair z a))
    exact fun v => DFunLike.congr_fun hFix (W.adjoint v)
  have hShift (Y : Space3) := hReduced (translate X Y) fun u a => by
    obtain ⟨z, hz, _⟩ := L.shift Y u
    exact ⟨z, hz a⟩
  have hTranslate (Y : Space3) : Commute (translate X Y) Q := by
    have hAdj : (translate X Y : Op completedHilbert).adjoint = translate X (-Y) :=
      lineTranslate_adjoint X Y
    exact (commute_iff_invariant_both _ _ hQ).2 ⟨hShift Y, hAdj.symm ▸ hShift (-Y)⟩
  let S := unitaryOp (X).θ.boundary.symmetry.sign
  have hScalar := hReduced S fun u a => by
    obtain ⟨z, hz, _⟩ := L.scalar u
    exact ⟨z, hz a⟩
  have hSignAdj : S.adjoint = S := (QG.Scalar.Binding.RowSign.sign_selfAdjoint _).adjoint_eq
  have hRotate (R : Lorentz) (hR : R.L (1, 0) = (1, 0)) :=
    hReduced (unitaryOp ((X).F.boost R)) fun u a => by
      obtain ⟨z, hz, _⟩ := L.rotation R hR u
      exact ⟨z, hz a⟩
  have hPlaced (v : completedHilbert.E) :
      Z.half V.map true j v = V.map.symm (Q (V.map v)) := by
    change (if Z.s.floor ≤ j then transportProjection (Z.entry V.map j) C
      else (0 : Op completedHilbert)) v = _
    rw [ite_eq_left hj]
    exact congrArg (fun w => Z.entry V.map j (C w)) (entry_adjoint Z V.map j v)
  have hTransfer (T : Op completedHilbert) (hRaw : Commute Q T)
      (hForward : Function.Commute V.map T) (hBackward : Function.Commute V.map.symm T) :
      Commute (Z.half V.map true j) T := by
    apply ContinuousLinearMap.ext
    intro v
    change Z.half V.map true j (T v) = T (Z.half V.map true j v)
    rw [hPlaced, hPlaced, hForward v, ← hBackward (Q (V.map v))]
    exact congrArg V.map.symm (DFunLike.congr_fun hRaw.eq (V.map v))
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    let U' := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
    have hU' : MeasurableSet U' := (measurable_const_smul (c.hbar / c.length)) hU
    have hRaw := (lineTranslation_cut X Q hTranslate U' hU').symm
    rw [rowMomentum_eq (x := X) U] at hRaw
    exact hTransfer _ hRaw (momentum_factors (x := X) U hU V.map V.symmetry)
      (momentum_factors (x := X) U hU V.map.symm V.inverse.symmetry)
  · have hRaw : Commute Q S :=
      ((commute_iff_invariant_both S _ hQ).2 ⟨hScalar, by rw [hSignAdj]; exact hScalar⟩).symm
    exact DFunLike.congr_fun
      (hTransfer S hRaw V.symmetry.2.1 V.inverse.symmetry.2.1).eq
  · intro R hR
    let G := unitaryOp ((X).F.boost R)
    have hRaw : Commute Q G := ((commute_iff_invariant_both G _ hQ).2
      ⟨hRotate R hR, by
        change ∀ v, Q ((unitaryOp ((X).F.boost R)).adjoint (Q v)) = _
        rw [boost_adjoint (x := X) R]
        exact hRotate _ (vacancyInverse_rest R hR)⟩).symm
    exact DFunLike.congr_fun
      (hTransfer G hRaw (V.symmetry.2.2.2.2 R hR) (V.inverse.symmetry.2.2.2.2 R hR)).eq

end QG.Scalar.Integration.RegisteredClockBlocks
