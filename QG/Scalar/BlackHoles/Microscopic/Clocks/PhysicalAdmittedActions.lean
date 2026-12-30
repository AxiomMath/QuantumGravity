import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalPreplacementAction
import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
import QG.Canonical.BlackHoles.EmissionCovariance

/-! Covariance of the actual admitted read from the original live-slice placements. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPreplacementAction

open QG.Canonical.BH.IdleLaw (Live Table Feed PolygonRead)
open PhysicalFrozenChart (frozenInputProjection frozenInputProjection_project)
open OpeningInactiveStore (ReleasedRead)
open private momentumCut momentum_mate from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B}
  {reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj}
  {b : Radius} {p : Body.Calibration b} {T : Table B}
  {feed : ∀ s : Live B, Feed p (T.atKey s)} {IZ : Iso x.H x.H}
  {copies : ∀ s : Live B, EmissionSpace.Copies p (T.atKey s).initial
    (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ}
  {image : ∀ s : Live B, PolygonRead (T.atKey s)}
  (K : SlicePlacements reads copies image)
  (apart : Pairwise fun s t => (image s).focus * (image t).focus = 0)

private abbrev M := RowMate.mateOp x.θ.boundary.symmetry

/-- Reduction of the original positive key slice and equivariance of the
literal placement on its full multiplicity. -/
structure SliceIntertwines (D : Op x.H) : Prop where
  slice : ∀ s : Live B, Commute (frozenInputProjection reads s) D
  put : ∀ (s : Live B) (u : x.H.E), frozenInputProjection reads s u = u →
    K.put s (D u) = D (K.put s u)

/-- The actual released event and positive late block supply the reduction
required by the key-slice input. -/
theorem frozenSlice_commutes {D : Op x.H}
    (spectral : ∀ s : Live B, Commute
      ((OpeningInstallation.resolution reads s.val.1).P (PhysicalEmissionAction.keyEvent s)) D)
    (positive : ∀ j, Commute (signedLateProjection B true j) D) (s : Live B) :
    Commute (frozenInputProjection reads s) D := by
  rw [← keyProjection_self reads s]
  exact (spectral s).mul_left (positive s.val.1)

private theorem output_commutes {D : Op x.H} (A : SliceIntertwines K D)
    (j : ℕ) (s : Live B) (v : x.H.E) :
    output K j s (D v) = D (output K j s v) := by
  by_cases hj : j = s.val.1
  · rw [hj]
    change K.put s (keyProjection reads s.val.1 s (D v)) =
      D (K.put s (keyProjection reads s.val.1 s v))
    rw [keyProjection_self]
    exact (congrArg (K.put s) (DFunLike.congr_fun (A.slice s).eq v)).trans
      (A.put s _ (DFunLike.congr_fun (frozenInputProjection_project reads s).isIdempotentElem.eq v))
  · unfold output
    rw [keyProjection_zero reads s hj, mul_zero, zero_apply, zero_apply, map_zero]

private theorem output_positive (j : ℕ) (s : Live B) (v : x.H.E) :
    output K j s (signedLateProjection B true j v) = output K j s v := by
  change K.put s ((OpeningInstallation.resolution reads j).P (PhysicalEmissionAction.keyEvent s)
    (signedLateProjection B true j (signedLateProjection B true j v))) =
    K.put s ((OpeningInstallation.resolution reads j).P (PhysicalEmissionAction.keyEvent s)
      (signedLateProjection B true j v))
  rw [show signedLateProjection B true j (signedLateProjection B true j v) =
    signedLateProjection B true j v from DFunLike.congr_fun (signedLateProjection_project B true j).2 v]

private theorem positive_hasSum (j : ℕ) (v : x.H.E) :
    HasSum (fun s => output K j s v)
      (PhysicalAdmittedRead.positive (positiveRead K apart) j v) := by
  change HasSum (fun s => output K j s v) (∑' s, output K j s (signedLateProjection B true j v))
  exact ((output_hasSum K apart j (signedLateProjection B true j v)).1).congr_fun
    (fun s => (output_positive K j s v).symm)

/-- Intertwine through the convergent sum of literal slice placements. -/
theorem positive_commutes {D : Op x.H} (A : SliceIntertwines K D) (j : ℕ) :
    Function.Commute (PhysicalAdmittedRead.positive (positiveRead K apart) j) D := by
  intro v
  exact (positive_hasSum K apart j (D v)).unique
    (((positive_hasSum K apart j v).mapL D).congr_fun fun s => output_commutes K A j s v)

private theorem signed_commutes {D D' : Op x.H} (A : SliceIntertwines K D)
    (A' : SliceIntertwines K D')
    (hMate : Function.Semiconj (M (x := x)) D D')
    (hMate' : Function.Semiconj (M (x := x)) D' D) (j : ℕ) :
    Function.Commute (PhysicalAdmittedRead.signed (positiveRead K apart) j) D := by
  intro v
  rw [PhysicalAdmittedRead.signed_apply, PhysicalAdmittedRead.signed_apply, map_add,
    positive_commutes K apart A j v, hMate v, positive_commutes K apart A' j (M v), hMate']

/-- The three linear action suppliers on the original placements. The
reverse half is determined from the original positive sum and the mate. -/
structure PlacementActions : Prop where
  momentum : ∀ U : Set Space3, MeasurableSet U → SliceIntertwines K (x.F.charge.P (Prod.snd ⁻¹' U))
  scalar : SliceIntertwines K (unitaryOp x.θ.boundary.symmetry.sign)
  rotation : ∀ L : Lorentz, L.L (1, 0) = (1, 0) → SliceIntertwines K (unitaryOp (x.F.boost L))

/-- The signed column is covariant for the physical actions. On the
reflected term the momentum cut is taken at the reversed event. -/
theorem signed_covariance (A : PlacementActions K) (j : ℕ) :
    EmissionCovariance.Data (x := x) (PhysicalAdmittedRead.signed (positiveRead K apart) j) where
  momentum U hU := by
    let U' := (fun q : Space3 => -q) ⁻¹' U
    have hU' : MeasurableSet U' := measurable_neg hU
    have hflip : (fun q : Space3 => -q) ⁻¹' U' = U := by
      ext q
      change - -q ∈ U ↔ q ∈ U
      rw [neg_neg]
    have hm : Function.Semiconj (M (x := x)) (momentumCut (x := x) U') (momentumCut (x := x) U) := by
      have h := momentum_mate (x := x) (U := U') hU'
      rw [hflip] at h
      exact h
    exact ContinuousLinearMap.ext
      (signed_commutes K apart (A.momentum U hU) (A.momentum U' hU') (momentum_mate hU) hm j)
  scalar :=
    signed_commutes K apart A.scalar A.scalar (RowSign.mate_sign x) (RowSign.mate_sign x) j
  mate := PhysicalAdmittedRead.signed_mate (positiveRead K apart) j
  rotation L hL :=
    signed_commutes K apart (A.rotation L hL) (A.rotation L hL)
      (BindingSourceMate.rotation x L hL) (BindingSourceMate.rotation x L hL) j

end QG.Scalar.Microscopic.PhysicalPreplacementAction
