import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPlacement

/-! The adjoint of the native released late read identifies its actual positive physical
block inside the installed coefficient chart. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.ReleasedClockResolution

open ClockAnalysisDilation (ClockLabel PhysicalCoordinates coefficientMeasure)
open PhysicalClockMateCuts (Coefficients)
open PhysicalClockAngularActions (positivePlace)
open private cut cutProject cut_commutes_left from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private appliedBlockProjection signedLeg clockProjection_mul pullLeftProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private incl from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} (hj : B.clock.s.floor ≤ j)

private abbrev negativePart : Op (B.clock.H j) := (B.clockEntry.reversal j hj).negativeJoined

/-- The covered positive part of the clock block before physical placement. -/
def releasedSource : Op (B.clock.H j) :=
  (1 - negativePart hj) * cut (B := B) j

private theorem nativeRead_initial_eq :
    QG.Canonical.ClockEntry.originalJoined B.clock j + (B.clockEntry.reversal j hj).positiveJoined =
      1 - negativePart hj :=
  eq_sub_of_add_eq (B.clockEntry.reversal j hj).joinedSum

theorem releasedSource_projection : Body.project (releasedSource hj) := by
  let K := B.clockEntry.reversal j hj
  have hN : Body.project (negativePart hj) :=
    pullLeftProject (B.clock.join j) K.negativeProjection
  have hA : IsStarProjection (1 - negativePart hj) :=
    (show IsStarProjection (negativePart hj) from ⟨hN.2, hN.1⟩).one_sub
  have hD := cutProject (B := B) j
  have hComm : Commute (cut (B := B) j) (1 - negativePart hj) :=
    (Commute.one_right _).sub_right (cut_commutes_left (B := B) j K.negative)
  exact clockProjection_mul ⟨hA.isSelfAdjoint, hA.isIdempotentElem.eq⟩
    ⟨hD.isSelfAdjoint, hD.isIdempotentElem.eq⟩ hComm.symm

variable (a)

theorem lateRead_norm (v : (B.clock.H j).E) : ‖lateRead a hj v‖ = ‖releasedSource hj v‖ := by
  change ‖(a.released.completed j hj).coefficient (cut (B := B) j v)‖ = _
  rw [(a.released.completed j hj).norm, nativeRead_initial_eq]
  rfl

theorem lateRead_adjoint_read :
    (lateRead a hj).adjoint ∘L lateRead a hj = releasedSource hj := by
  let R := lateRead a hj
  let Q := releasedSource hj
  have hQ := releasedSource_projection hj
  have hInner (v z : (B.clock.H j).E) : ⟪R v, R z⟫_ℂ = ⟪Q v, Q z⟫_ℂ := by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    simp only [← map_add, ← map_sub, ← map_smul]
    simp only [R, lateRead_norm a hj, Q]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro z
  change ⟪R.adjoint (R v), z⟫_ℂ = ⟪Q v, z⟫_ℂ
  rw [R.adjoint_inner_left, hInner, ← Q.adjoint_inner_left, hQ.1.adjoint_eq]
  exact congrArg (fun u : (B.clock.H j).E => ⟪u, z⟫_ℂ) (DFunLike.congr_fun hQ.2 v)

theorem lateRead_releasedSource (v : (B.clock.H j).E) :
    lateRead a hj (releasedSource hj v) = lateRead a hj v := by
  let Q := releasedSource hj
  have hQ := releasedSource_projection hj
  have hzero : Q (Q v - v) = 0 := by
    rw [map_sub, show Q (Q v) = Q v from DFunLike.congr_fun hQ.2 v, sub_self]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact norm_eq_zero.mp ((lateRead_norm a hj _).trans (by rw [hzero, norm_zero]))

variable {a hj}

theorem lateRead_adjoint_on_range (g : LateRange a hj) :
    lateRead a hj ((lateRead a hj).adjoint g.val) = g.val := by
  obtain ⟨v, hv⟩ := g.property
  change lateRead a hj v = g.val at hv
  rw [← hv]
  change lateRead a hj (((lateRead a hj).adjoint ∘L lateRead a hj) v) = _
  rw [lateRead_adjoint_read, lateRead_releasedSource]

theorem lateRead_adjoint_norm_on_range (g : LateRange a hj) :
    ‖(lateRead a hj).adjoint g.val‖ = ‖g.val‖ := by
  obtain ⟨v, hv⟩ := g.property
  change lateRead a hj v = g.val at hv
  rw [← hv, ← comp_apply, lateRead_adjoint_read, lateRead_norm]

private theorem lateRead_adjoint_cut (g : Native a j) :
    cut (B := B) j ((lateRead a hj).adjoint g) = (lateRead a hj).adjoint g := by
  unfold lateRead
  rw [adjoint_comp, (cutProject (B := B) j).isSelfAdjoint.adjoint_eq, comp_apply]
  exact DFunLike.congr_fun (cutProject (B := B) j).isIdempotentElem.eq _

/-- The actual positive field which has native late read (g). -/
def physicalReleased (g : LateRange a hj) : x.H.E :=
  lateIso B.clock j ((lateRead a hj).adjoint g.val)

theorem physicalReleased_positive (g : LateRange a hj) :
    signedLateProjection B true j (physicalReleased g) = physicalReleased g := by
  unfold signedLateProjection appliedBlockProjection
  rw [ite_eq_left hj]
  change lateIso B.clock j (cut (B := B) j ((lateIso B.clock j).toContinuousLinearMap.adjoint
    (lateIso B.clock j ((lateRead a hj).adjoint g.val)))) = _
  rw [adjointIso, lateRead_adjoint_cut]
  rfl

variable (C : PhysicalCoordinates B j)

/-- Read the actual installed chart on the native inverse, retaining the
original fibre coding in (C) and using its own coefficient measure. -/
def physicalCoefficients : LateRange a hj →ₗ[ℂ] Coefficients B j :=
  C.coordinates.toLinearEquiv.toLinearMap.comp
    (((incl C.place).adjoint.comp
      ((lateIso B.clock j).toContinuousLinearMap.comp (lateRead a hj).adjoint)).toLinearMap.comp
      (LateRange a hj).subtype)

theorem positivePlace_physicalCoefficients (g : LateRange a hj) :
    positivePlace B C (physicalCoefficients C g) = physicalReleased g := by
  exact (C.positive (physicalReleased g)).symm.trans (physicalReleased_positive g)

/-- Decode the installed coefficient and take the same released late
read. The result takes values in the actual native range. -/
def physicalRetraction : Coefficients B j →ₗ[ℂ] LateRange a hj :=
  ((lateRead a hj).toLinearMap.rangeRestrict).comp
    (((lateIso B.clock j).toContinuousLinearMap.adjoint.comp (incl C.place)).toLinearMap.comp
      C.coordinates.symm.toLinearEquiv.toLinearMap)

theorem physicalCoefficients_decode (g : LateRange a hj) :
    C.place (C.coordinates.symm (physicalCoefficients C g)) = physicalReleased g := by
  have he := positivePlace_physicalCoefficients C g
  have hh := congrArg (fun v => (incl C.place).adjoint v) he
  have hk : C.coordinates.symm (physicalCoefficients C g) = (incl C.place).adjoint (physicalReleased g) := by
    change C.coordinates.symm (C.coordinates ((incl C.place).adjoint (physicalReleased g))) = _
    exact C.coordinates.symm_apply_apply _
  rw [hk, ← hh]
  unfold positivePlace
  rw [adjointIso]
  exact he

theorem physicalRetraction_leftInverse :
    Function.LeftInverse (physicalRetraction (a := a) (hj := hj) C) (physicalCoefficients C) := by
  intro g
  apply Subtype.ext
  change lateRead a hj ((lateIso B.clock j).toContinuousLinearMap.adjoint
    (C.place (C.coordinates.symm (physicalCoefficients C g)))) = g.val
  rw [physicalCoefficients_decode, physicalReleased, adjointIso, lateRead_adjoint_on_range]

/-- The actual packed coefficient map retains the full native norm. -/
def physicalCoefficientEmbedding : LateRange a hj →ₗᵢ[ℂ] Coefficients B j where
  toLinearMap := physicalCoefficients C
  norm_map' g := by
    change ‖physicalCoefficients C g‖ = ‖g.val‖
    have he := congrArg norm (physicalCoefficients_decode C g)
    rwa [LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, physicalReleased,
      LinearIsometry.norm_map, lateRead_adjoint_norm_on_range] at he

theorem physicalRetraction_inner (g : LateRange a hj) (b : Coefficients B j) :
    ⟪physicalCoefficients C g, b⟫_ℂ = ⟪g, physicalRetraction C b⟫_ℂ := by
  let Y := C.coordinates.symm b
  let V := (lateIso B.clock j).toContinuousLinearMap
  let W := incl C.place
  let R := lateRead a hj
  change ⟪C.coordinates (W.adjoint (V (R.adjoint g.val))), b⟫_ℂ =
    ⟪g.val, R (V.adjoint (W Y))⟫_ℂ
  have h : C.coordinates Y = b := C.coordinates.apply_symm_apply b
  rw [← h, C.coordinates.inner_map_map, W.adjoint_inner_left, ← V.adjoint_inner_right,
    R.adjoint_inner_left]

theorem physicalRetraction_reserve_iff (b : Coefficients B j) :
    physicalRetraction (a := a) (hj := hj) C b = 0 ↔
      ∀ g : LateRange a hj, ⟪physicalCoefficients C g, b⟫_ℂ = 0 := by
  constructor
  · intro hb g
    rw [physicalRetraction_inner, hb, inner_zero_right]
  · intro hb
    have h := hb (physicalRetraction (a := a) (hj := hj) C b)
    rw [physicalRetraction_inner] at h
    change ⟪(physicalRetraction (a := a) (hj := hj) C b).val,
      (physicalRetraction (a := a) (hj := hj) C b).val⟫_ℂ = 0 at h
    apply Subtype.ext
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp h

/-- On the positive half, the orthogonal complement of the native read is exactly the
cutoff negative joined multiplicity of the clock entry, which remains in the unused store.
-/
theorem physicalRetraction_reserve_on_positive (b : Coefficients B j)
    (hb : signedLateProjection B true j (C.place (C.coordinates.symm b)) =
      C.place (C.coordinates.symm b)) :
    let v := (lateIso B.clock j).toContinuousLinearMap.adjoint (C.place (C.coordinates.symm b))
    physicalRetraction (a := a) (hj := hj) C b = 0 ↔
      (B.clockEntry.reversal j hj).negativeJoined v = v := by
  let z := C.place (C.coordinates.symm b)
  let V := (lateIso B.clock j).toContinuousLinearMap
  let v := V.adjoint z
  change physicalRetraction (a := a) (hj := hj) C b = 0 ↔ negativePart hj v = v
  have hcut : cut (B := B) j v = v := by
    unfold signedLateProjection appliedBlockProjection at hb
    rw [ite_eq_left hj] at hb
    change lateIso B.clock j (cut (B := B) j v) = z at hb
    have hh := congrArg (fun u => V.adjoint u) hb
    exact (adjointIso (lateIso B.clock j) _).symm.trans hh
  have hh : (physicalRetraction (a := a) (hj := hj) C b).val = lateRead a hj v := rfl
  rw [← Submodule.coe_eq_zero, hh, ← norm_eq_zero, lateRead_norm]
  change ‖(1 - negativePart hj) (cut (B := B) j v)‖ = 0 ↔ _
  rw [hcut, sub_apply, one_apply_eq_self, norm_eq_zero, sub_eq_zero, eq_comm]

/-- The concrete embedding and retraction supply the placement used by
the released resolution consumer. -/
def physicalPlacement : Placement (a := a) (hj := hj) C where
  coefficients := physicalCoefficients C
  retract := physicalRetraction C
  split := physicalRetraction_leftInverse C
  isometry := by
    intro g h
    change edist (positivePlace B C (physicalCoefficients C g))
      (positivePlace B C (physicalCoefficients C h)) = edist g h
    rw [positivePlace_physicalCoefficients, positivePlace_physicalCoefficients, edist_dist, edist_dist,
      dist_eq_norm, dist_eq_norm]
    congr 1
    change ‖lateIso B.clock j ((lateRead a hj).adjoint g.val) -
        lateIso B.clock j ((lateRead a hj).adjoint h.val)‖ = ‖g - h‖
    rw [← map_sub, LinearIsometry.norm_map, ← map_sub]
    exact lateRead_adjoint_norm_on_range (g-h)

end QG.Scalar.Microscopic.ReleasedClockResolution
