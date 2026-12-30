import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningInactiveStore
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockPhysicalReserveCuts

/-! The physical signed released projection in the same late clock. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition

namespace QG.Scalar.Microscopic.OpeningInactiveStore

open ClockAnalysisDilation (ClockLabel)
open ReleasedClockResolution
open QG.Scalar.Binding.RowMate (mateOp)
open private lateIso from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private appliedBlockProjection signedLeg halfThreshold_nonnegative from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev M := mateOp x.θ.boundary.symmetry

private theorem mate_twice (v : x.H.E) : M (M v) = v :=
  x.θ.boundary.symmetry.involutive v

private theorem mate_inner (v u : x.H.E) : ⟪M v, M u⟫_ℂ = conj ⟪v,u⟫_ℂ :=
  x.θ.boundary.symmetry.anti v u

private def mateConjugate (T : Op x.H) : Op x.H :=
  M ∘SL T ∘SL M

private theorem mateConjugate_apply (T : Op x.H) (v : x.H.E) :
    mateConjugate T v = M (T (M v)) := rfl

private theorem mateConjugate_adj (T : Op x.H) :
    (mateConjugate T).adjoint = mateConjugate T.adjoint := by
  ext v
  apply ext_inner_right ℂ
  intro u
  rw [(mateConjugate T).adjoint_inner_left, mateConjugate_apply, mateConjugate_apply]
  calc
    ⟪v, M (T (M u))⟫_ℂ = conj ⟪M v, T (M u)⟫_ℂ := by
      rw [← mate_inner (M v), mate_twice]
    _ = conj ⟪T.adjoint (M v), M u⟫_ℂ := by rw [T.adjoint_inner_left]
    _ = ⟪M (T.adjoint (M v)), u⟫_ℂ := by
      rw [← mate_inner (T.adjoint (M v)) (M u), mate_twice]

private theorem starProject_conjugate {T : Op x.H} (hT : IsStarProjection T) :
    IsStarProjection (mateConjugate T) := by
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_⟩
  · ext v
    simp only [mul_apply_eq_comp, mateConjugate_apply, mate_twice]
    exact congrArg M (DFunLike.congr_fun hT.isIdempotentElem.eq (M v))
  · rw [mateConjugate_adj, hT.isSelfAdjoint.adjoint_eq]

/-- The positive released projection carries the original and first added
summands together. -/
def positiveReleasedProject (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) : Op x.H :=
  physicalNativeKeyCut a hj MeasurableSet.univ

theorem positiveReleasedProject_apply (v : x.H.E) :
    positiveReleasedProject a hj v = physicalReleased (ambientNativeLateRead a hj v) := by
  rw [positiveReleasedProject, physicalNativeKeyCut_apply]
  congr 1
  apply Subtype.ext
  change nativeMask a j MeasurableSet.univ _ = _
  apply Lp.ext
  filter_upwards [nativeMask_ae a j MeasurableSet.univ (ambientNativeLateRead a hj v).val] with p hp
  simpa only [preimage_univ, indicator_univ] using hp

private theorem positiveReleasedProject_star :
    IsStarProjection (positiveReleasedProject a hj) :=
  let h := physicalNativeKeyCut_project (a := a) (hj := hj) MeasurableSet.univ
  ⟨h.2, h.1⟩

private theorem positiveReleasedProject_onReleased (g : LateRange a hj) :
    positiveReleasedProject a hj (physicalReleased g) = physicalReleased g := by
  rw [positiveReleasedProject_apply, ambientNativeLateRead_released]

private theorem positiveReleasedProject_supported :
    signedLateProjection B true j * positiveReleasedProject a hj =
      positiveReleasedProject a hj := by
  ext v
  simp only [mul_apply_eq_comp, positiveReleasedProject_apply, physicalReleased_positive]

private theorem positiveReleasedProject_absorbed :
    positiveReleasedProject a hj * signedLateProjection B true j =
      positiveReleasedProject a hj := by
  have hp := congrArg star (positiveReleasedProject_supported (a := a) (hj := hj))
  rwa [star_mul, (positiveReleasedProject_star (a := a) (hj := hj)).isSelfAdjoint.star_eq,
    (signedLateProjection_project B true j).1.star_eq] at hp

private theorem signed_apart :
    signedLateProjection B false j * signedLateProjection B true j = 0 := by
  let A := B.clock.line.X
  let h := 3 * Δ B.clock.s j
  have hdis : Iio (-h) ∩ Ioi h = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hz₁ : z < -h := hz.1
    have hz₂ : h < z := hz.2
    have hp : 0 ≤ h := halfThreshold_nonnegative B j
    linarith
  have hprod : A.P (Iio (-h)) * A.P (Ioi h) = 0 := by
    rw [← A.inter _ _ measurableSet_Iio measurableSet_Ioi, hdis]
    ext u
    exact (lawZero A MeasurableSet.empty u).mp measure_empty
  have hright : signedLeg B false j * signedLeg B true j = 0 := by
    apply onTotal (QG.Witness.pairTotal (B.clock.join j))
    rintro ⟨u,t⟩
    simp only [signedLeg, Bool.false_eq_true, ite_false, ite_true, mul_apply_eq_comp,
      Split.second]
    change (B.clock.join j).pair u ((A.P (Iio (-h)) * A.P (Ioi h)) t) = 0
    rw [hprod, zero_apply]
    rw [← inner_self_eq_zero (𝕜 := ℂ), (B.clock.join j).inner]
    simp
  unfold signedLateProjection appliedBlockProjection
  by_cases hfloor : B.clock.s.floor ≤ j
  · simp only [ite_eq_left hfloor]
    ext v
    let V := (lateIso B.clock j).toContinuousLinearMap
    change V (signedLeg B false j (V.adjoint (V (signedLeg B true j (V.adjoint v))))) = 0
    rw [show V.adjoint (V (signedLeg B true j (V.adjoint v))) = _ from adjointIso (lateIso B.clock j) _]
    change V ((signedLeg B false j * signedLeg B true j) (V.adjoint v)) = 0
    rw [hright, zero_apply, map_zero]
  · simp [hfloor]

private theorem signed_apart' :
    signedLateProjection B true j * signedLateProjection B false j = 0 := by
  have hp := congrArg star (signed_apart (B := B) (j := j))
  rwa [star_mul, (signedLateProjection_project B true j).1.star_eq,
    (signedLateProjection_project B false j).1.star_eq, star_zero] at hp

private abbrev negativeReleasedProject (a : QG.Canonical.BH.Inputs B)
    (hj : B.clock.s.floor ≤ j) : Op x.H :=
  mateConjugate (positiveReleasedProject a hj)

private theorem negativeReleasedProject_star :
    IsStarProjection (negativeReleasedProject a hj) :=
  starProject_conjugate positiveReleasedProject_star

private theorem negativeReleasedProject_supported :
    signedLateProjection B false j * negativeReleasedProject a hj =
      negativeReleasedProject a hj := by
  ext v
  change signedLateProjection B false j (M (positiveReleasedProject a hj (M v))) = _
  have hm := PhysicalClockResolution.mate_positive B j (positiveReleasedProject a hj (M v))
  change M (signedLateProjection B true j (positiveReleasedProject a hj (M v))) = _ at hm
  exact hm.symm.trans (congrArg M (DFunLike.congr_fun positiveReleasedProject_supported (M v)))

private theorem negativeReleasedProject_absorbed :
    negativeReleasedProject a hj * signedLateProjection B false j =
      negativeReleasedProject a hj := by
  have hp := congrArg star (negativeReleasedProject_supported (a := a) (hj := hj))
  rwa [star_mul, (negativeReleasedProject_star (a := a) (hj := hj)).isSelfAdjoint.star_eq,
    (signedLateProjection_project B false j).1.star_eq] at hp

private theorem released_apart :
    positiveReleasedProject a hj * negativeReleasedProject a hj = 0 := by
  calc
    _ = (positiveReleasedProject a hj * signedLateProjection B true j) *
          (signedLateProjection B false j * negativeReleasedProject a hj) := by
          rw [positiveReleasedProject_absorbed, negativeReleasedProject_supported]
    _ = 0 := by rw [mul_assoc, ← mul_assoc (signedLateProjection B true j), signed_apart', zero_mul, mul_zero]

private theorem released_apart' :
    negativeReleasedProject a hj * positiveReleasedProject a hj = 0 := by
  have hp := congrArg star (released_apart (a := a) (hj := hj))
  rwa [star_mul, positiveReleasedProject_star.isSelfAdjoint.star_eq,
    negativeReleasedProject_star.isSelfAdjoint.star_eq, star_zero] at hp

/-- The released projection and its mate share the physical clock space. -/
def signedReleasedProject (a : QG.Canonical.BH.Inputs B) (hj : B.clock.s.floor ≤ j) : Op x.H :=
  positiveReleasedProject a hj + negativeReleasedProject a hj

theorem signedReleasedProject_star :
    IsStarProjection (signedReleasedProject a hj) := by
  refine ⟨?_, positiveReleasedProject_star.isSelfAdjoint.add negativeReleasedProject_star.isSelfAdjoint⟩
  show signedReleasedProject a hj * signedReleasedProject a hj = signedReleasedProject a hj
  unfold signedReleasedProject
  rw [add_mul, mul_add, mul_add, released_apart, released_apart', add_zero, zero_add,
    positiveReleasedProject_star.isIdempotentElem.eq, negativeReleasedProject_star.isIdempotentElem.eq]

theorem signedReleasedProject_mate (v : x.H.E) :
    signedReleasedProject a hj (M v) = M (signedReleasedProject a hj v) := by
  simp only [signedReleasedProject, add_apply, mateConjugate_apply, map_add, mate_twice, add_comm]

theorem signedReleasedProject_positive {v : x.H.E} (hv : signedLateProjection B true j v = v) :
    signedReleasedProject a hj v = physicalReleased (ambientNativeLateRead a hj v) := by
  have hzero : signedLateProjection B false j v = 0 := by
    have hp := DFunLike.congr_fun (signed_apart (B := B) (j := j)) v
    simpa only [mul_apply_eq_comp, hv, zero_apply] using hp
  have hn : negativeReleasedProject a hj v = 0 := by
    have hp := DFunLike.congr_fun (negativeReleasedProject_absorbed (a := a) (hj := hj)) v
    simpa only [mul_apply_eq_comp, hzero, map_zero, eq_comm] using hp
  simp only [signedReleasedProject, add_apply, hn, add_zero, positiveReleasedProject_apply]

theorem signedReleasedProject_onReleased (g : LateRange a hj) :
    signedReleasedProject a hj (physicalReleased g) = physicalReleased g := by
  rw [signedReleasedProject_positive (physicalReleased_positive g), ambientNativeLateRead_released]

/-- The whole released range suffices for reduction of the opening projection. The two
unused pieces enter only via its complement. -/
theorem signedReleasedProject_commutes (S : Spectral x.H ClockLabel)
    (hReleased : ∀ (E : Set ClockLabel) (hE : MeasurableSet E) (g : LateRange a hj),
      S.P E (physicalReleased g) = physicalReleased (lateMask hE g))
    (hMate : ∀ (E : Set ClockLabel), MeasurableSet E → ∀ v, S.P E (M v) = M (S.P E v))
    (E : Set ClockLabel) (hE : MeasurableSet E) :
    Commute (signedReleasedProject a hj) (S.P E) := by
  let Q := signedReleasedProject a hj
  let P := S.P E
  have h : Q * (P * Q) = P * Q := by
    ext v
    change Q (P ((positiveReleasedProject a hj + negativeReleasedProject a hj) v)) =
      P ((positiveReleasedProject a hj + negativeReleasedProject a hj) v)
    simp only [add_apply, positiveReleasedProject_apply, mateConjugate_apply, map_add]
    rw [hMate E hE]
    simp only [P, Q, hReleased E hE, signedReleasedProject_onReleased, signedReleasedProject_mate]
  have ht := congrArg star h
  have hq : star Q = Q := signedReleasedProject_star.isSelfAdjoint.star_eq
  have hp : star P = P := (S.symm E hE).star_eq
  rw [star_mul, star_mul, hq, hp, mul_assoc] at ht
  exact ht.symm.trans h

end QG.Scalar.Microscopic.OpeningInactiveStore
