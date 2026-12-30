import QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral
import QG.Canonical.BlackHoles.ClockChart

/-! The two geometric halves of the full late projection and the
original-band refinement in the same physical coordinates. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic

open private lateIso lateIso_adjoint lineLate lineLate_measurable lateLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private boundedAdd from QG.Spectral.Continuous

private theorem clockProjection_mul {H : Hilbert} {P Q : Op H}
    (hP : Body.project P) (hQ : Body.project Q) (h : Commute P Q) :
    Body.project (P * Q) := by
  refine ⟨?_, ?_⟩
  · change star (P * Q) = P * Q
    rw [star_mul, hP.1.star_eq, hQ.1.star_eq, h.eq]
  · rw [h.symm.mul_mul_mul_comm P Q, hP.2, hQ.2]

private theorem spectrumProject {H : Hilbert} {X : Type} [MeasurableSpace X]
    (A : Spectral H X) {S : Set X} (hS : MeasurableSet S) : Body.project (A.P S) :=
  ⟨A.symm S hS, by rw [← A.inter S S hS hS, inter_self]⟩

private theorem clockBandProject {c : Constants} {x : Realized c} {J : ℝ}
    {s : Schedule} (d : Canonical.BH.Compression x J s) (j : ℕ) : Body.project (Canonical.BH.bandProject d j) :=
  clockProjection_mul (spectrumProject d.C measurableSet_Icc) ⟨d.projected.1, d.projected.2.1⟩
    (d.form.2.2.1 _ measurableSet_Icc).symm

private theorem pullRightProject {H K L : Hilbert} (G : Split H K L) {P : Op K}
    (hP : Body.project P) : Body.project (G.right.pull P) := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, ?_⟩
  · rw [← QG.Witness.pullAdjoint, hP.1.adjoint_eq]
  · apply onTotal (QG.Witness.pairTotal G)
    rintro ⟨u, v⟩
    have h := DFunLike.congr_fun hP.2 v
    simp only [mul_apply_eq_comp, Split.second] at h ⊢
    change G.pair u (P (P v)) = G.pair u (P v)
    rw [h]

private theorem pullLeftProject {H K L : Hilbert} (G : Split H K L) {P : Op H}
    (hP : Body.project P) : Body.project (G.left.pull P) := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, ?_⟩
  · rw [← QG.Witness.pullAdjoint, hP.1.adjoint_eq]
  · apply onTotal (QG.Witness.pairTotal G)
    rintro ⟨u, v⟩
    have h := DFunLike.congr_fun hP.2 u
    simp only [mul_apply_eq_comp, Split.first] at h ⊢
    change G.pair (P (P u)) v = G.pair (P u) v
    rw [h]

private theorem pullLegsCommute {H K L : Hilbert} (G : Split H K L) (P : Op K) (Q : Op H) :
    Commute (G.right.pull P) (G.left.pull Q) := by
  show G.right.pull P * G.left.pull Q = G.left.pull Q * G.right.pull P
  apply onTotal (QG.Witness.pairTotal G)
  rintro ⟨u, v⟩
  simp only [mul_apply_eq_comp, Split.first, Split.second]

private theorem transportProject {H K : Hilbert} (V : Iso H K) {P : Op H}
    (hP : Body.project P) :
    Body.project (V.toContinuousLinearMap ∘L P ∘L V.toContinuousLinearMap.adjoint) := by
  let U := V.toContinuousLinearMap
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mpr ?_, ?_⟩
  · simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hP.1.adjoint_eq, ContinuousLinearMap.comp_assoc]
  · ext v
    change U (P (U.adjoint (U (P (U.adjoint v))))) = U (P (U.adjoint v))
    rw [show U.adjoint (U (P (U.adjoint v))) = P (U.adjoint v) from adjointIso V _, show P (P (U.adjoint v)) = P (U.adjoint v) from
      DFunLike.congr_fun hP.2 (U.adjoint v)]

private theorem zeroProject {H : Hilbert} : Body.project (0 : Op H) :=
  ⟨by simp [IsSelfAdjoint], by simp⟩

variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {F : Barrier} {f : Factors x}
variable (B : QG.Canonical.BH.System w f J F)

private def appliedBlockProjection (j : ℕ) (P : Op (B.clock.H j)) : Op x.H :=
  if B.clock.s.floor ≤ j then
    (lateIso B.clock j).toContinuousLinearMap ∘L P ∘L
      (lateIso B.clock j).toContinuousLinearMap.adjoint
  else 0

private def signedLeg (positive : Bool) (j : ℕ) : Op (B.clock.H j) :=
  let S := if positive then Ioi (3 * Δ B.clock.s j) else Iio (-(3 * Δ B.clock.s j))
  (B.clock.join j).right.pull (B.clock.line.X.P S)

/-- A single geometric half, with all the multiplicity used by the
full late projection, and the same binding / placement coordinates. -/
def signedLateProjection (positive : Bool) (j : ℕ) : Op x.H :=
  appliedBlockProjection B j (signedLeg B positive j)

/-- Refine the positive half by the original mass window on the left leg. -/
def initialLateProjection (j : ℕ) : Op x.H :=
  appliedBlockProjection B j (QG.Canonical.BH.IdleLaw.originalProjection B j)

theorem signedLateProjection_project (positive : Bool) (j : ℕ) :
    Body.project (signedLateProjection B positive j) := by
  unfold signedLateProjection appliedBlockProjection
  split
  · apply transportProject
    apply pullRightProject
    cases positive
    · exact spectrumProject _ measurableSet_Iio
    · exact spectrumProject _ measurableSet_Ioi
  · exact zeroProject

theorem initialLateProjection_project (j : ℕ) : Body.project (initialLateProjection B j) := by
  unfold initialLateProjection appliedBlockProjection
  split
  · apply transportProject
    unfold QG.Canonical.BH.IdleLaw.originalProjection
    exact clockProjection_mul (pullRightProject _ (spectrumProject _ measurableSet_Ioi))
      (pullLeftProject _ (clockBandProject _ _)) (pullLegsCommute _ _ _)
  · exact zeroProject

theorem initialLateProjection_positive (j : ℕ) :
    signedLateProjection B true j * initialLateProjection B j = initialLateProjection B j := by
  classical
  by_cases h : B.clock.s.floor ≤ j
  · let P := signedLeg B true j
    let L := (B.clock.join j).left.pull (Canonical.BH.bandProject B.clock.data j)
    let V := (lateIso B.clock j).toContinuousLinearMap
    have hP : Body.project P := pullRightProject _ (spectrumProject _ measurableSet_Ioi)
    simp only [signedLateProjection, initialLateProjection, appliedBlockProjection, ite_eq_left h]
    ext v
    change V (P (V.adjoint (V (P (L (V.adjoint v)))))) = V (P (L (V.adjoint v)))
    rw [show V.adjoint (V (P (L (V.adjoint v)))) = P (L (V.adjoint v)) from
      adjointIso (lateIso B.clock j) _, show P (P (L (V.adjoint v))) = P (L (V.adjoint v)) from
      DFunLike.congr_fun hP.2 _]
  · simp [signedLateProjection, initialLateProjection, appliedBlockProjection, h]

theorem initialLateProjection_source {j : ℕ} (hj : B.clock.s.floor ≤ j) (v : x.H.E) :
    initialLateProjection B j (ScalarModel.BH.IdleLaw.lateInput f v) =
      f.binding.symm (f.placement.symm (QG.Canonical.BH.IdleLaw.clockSector B j v)) := by
  simp only [initialLateProjection, appliedBlockProjection, ite_eq_left hj, ContinuousLinearMap.comp_apply]
  change lateIso B.clock j (QG.Canonical.BH.IdleLaw.originalProjection B j
    ((lateIso B.clock j).toContinuousLinearMap.adjoint (ScalarModel.BH.IdleLaw.lateInput f v))) = _
  rw [lateIso_adjoint]
  simp only [ScalarModel.BH.IdleLaw.lateInput, LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem halfThreshold_nonnegative (j : ℕ) : 0 ≤ 3 * Δ B.clock.s j := by
  have hh := (B.clock.s.slow B.clock.s.h (by simp)).2.2 j
  unfold Δ clockSpeed gain r
  positivity

private theorem lineLate_halfSum (j : ℕ) :
    B.clock.line.X.P (lineLate B.clock j) =
      B.clock.line.X.P (Ioi (3 * Δ B.clock.s j)) +
      B.clock.line.X.P (Iio (-(3 * Δ B.clock.s j))) := by
  let a := 3 * Δ B.clock.s j
  have ha : 0 ≤ a := halfThreshold_nonnegative B j
  have hI : ind (lineLate B.clock j) = ind (Ioi a) + ind (Iio (-a)) := by
    funext u
    change ind {u : ℝ | a < |u|} u = _
    by_cases hp : u ∈ Ioi a
    · have hpu : a < u := hp
      have hn : u ∉ Iio (-a) := by
        rw [mem_Iio]
        linarith
      have ht : u ∈ {u : ℝ | a < |u|} := by
        change a < |u|
        rw [abs_of_nonneg (by linarith)]
        exact hpu
      simp [ind, ht, hp, hn]
    · by_cases hn : u ∈ Iio (-a)
      · have hnu : u < -a := hn
        have ht : u ∈ {u : ℝ | a < |u|} := by
          change a < |u|
          rw [abs_of_nonpos (by linarith)]
          linarith
        simp [ind, ht, hp, hn]
      · have ht : u ∉ {u : ℝ | a < |u|} := by
          intro ht
          change a < |u| at ht
          by_cases hu : 0 ≤ u
          · rw [abs_of_nonneg hu] at ht
            exact hp ht
          · rw [abs_of_nonpos (le_of_not_ge hu)] at ht
            apply hn
            change u < -a
            linarith
        simp [ind, ht, hp, hn]
  let A := B.clock.line.X
  rw [← boundedInd A (lineLate_measurable B.clock j), ← boundedInd A measurableSet_Ioi,
    ← boundedInd A measurableSet_Iio, hI]
  exact ContinuousLinearMap.ext (boundedAdd A (indBB measurableSet_Ioi) (indBB measurableSet_Iio))

theorem lateProjection_halfSum (j : ℕ) :
    lateProjection B.clock j = signedLateProjection B true j + signedLateProjection B false j := by
  by_cases hj : B.clock.s.floor ≤ j
  · simp only [lateProjection, signedLateProjection, appliedBlockProjection, ite_eq_left hj]
    ext v
    rw [add_apply]
    simp [lateLeg, signedLeg, lineLate_halfSum B j, map_add]
  · simp [lateProjection, signedLateProjection, appliedBlockProjection, hj]

end QG.Scalar.Microscopic
