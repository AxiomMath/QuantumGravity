import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

/-! Reduction on the original placed clock and its native released range. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.Recognition
open scoped Classical

namespace QG.Scalar.Microscopic.OpeningPhysicalReduction

open ReleasedClockResolution OpeningInactiveStore
open PhysicalClockResolution (AngularActions)
open QG.Scalar.Binding.RowMate (mateOp)
open private lateIso lateLeg lateLeg_project from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private appliedBlockProjection transportProject signedLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private cut cutProject cut_commutes_left from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private momentumCut momentum_mate momentum_adjoint boost_adjoint
  from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions
open private applied_mate signed_leg_mate from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private mateConjugate mateConjugate_apply negativeReleasedProject
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningProjector

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {j : ℕ} {hj : B.clock.s.floor ≤ j}

private abbrev M := mateOp x.θ.boundary.symmetry

/-- The physical action preserves the image of the specified cut under
the original placement, before inverse placement and binding. -/
def PreservesPut (D : Canonical.BH.HighClock x f J) (j : ℕ)
    (T : Op x.H) (P : Op (D.H j)) : Prop :=
  ∀ u, ∃ z, T (D.put j (P u)) = D.put j (P z)

private theorem rowMomentum_eq (U : Set Space3) :
    QG.Scalar.Binding.RowMomentum.cut x
      ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U) = momentumCut U := by
  have hℓ : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  unfold QG.Scalar.Binding.RowMomentum.cut
  congr 1
  ext q
  change (c.hbar / c.length) • ((c.length / c.hbar) • q.2) ∈ U ↔ q.2 ∈ U
  rw [smul_smul, show c.hbar / c.length * (c.length / c.hbar) = 1 by
    field_simp [hℓ.ne', c.quantum.ne'], one_smul]

private theorem momentum_factors (U : Set Space3) (hU : MeasurableSet U)
    (G : Unitary x.H x.H) (hG : x.θ.boundary.symmetry.equivariant G) :
    Function.Commute G (momentumCut U) := by
  let V := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
  have hV : MeasurableSet V := (measurable_const_smul (c.hbar / c.length)) hU
  rw [← rowMomentum_eq U]
  exact momentumCut_equivariant G hG hV

private theorem lateIso_action {D : Canonical.BH.HighClock x f J} {T : Op x.H}
    (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T)
    (u : (D.H j).E) :
    T (lateIso D j u) = f.binding.symm (f.placement.symm (T (D.put j u))) := by
  change T (f.binding.symm (f.placement.symm (D.put j u))) = _
  apply f.binding.injective
  rw [hb]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  apply f.placement.injective
  rw [hp, f.placement.apply_symm_apply, f.placement.apply_symm_apply]

private theorem commute_iff_invariant_both {H : Hilbert} (T Q : Op H) (hQ : Body.project Q) :
    Commute T Q ↔
      (∀ v, Q (T (Q v)) = T (Q v)) ∧
      (∀ v, Q (T.adjoint (Q v)) = T.adjoint (Q v)) := by
  constructor
  · intro h
    have hAdj : Commute T.adjoint Q := by
      have hh := congrArg star h.eq.symm
      show T.adjoint * Q = Q * T.adjoint
      simpa only [star_mul, hQ.1.star_eq, show star T = T.adjoint from rfl] using hh
    refine ⟨fun v => ?_, fun v => ?_⟩
    · rw [show Q (T (Q v)) = T (Q (Q v)) from DFunLike.congr_fun h.eq.symm (Q v),
        show Q (Q v) = Q v from DFunLike.congr_fun hQ.2 v]
    · rw [show Q (T.adjoint (Q v)) = T.adjoint (Q (Q v)) from DFunLike.congr_fun hAdj.eq.symm (Q v),
        show Q (Q v) = Q v from DFunLike.congr_fun hQ.2 v]
  · rintro ⟨h, hAdj⟩
    have h₁ : Q * (T * Q) = T * Q := ContinuousLinearMap.ext h
    have h₂ : Q * (T.adjoint * Q) = T.adjoint * Q := ContinuousLinearMap.ext hAdj
    have hs := congrArg star h₂
    simp only [star_mul, hQ.1.star_eq, show star T.adjoint = T from adjoint_adjoint T,
      mul_assoc] at hs
    exact h₁.symm.trans hs

private theorem unitary_commutes_adjoint (G : Unitary x.H x.H) (A : Op x.H)
    (h : Function.Commute G A) : Function.Commute G A.adjoint := by
  have hc : Commute (unitaryOp G) A := ContinuousLinearMap.ext h
  have hh : Commute (unitaryOp G.symm) A.adjoint := by
    show unitaryOp G.symm * A.adjoint = A.adjoint * unitaryOp G.symm
    simpa only [star_mul, show star A = A.adjoint from rfl, show star (unitaryOp G) = unitaryOp G.symm from G.adjoint_eq_symm]
      using congrArg star hc.eq.symm
  intro v
  apply G.symm.injective
  rw [G.symm_apply_apply]
  have he : G.symm (A.adjoint (G v)) = A.adjoint (G.symm (G v)) :=
    DFunLike.congr_fun hh.eq (G v)
  rw [he, G.symm_apply_apply]

private theorem commute_transport_iff_of_project {D : Canonical.BH.HighClock x f J}
    (T : Op x.H) (P : Op (D.H j))
    (hQ : Body.project ((lateIso D j).toContinuousLinearMap ∘L P ∘L
      (lateIso D j).toContinuousLinearMap.adjoint))
    (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T) :
    Commute T ((lateIso D j).toContinuousLinearMap ∘L P ∘L
      (lateIso D j).toContinuousLinearMap.adjoint) ↔
    PreservesPut D j T P ∧ PreservesPut D j T.adjoint P := by
  let V := (lateIso D j).toContinuousLinearMap
  let Q := V ∘L P ∘L V.adjoint
  have hread (u : (D.H j).E) : Q (V u) = V (P u) := by
    change V (P (V.adjoint (V u))) = V (P u)
    rw [show V.adjoint (V u) = u from adjointIso (lateIso D j) _]
  have hfix (u : (D.H j).E) : Q (V (P u)) = V (P u) := by
    rw [← hread]
    exact DFunLike.congr_fun hQ.2 (V u)
  have test (A : Op x.H) (h₁ : Function.Commute f.placement A)
      (h₂ : Function.Commute f.binding A) :
      (∀ v, Q (A (Q v)) = A (Q v)) ↔ PreservesPut D j A P := by
    have he (u z : (D.H j).E) :
        A (V (P u)) = V (P z) ↔ A (D.put j (P u)) = D.put j (P z) := by
      change A (lateIso D j (P u)) = V (P z) ↔ _
      rw [lateIso_action h₁ h₂]
      exact (f.binding.symm.injective.eq_iff).trans f.placement.symm.injective.eq_iff
    constructor
    · intro h u
      refine ⟨V.adjoint (A (V (P u))), (he _ _).mp ?_⟩
      change A (V (P u)) = Q (A (V (P u)))
      simpa only [hfix u] using (h (V (P u))).symm
    · intro h v
      obtain ⟨z, hz⟩ := h (V.adjoint v)
      have hh : A (Q v) = V (P z) := (he _ _).mpr hz
      rw [hh, hfix]
  exact (commute_iff_invariant_both T Q hQ).trans
    (and_congr (test T hp hb) (test T.adjoint (unitary_commutes_adjoint _ T hp) (unitary_commutes_adjoint _ T hb)))

/-- Reduction of a transported orthogonal cut is equivalent to
invariance of its put range for the action and its adjoint. -/
theorem commute_transport_iff {D : Canonical.BH.HighClock x f J}
    (T : Op x.H) (P : Op (D.H j)) (hP : Body.project P)
    (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T) :
    Commute T ((lateIso D j).toContinuousLinearMap ∘L P ∘L
      (lateIso D j).toContinuousLinearMap.adjoint) ↔
    PreservesPut D j T P ∧ PreservesPut D j T.adjoint P :=
  commute_transport_iff_of_project T P (transportProject (lateIso D j) hP) hp hb

/-- At an active bin, this is the exact put test on the original
two-sided line event. -/
theorem late_commutes_iff_put {D : Canonical.BH.HighClock x f J} (h : D.s.floor ≤ j)
    (T : Op x.H) (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T) :
    Commute T (lateProjection D j) ↔
      PreservesPut D j T (lateLeg D j) ∧ PreservesPut D j T.adjoint (lateLeg D j) := by
  rw [lateProjection, ite_eq_left h]
  have hP := lateLeg_project D j
  exact commute_transport_iff T _ ⟨hP.isSelfAdjoint, hP.isIdempotentElem.eq⟩ hp hb

/-- Test the original full late projector directly on its two-sided line
event. The inactive case is zero. -/
theorem late_commutes_of_put {D : Canonical.BH.HighClock x f J}
    (T : Op x.H) (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T)
    (hT : D.s.floor ≤ j → PreservesPut D j T (lateLeg D j))
    (hAdj : D.s.floor ≤ j → PreservesPut D j T.adjoint (lateLeg D j)) :
    Commute T (lateProjection D j) := by
  by_cases h : D.s.floor ≤ j
  · exact (late_commutes_iff_put h T hp hb).mpr ⟨hT h, hAdj h⟩
  · rw [lateProjection, ite_eq_right h]
    exact Commute.zero_right T

/-- The actual native read identifies the released projection before
reflection as the transported cutoff of the original and first added
joined summands. -/
theorem positiveReleasedProject_transport :
    positiveReleasedProject a hj =
      (lateIso B.clock j).toContinuousLinearMap ∘L releasedSource hj ∘L
        (lateIso B.clock j).toContinuousLinearMap.adjoint := by
  ext v
  rw [positiveReleasedProject_apply]
  change lateIso B.clock j ((lateRead a hj).adjoint
    (lateRead a hj ((lateIso B.clock j).toContinuousLinearMap.adjoint v))) = _
  rw [← comp_apply (lateRead a hj).adjoint, lateRead_adjoint_read]
  rfl

private theorem cut_transport (hj : B.clock.s.floor ≤ j) :
    signedLateProjection B true j =
      (lateIso B.clock j).toContinuousLinearMap ∘L cut (B := B) j ∘L
        (lateIso B.clock j).toContinuousLinearMap.adjoint := by
  rw [signedLateProjection, appliedBlockProjection, ite_eq_left hj]
  rfl

/-- Under the existing block mate, the lower release excludes the
positive addition, matching the upper release that excludes the
negative addition. -/
def reflectedReleasedSource (hj : B.clock.s.floor ≤ j) : Op (B.clock.H j) :=
  (1 - (B.clockEntry.reversal j hj).positiveJoined) * signedLeg B false j

private theorem releasedSource_mate (hj : B.clock.s.floor ≤ j) (v : (B.clock.H j).E) :
    Canonical.ClockEntry.blockMate B.clock j (releasedSource hj v) =
      reflectedReleasedSource hj (Canonical.ClockEntry.blockMate B.clock j v) := by
  let K := B.clockEntry.reversal j hj
  let R := Canonical.ClockEntry.blockMate B.clock j
  have hSub (u z : (B.clock.H j).E) : R (u - z) = R u - R z := by
    change (B.clock.put j).toContinuousLinearMap.adjoint (M (B.clock.put j (u - z))) = _
    simp only [map_sub]
    rfl
  change R ((cut (B := B) j) v - K.negativeJoined ((cut (B := B) j) v)) =
    signedLeg B false j (R v) - K.positiveJoined (signedLeg B false j (R v))
  have hline : R (cut (B := B) j v) = signedLeg B false j (R v) := signed_leg_mate B hj v
  have hstore : R (K.negativeJoined (cut (B := B) j v)) =
      K.positiveJoined (R (cut (B := B) j v)) := K.exchangeBack _
  rw [hSub, hstore, hline]

/-- Both native released sides are cuts of the same original joined
block. This identity also retains possible actions between the signs
inside that sum. -/
theorem signedReleasedProject_transport :
    signedReleasedProject a hj = (lateIso B.clock j).toContinuousLinearMap ∘L
      (releasedSource hj + reflectedReleasedSource hj) ∘L
      (lateIso B.clock j).toContinuousLinearMap.adjoint := by
  have href (v : x.H.E) :
      M (positiveReleasedProject a hj v) =
        appliedBlockProjection B j (reflectedReleasedSource hj) (M v) := by
    have he := applied_mate B j (releasedSource hj) (reflectedReleasedSource hj)
      (fun _ => releasedSource_mate hj) v
    rw [appliedBlockProjection, ite_eq_left hj, ← positiveReleasedProject_transport (a := a)] at he
    exact he
  ext v
  rw [signedReleasedProject, add_apply, positiveReleasedProject_transport, negativeReleasedProject,
    mateConjugate_apply, href, show M (M v) = v from x.θ.boundary.symmetry.involutive v,
    appliedBlockProjection, ite_eq_left hj]
  simp only [comp_apply, add_apply, map_add]

/-- The necessary and sufficient put condition for the signed projector
uses the sum of the two original released cuts. -/
theorem signedReleased_commutes_iff_put (T : Op x.H)
    (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T) :
    Commute T (signedReleasedProject a hj) ↔
      PreservesPut B.clock j T (releasedSource hj + reflectedReleasedSource hj) ∧
      PreservesPut B.clock j T.adjoint (releasedSource hj + reflectedReleasedSource hj) := by
  have hQ := signedReleasedProject_star (a := a) (hj := hj)
  have h := signedReleasedProject_transport (a := a) (hj := hj)
  rw [h] at hQ ⊢
  exact commute_transport_iff_of_project T _ ⟨hQ.isSelfAdjoint, hQ.isIdempotentElem.eq⟩ hp hb

/-- A physical momentum cut that fixes every vector of the original put
reduces both projectors. In particular, any measurable event containing
a supplied whole-block momentum support gives this reduction. -/
theorem momentum_reduction_of_support (A U : Set Space3)
    (hA : MeasurableSet A) (hU : MeasurableSet U)
    (hSup : A ⊆ (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
    (hPut : ∀ u, QG.Scalar.Binding.RowMomentum.cut x A (B.clock.put j u) = B.clock.put j u) :
    Commute (momentumCut (x := x) U) (lateProjection B.clock j) ∧
      Commute (momentumCut (x := x) U) (signedReleasedProject a hj) := by
  let T := momentumCut (x := x) U
  have hp : Function.Commute f.placement T := momentum_factors U hU _ (f.symmetries _ (by simp))
  have hb : Function.Commute f.binding T := momentum_factors U hU _ (f.symmetries _ (by simp))
  have h (P : Op (B.clock.H j)) : PreservesPut B.clock j T P := by
    intro u
    refine ⟨u, ?_⟩
    change momentumCut U (B.clock.put j (P u)) = _
    rw [← rowMomentum_eq U]
    exact momentumCut_of_subset hA ((measurable_const_smul (c.hbar / c.length)) hU) hSup (hPut (P u))
  have hAdj (P : Op (B.clock.H j)) : PreservesPut B.clock j T.adjoint P := by
    rw [show T.adjoint = T from momentum_adjoint hU]
    exact h P
  exact ⟨(late_commutes_iff_put hj T hp hb).mpr ⟨h _, hAdj _⟩,
    (signedReleased_commutes_iff_put (a := a) T hp hb).mpr ⟨h _, hAdj _⟩⟩

private theorem mate_commutes (T T' P N : Op x.H)
    (hMate : Function.Semiconj M T' T) (hP : Commute T' P)
    (hN : ∀ v, N v = M (P (M v))) : Commute T N := by
  have ht (v : x.H.E) : T (M v) = M (T' v) := (hMate v).symm
  have ht' (v : x.H.E) : M (T v) = T' (M v) := by
    have hh := congrArg M (ht (M v))
    simpa only [show ∀ u : x.H.E, M (M u) = u from x.θ.boundary.symmetry.involutive] using hh
  ext v
  change T (N v) = N (T v)
  rw [hN v, hN (T v), ht, ht']
  exact congrArg M (DFunLike.congr_fun hP.eq (M v))

/-- Positive-side tests on the same put for the native release and full
upper line cut. No coefficient model for the unused store is required. -/
structure PositivePut (B : Canonical.BH.System w f J F) {j : ℕ}
    (hj : B.clock.s.floor ≤ j) (T : Op x.H) : Prop where
  late : PreservesPut B.clock j T (cut (B := B) j)
  released : PreservesPut B.clock j T (releasedSource hj)

private theorem paired_reduction (T T' : Op x.H)
    (hp : Function.Commute f.placement T) (hb : Function.Commute f.binding T)
    (hp' : Function.Commute f.placement T') (hb' : Function.Commute f.binding T')
    (h : PositivePut B hj T) (hAdj : PositivePut B hj T.adjoint)
    (h' : PositivePut B hj T') (hAdj' : PositivePut B hj T'.adjoint)
    (hMate : Function.Semiconj M T' T) :
    Commute T (lateProjection B.clock j) ∧ Commute T (signedReleasedProject a hj) := by
  let V := (lateIso B.clock j).toContinuousLinearMap
  have both (P : Op (B.clock.H j)) (hP : Body.project P)
      (hT : PreservesPut B.clock j T P) (hTAdj : PreservesPut B.clock j T.adjoint P)
      (hT' : PreservesPut B.clock j T' P) (hTAdj' : PreservesPut B.clock j T'.adjoint P) :
      Commute T (V ∘L P ∘L V.adjoint) ∧ Commute T' (V ∘L P ∘L V.adjoint) :=
    ⟨(commute_transport_iff T P hP hp hb).mpr ⟨hT, hTAdj⟩,
      (commute_transport_iff T' P hP hp' hb').mpr ⟨hT', hTAdj'⟩⟩
  have hcut := cutProject (B := B) j
  have hLate := both _ ⟨hcut.isSelfAdjoint, hcut.isIdempotentElem.eq⟩ h.late hAdj.late h'.late hAdj'.late
  have hRel := both _ (releasedSource_projection hj) h.released hAdj.released h'.released hAdj'.released
  rw [← cut_transport (hj := hj)] at hLate
  rw [← positiveReleasedProject_transport (a := a) (hj := hj)] at hRel
  rw [lateProjection_halfSum B j, signedReleasedProject]
  exact ⟨hLate.1.add_right (mate_commutes _ _ _ _ hMate hLate.2
      (PhysicalClockResolution.negative_eq_mate B j)),
    hRel.1.add_right (mate_commutes _ _ _ _ hMate hRel.2 (mateConjugate_apply _))⟩

/-- It suffices for the actual put to act as a left-leg operator on
elementary joined tensors. Reduction of the unused left summand then
reduces the native released source as well as the line cut. -/
theorem positivePut_of_join (T L : Op x.H)
    (hPut : ∀ u z, T (B.clock.put j ((B.clock.join j).pair u z)) =
      B.clock.put j ((B.clock.join j).pair (L u) z))
    (hStore : Commute L (B.clockEntry.reversal j hj).negative) :
    PositivePut B hj T := by
  let G := B.clock.join j
  let W := (B.clock.put j).toContinuousLinearMap
  let A := G.left.pull L
  have hWA : T ∘L W = W ∘L A := by
    apply onTotal (QG.Witness.pairTotal G)
    rintro ⟨u, z⟩
    change T (W (G.pair u z)) = W (A (G.pair u z))
    rw [show A (G.pair u z) = G.pair (L u) z from G.first L u z]
    exact hPut u z
  have hCut : Commute A (cut (B := B) j) := (cut_commutes_left j L).symm
  have hN : Commute A (B.clockEntry.reversal j hj).negativeJoined := by
    change A * G.left.pull (B.clockEntry.reversal j hj).negative =
      G.left.pull (B.clockEntry.reversal j hj).negative * A
    apply onTotal (QG.Witness.pairTotal G)
    rintro ⟨u, z⟩
    simp only [mul_apply_eq_comp, A, Split.first]
    exact congrArg (fun v => G.pair v z) (DFunLike.congr_fun hStore.eq u)
  have act (P : Op (B.clock.H j)) (hP : Commute A P) :
      PreservesPut B.clock j T P := by
    intro u
    refine ⟨A u, ?_⟩
    exact (DFunLike.congr_fun hWA (P u)).trans (congrArg W (DFunLike.congr_fun hP.eq u))
  exact ⟨act _ hCut, act _ (((Commute.one_right A).sub_right hN).mul_right hCut)⟩

/-- The three physical action families on the actual positive put. The
cut here uses the total physical momentum, with no spatial rescaling. -/
structure PutActions (B : Canonical.BH.System w f J F) {j : ℕ}
    (hj : B.clock.s.floor ≤ j) : Prop where
  momentum : ∀ U : Set Space3, MeasurableSet U → PositivePut B hj (momentumCut U)
  scalar : PositivePut B hj (unitaryOp x.θ.boundary.symmetry.sign)
  rotation : ∀ R : Lorentz, R.L (1, 0) = (1, 0) → PositivePut B hj (unitaryOp (x.F.boost R))

/-- The exact positive put covariance supplies both angular reduction
contracts for the same physical clock. -/
theorem angularActions (h : PutActions B hj) :
    AngularActions (lateProjection B.clock j) ∧ AngularActions (signedReleasedProject a hj) := by
  have hp := f.symmetries f.placement (by simp)
  have hb := f.symmetries f.binding (by simp)
  have mom (U : Set Space3) (hU : MeasurableSet U) :
      Commute (momentumCut (x := x) U) (lateProjection B.clock j) ∧
        Commute (momentumCut (x := x) U) (signedReleasedProject a hj) := by
    let V := (fun q : Space3 => -q) ⁻¹' U
    have hV : MeasurableSet V := measurable_neg hU
    have he : (fun q : Space3 => -q) ⁻¹' V = U := by ext q; simp [V]
    have hm : Function.Semiconj M (momentumCut (x := x) V) (momentumCut U) := by
      change Function.Semiconj (IdleLaw.mate x) (momentumCut V) (momentumCut U)
      simpa only [he] using momentum_mate (x := x) hV
    exact paired_reduction _ _ (momentum_factors U hU f.placement hp)
      (momentum_factors U hU f.binding hb) (momentum_factors V hV f.placement hp)
      (momentum_factors V hV f.binding hb)
      (h.momentum U hU) (by rw [momentum_adjoint hU]; exact h.momentum U hU)
      (h.momentum V hV) (by rw [momentum_adjoint hV]; exact h.momentum V hV) hm
  let S := unitaryOp x.θ.boundary.symmetry.sign
  have hs : S.adjoint = S := (QG.Scalar.Binding.RowSign.sign_selfAdjoint _).adjoint_eq
  have scalar : Commute S (lateProjection B.clock j) ∧
      Commute S (signedReleasedProject a hj) := by
    have adj : PositivePut B hj S.adjoint := by rw [hs]; exact h.scalar
    exact paired_reduction S S hp.2.1 hb.2.1 hp.2.1 hb.2.1
      h.scalar adj h.scalar adj (QG.Scalar.Binding.RowSign.mate_sign x)
  have rot (R : Lorentz) (hR : R.L (1, 0) = (1, 0)) :
      Commute (unitaryOp (x.F.boost R)) (lateProjection B.clock j) ∧
        Commute (unitaryOp (x.F.boost R)) (signedReleasedProject a hj) := by
    let T := unitaryOp (x.F.boost R)
    have adj : PositivePut B hj T.adjoint := by
      rw [show T.adjoint = _ from boost_adjoint R]
      exact h.rotation _ (vacancyInverse_rest R hR)
    exact paired_reduction T T (hp.2.2.2.2 R hR) (hb.2.2.2.2 R hR)
      (hp.2.2.2.2 R hR) (hb.2.2.2.2 R hR)
      (h.rotation R hR) adj (h.rotation R hR) adj
      (QG.Scalar.Binding.BindingSourceMate.rotation x R hR)
  exact ⟨⟨fun U hU => (mom U hU).1.symm, fun v => DFunLike.congr_fun scalar.1.eq.symm v,
      fun R hR v => DFunLike.congr_fun (rot R hR).1.eq.symm v⟩,
    ⟨fun U hU => (mom U hU).2.symm, fun v => DFunLike.congr_fun scalar.2.eq.symm v,
      fun R hR v => DFunLike.congr_fun (rot R hR).2.eq.symm v⟩⟩

end QG.Scalar.Microscopic.OpeningPhysicalReduction
