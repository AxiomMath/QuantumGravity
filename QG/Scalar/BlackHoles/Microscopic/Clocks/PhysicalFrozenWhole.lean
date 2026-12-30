import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenFeedLaws
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenSurjective

/-! Reconstruct the entire recoil input to the physical feed from the
original selected and frozen field. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.BH.OldSource
open QG.Scalar.Barriers.ApertureCoherentLift (system_frozenOptical)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

open QG.Canonical.BH.IdleLaw (Live Placement Chart Table RecoilSpace activeKey activated)
open private entered block_norm_on_positive from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenFeedLaws
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private spectrumProject from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T} {K : Chart D}
  (A : OpeningAngle.Data a (activeKey B) (activated B T) K.positive D.cosine D.sine D.sigma)
  (s : Live B) {hr : 0 < r s.val.1} {S : Sections x (T.atKey s).frame}
  (L : Labelled a (r s.val.1) hr S) (G : Split x.H x.H x.H)

variable [IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [SFinite (a.released.placement (r s.val.1)).labelMeasure]

private def keyPositive : Op x.H := (entered (D := D) s).comp (K.positive s.val.1)

private theorem keyPositive_sq (v : x.H.E) :
    keyPositive (D := D) (K := K) s (keyPositive (D := D) (K := K) s v) =
      keyPositive (D := D) (K := K) s v := by
  let E := entered (D := D) s
  let P := K.positive s.val.1
  have hm : MeasurableSet ({s.val} ×ˢ (univ : Set ℝ)) :=
    (measurableSet_singleton _).prod MeasurableSet.univ
  have hE : Body.project E := spectrumProject (D.sigma s.val.1) hm
  have hP := (K.halves s.val.1).1
  have hp (z : x.H.E) : P (E z) = E (P z) :=
    DFunLike.congr_fun ((K.summand s.val.1).2.2 _ hm).eq z
  change E (P (E (P v))) = E (P v)
  rw [hp, show P (P v) = P v from DFunLike.congr_fun hP.2 v]
  exact DFunLike.congr_fun hE.2 (P v)

private def opticalInput (hj : B.clock.s.floor ≤ s.val.1) (v : x.H.E) (q : Points) : x.H.E :=
  system_frozenOptical a s.val.1 q.1 ((a.released.completed s.val.1 hj).positive true
    (OpeningAngle.block B s.val.1 (keyPositive (D := D) (K := K) s v)) q)

/-- The frozen field lies in the fixed labelled recoil chart on every
selected positive input. The only test is on the original product measure. -/
def RepresentsWhole (hj : B.clock.s.floor ≤ s.val.1) : Prop :=
  ∀ v, ∃ z : RecoilSpace x.H, lift L G z =ᵐ[measure a (r s.val.1)]
    opticalInput (a := a) (D := D) (K := K) s hj v

include A in
/-- A compatible fixed frozen chart gives a single contractive whole-field
operator on the full physical Hilbert space. The active slice determines
its value and the other slices are annihilated. -/
theorem exists_whole (hj : B.clock.s.floor ≤ s.val.1) (h : RepresentsWhole (D := D) (K := K) s L G hj) :
    ∃ U : x.H.E →L[ℂ] RecoilSpace x.H, ‖U‖ ≤ 1 ∧ WholeRead (D := D) (K := K) s L G U hj := by
  classical
  let u (v : x.H.E) := (h v).choose
  have hu (v : x.H.E) : lift L G (u v) =ᵐ[measure a (r s.val.1)]
      opticalInput (a := a) (D := D) (K := K) s hj v := (h v).choose_spec
  let C := a.released.completed s.val.1 hj
  let P := K.positive s.val.1
  let E := entered (D := D) s
  let V := keyPositive (D := D) (K := K) s
  let X := (lateIso B.clock s.val.1).toContinuousLinearMap
  let R : x.H.E →L[ℂ] Lp x.H.E 2 ((a.released.placement (r s.val.1)).labelMeasure.prod volume) :=
    C.coefficient.comp (X.adjoint.comp V)
  have he (v : x.H.E) : opticalInput (a := a) (D := D) (K := K) s hj v =
      fun q => system_frozenOptical a s.val.1 q.1 (R v q) := by
    funext q
    change system_frozenOptical a s.val.1 q.1 (C.coefficient (OpeningAngle.block B s.val.1 (V v)) q) =
      system_frozenOptical a s.val.1 q.1 (C.coefficient (X.adjoint (V v)) q)
    rw [show X.adjoint (V v) = OpeningAngle.block B s.val.1 (V v) from lateIso_adjoint B.clock s.val.1 (V v)]
  have hadd (v w : x.H.E) : u (v + w) = u v + u w := by
    apply (lift L G).injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [hu (v+w), hu v, hu w, Lp.coeFn_add (lift L G (u v)) (lift L G (u w)),
      Lp.coeFn_add (R v) (R w)] with q hsum hv hw hleft hright
    rw [hsum, hleft, Pi.add_apply, hv, hw]
    simp only [he, map_add R, hright, Pi.add_apply, map_add]
  have hsmul (t : ℂ) (v : x.H.E) : u (t • v) = t • u v := by
    apply (lift L G).injective
    rw [map_smul]
    apply Lp.ext
    filter_upwards [hu (t • v), hu v, Lp.coeFn_smul t (lift L G (u v)), Lp.coeFn_smul t (R v)]
      with q hs hv ht hr
    rw [hs, ht, Pi.smul_apply, hv]
    simp only [he, map_smul R, hr, Pi.smul_apply, map_smul]
  have hnorm (v : x.H.E) : ‖u v‖ ≤ 1 * ‖v‖ := by
    have hV : ‖V v‖ ≤ ‖v‖ := by
      have hE := spectrumProject (D.sigma s.val.1) ((measurableSet_singleton s.val).prod MeasurableSet.univ)
      have hP := (K.halves s.val.1).1
      change ‖E (P v)‖ ≤ ‖v‖
      exact (E.le_of_opNorm_le (show IsStarProjection E from ⟨hE.2, hE.1⟩).norm_le _).trans
        (by simpa only [one_mul] using
          P.le_of_opNorm_le (show IsStarProjection P from ⟨hP.2, hP.1⟩).norm_le v)
    have hr : ‖R v‖ = ‖V v‖ := by
      let k := OpeningAngle.block B s.val.1 (V v)
      have hp : P (P v) = P v := DFunLike.congr_fun (K.halves s.val.1).1.2 v
      have hstore : C.store k = 0 :=
        (A.rectangles s.val.1 hj (P v) hp s.val s.property univ MeasurableSet.univ).1
      let N := (B.clockEntry.reversal s.val.1 hj).negativeJoined
      have hn : N k = 0 := norm_eq_zero.mp ((C.unusedNorm k).symm.trans (by rw [hstore, norm_zero]))
      have hpos : P (V v) = V v := by
        change P (E (P v)) = E (P v)
        rw [show P (E (P v)) = E (P (P v)) from DFunLike.congr_fun
          ((K.summand s.val.1).2.2 _ ((measurableSet_singleton _).prod MeasurableSet.univ)).eq (P v), hp]
      have hR : R v = C.coefficient k := by
        change C.coefficient (X.adjoint (V v)) = C.coefficient k
        exact congrArg C.coefficient (lateIso_adjoint B.clock s.val.1 (V v))
      rw [hR]
      rw [C.norm, eq_sub_of_add_eq (B.clockEntry.reversal s.val.1 hj).joinedSum]
      change ‖k - N k‖ = ‖V v‖
      rw [hn, sub_zero]
      exact block_norm_on_positive A hj hpos
    rw [one_mul, ← (lift L G).norm_map]
    calc
      ‖lift L G (u v)‖ = ‖R v‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
        filter_upwards [hu v] with q hq
        rw [hq, he]
        exact (system_frozenOptical a s.val.1 q.1).norm_map (R v q)
      _ = ‖V v‖ := hr
      _ ≤ ‖v‖ := hV
  let U := ({ toFun := u, map_add' := hadd, map_smul' := hsmul } :
    x.H.E →ₗ[ℂ] RecoilSpace x.H).mkContinuous 1 hnorm
  refine ⟨U, LinearMap.mkContinuous_norm_le _ zero_le_one _, fun v => ?_⟩
  have hU := hu (V v)
  rw [show opticalInput (a := a) (D := D) (K := K) s hj (V v) =
      opticalInput (a := a) (D := D) (K := K) s hj v by
    unfold opticalInput
    rw [keyPositive_sq]] at hU
  exact hU

/-- On a full label chart, only measurability of the actual frozen optical
field is needed. Square integrability follows from its exact fibre norm. -/
theorem representsWhole_of_surjective (hj : B.clock.s.floor ≤ s.val.1)
    (hL : Function.Surjective L.labels)
    (hM : ∀ v, AEStronglyMeasurable (opticalInput (a := a) (D := D) (K := K) s hj v)
      (measure a (r s.val.1))) : RepresentsWhole (D := D) (K := K) s L G hj := by
  intro v
  let C := a.released.completed s.val.1 hj
  let x₀ := C.positive true (OpeningAngle.block B s.val.1 (keyPositive (D := D) (K := K) s v))
  have hLp : MemLp (opticalInput (a := a) (D := D) (K := K) s hj v) 2 (measure a (r s.val.1)) :=
    (Lp.memLp x₀).congr_norm (hM v) (ae_of_all _ fun q =>
      ((system_frozenOptical a s.val.1 q.1).norm_map (x₀ q)).symm)
  obtain ⟨u, hu⟩ := lift_surjective L G hL (hLp.toLp _)
  exact ⟨u, hu.symm ▸ hLp.coeFn_toLp⟩

end QG.Scalar.Microscopic.PhysicalFrozenChart
