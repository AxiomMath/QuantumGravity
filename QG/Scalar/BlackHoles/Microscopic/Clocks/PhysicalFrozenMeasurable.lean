import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenWhole

/-! The released field at the fixed opening age and zero centre gives
a measurable representative of the unmodulated optical read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition QG.Witness
open QG.ScalarModel.BH.IdleLaw (key opens)
open QG.Canonical QG.Canonical.BH.OldSource QG.Canonical.ReleasedColumn
open QG.Scalar.Barriers.ApertureCoherentLift
  (system_frozenOptical system_frozenOptical_onPair analyse_surjective_of_releasedOn)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

open QG.Canonical.BH.IdleLaw (Live Placement Chart Table activeKey activated)
open private entered from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenFeedLaws
open private opticalInput from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenWhole

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} (s : Live B) (hr : 0 < r s.val.1)

private abbrev freezeTag (q : Front.Fine) := atAge q 0 (opens s.val) 0

private theorem freezeTag_valid {q : Front.Fine} (hq : key q.1 = s.val) :
    QG.Canonical.BH.valid B.clock.s (freezeTag s q) := by
  have hv := s.property.1
  rw [← hq] at hv
  exact hv

private theorem freezeTag_centre (q : Front.Fine) : centre (freezeTag s q) = 0 := rfl

private theorem release_on_frozen {q : Front.Fine} (hq : key q.1 = s.val)
    (U : Unitary x.H x.H) (hU : ∀ v, freePhase x (r s.val.1) (opens s.val) 0 v (U v))
    (v : x.H.E) :
    (a.released.releasedField (r s.val.1) hr 0 true).fibre (q, opens s.val, 0) v =
      (a.released.placement (r s.val.1)).residual.right.pull (unitaryOp U)
        (system_frozenOptical a s.val.1 q v) := by
  let R := r s.val.1
  let u := opens s.val
  let l := freezeTag s q
  let hl := freezeTag_valid s hq
  let P := a.released.placement R
  let I := a.released.incident
  let W := a.released.releasedField R hr 0 true
  let C := a.released.row R hr l hl q.2.2
  have hkey : key l = s.val := hq
  have hj : l.1 = s.val.1 := congrArg Prod.fst hkey
  obtain ⟨U', hU', hmod⟩ := a.released.outputModulation R hr l hl q.2.2 u
  have he : U' = U := by
    apply LinearIsometryEquiv.ext
    intro z
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro n
    filter_upwards [hU' z n, hU z n] with k hk hk'
    funext j
    exact (hk j).trans (hk' j).symm
  subst U'
  let X := P.residual.right.pull (unitaryOp U)
  let Z := system_frozenOptical a s.val.1 q
  have hv : (W.fibre (q, u, 0)).toContinuousLinearMap = X.comp Z.toContinuousLinearMap := by
    apply onTotal (pairTotal P.residual)
    rintro ⟨d,z⟩
    change W.fibre (q,u,0) (P.residual.pair d z) = X (Z (P.residual.pair d z))
    rw [a.released.releasedOn R hr 0 q u 0 hl d z,
      (P.travel l.1).modulationOnPair hmod d (I.raw 0 z)]
    have honto := analyse_surjective_of_releasedOn (X := 0) a.released R hr 0 q u hl
    let V := LinearIsometryEquiv.ofSurjective (a.conversion 0).analyse honto
    have hA : (a.conversion 0).analyse.toContinuousLinearMap.adjoint =
        V.symm.toLinearIsometry.toContinuousLinearMap := V.adjoint_eq_symm
    have hRaw : (a.conversion 0).analyse (I.raw 0 z) = I.toPorts 0 z := by
      change V ((a.conversion 0).analyse.toContinuousLinearMap.adjoint (I.toPorts 0 z)) = _
      rw [hA]
      exact V.apply_symm_apply _
    have hop : C.conditional u (I.raw 0 z) =
        a.released.frozen (SpatialInput.oldLabel q) (I.field.symm z) := by
      have hf := a.released.frozenAt R hr q 0 u 0 hl (I.toPorts 0 z)
      change C.phase (opens (key l)) •
        C.flight.applyConverted (QG.Canonical.BH.Front.pulse a.profile l q.2.2) (opens (key l)) (I.toPorts 0 z) = _ at hf
      rw [hkey] at hf
      change C.phase u • C.flight.applyConverted (QG.Canonical.BH.Front.pulse a.profile l q.2.2) u
        ((a.conversion 0).analyse (I.raw 0 z)) = _
      rw [hRaw]
      exact hf.trans (congrArg (a.released.frozen (SpatialInput.oldLabel q))
        ((I.identify 0).apply_symm_apply (I.field.symm z)))
    change X ((P.travel l.1).regroup (P.residual.pair d (C.conditional u (I.raw 0 z)))) = _
    rw [hop, hj]
    exact congrArg X (system_frozenOptical_onPair a s.val.1 q d z).symm
  exact DFunLike.congr_fun hv v

private theorem unmodulate (U : Unitary x.H x.H) (z : x.H.E) :
    let D := (a.released.placement (r s.val.1)).residual
    D.right.pull (unitaryOp U.symm) (D.right.pull (unitaryOp U) z) = z := by
  let D := (a.released.placement (r s.val.1)).residual
  change ((D.right.pull (unitaryOp U.symm)).comp (D.right.pull (unitaryOp U))) z = (1 : Op x.H) z
  have h : (D.right.pull (unitaryOp U.symm)).comp (D.right.pull (unitaryOp U)) = 1 := by
    apply onTotal (pairTotal D)
    rintro ⟨d, v⟩
    simp only [ContinuousLinearMap.comp_apply, D.second, one_apply_eq_self]
    exact congrArg (D.pair d) (U.symm_apply_apply v)
  rw [h]

include hr in
/-- On the selected key, the unmodulated field inherits joint
measurability from the released field at the opening age and centre zero. -/
theorem frozenOptical_aestronglyMeasurable
    (v : Lp x.H.E 2 (measure a (r s.val.1)))
    (hv : ∀ᵐ q ∂measure a (r s.val.1), key q.1.1 ≠ s.val → v q = 0) :
    AEStronglyMeasurable (fun q : Points => system_frozenOptical a s.val.1 q.1 (v q))
      (measure a (r s.val.1)) := by
  by_cases he : ∃ q : Front.Fine, key q.1 = s.val
  · obtain ⟨q, hq⟩ := he
    obtain ⟨U, hU, -⟩ := a.released.outputModulation (r s.val.1) hr (freezeTag s q)
      (freezeTag_valid s hq) q.2.2 (opens s.val)
    let W := a.released.releasedField (r s.val.1) hr 0 true
    let M : Points → ReleaseIndex := fun p => (p.1, opens s.val, 0)
    let X := (a.released.placement (r s.val.1)).residual.right.pull (unitaryOp U.symm)
    let : MeasurableSpace x.H.E := borel x.H.E
    let : BorelSpace x.H.E := ⟨rfl⟩
    have hm : Measurable M := measurable_fst.prodMk (measurable_const.prodMk measurable_const)
    have hW : AEStronglyMeasurable (fun p => W.fibre (M p) (v p)) (measure a (r s.val.1)) :=
      (W.measurable.comp_aemeasurable
        (hm.aemeasurable.prodMk (Lp.aestronglyMeasurable v).aemeasurable)).aestronglyMeasurable
    apply (X.continuous.comp_aestronglyMeasurable hW).congr
    filter_upwards [hv] with p hp
    change X (W.fibre (M p) (v p)) = system_frozenOptical a s.val.1 p.1 (v p)
    by_cases hk : key p.1.1 = s.val
    · rw [show W.fibre (M p) (v p) = _ from release_on_frozen s hr hk U
        (by simpa only [freezeTag_centre] using hU) (v p)]
      exact unmodulate (a := a) s U _
    · rw [hp hk, map_zero, map_zero, map_zero]
  · apply aestronglyMeasurable_zero.congr
    filter_upwards [hv] with p hp
    rw [hp (fun h => he ⟨p.1, h⟩), map_zero]
    rfl

section Opening

open private keyPositive from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenWhole

variable {b : Radius} {p : Body.Calibration b}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T} {K : Chart D}
  (A : OpeningAngle.Data a (activeKey B) (activated B T) K.positive D.cosine D.sine D.sigma)

include hr A in
theorem opticalInput_aestronglyMeasurable (hj : B.clock.s.floor ≤ s.val.1) (v : x.H.E) :
    AEStronglyMeasurable (opticalInput (a := a) (D := D) (K := K) s hj v)
      (measure a (r s.val.1)) := by
  let C := a.released.completed s.val.1 hj
  let y := K.positive s.val.1 v
  have hy : K.positive s.val.1 y = y := DFunLike.congr_fun (K.halves s.val.1).1.2 v
  have h := (A.rectangles s.val.1 hj y hy s.val s.property univ MeasurableSet.univ).2
  unfold opticalInput
  apply frozenOptical_aestronglyMeasurable s hr
  filter_upwards [h] with q hq hne
  exact hq.trans (ite_eq_right (fun h => hne h.1))

include A in
/-- A full complementary label read puts the actual frozen selected
field in the recoil chart. Measurability follows from the original
released source. -/
theorem representsWhole_of_onto_labels {S : Sections x (T.atKey s).frame}
    (L : Labelled a (r s.val.1) hr S) (G : Split x.H x.H x.H)
    [IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
    [SFinite (a.released.placement (r s.val.1)).labelMeasure]
    (hj : B.clock.s.floor ≤ s.val.1) (hL : Function.Surjective L.labels) :
    RepresentsWhole (D := D) (K := K) s L G hj :=
  representsWhole_of_surjective s L G hj hL (opticalInput_aestronglyMeasurable s hr A hj)

end Opening

end QG.Scalar.Microscopic.PhysicalFrozenChart
