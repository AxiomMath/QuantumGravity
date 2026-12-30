import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenLabelCompletion
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalPrecut
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningInstallation
import QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

/-! Construct the old feed before the emission contraction and factor
placement, using the same signed late projection and released spectrum. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Recognition QG.Canonical QG.Canonical.BH.OldSource
open QG.Canonical.BH.IdleLaw
  (Live Table RecoilSpace Feed Bodies Exit Placement Chart activeKey activated)
open QG.Scalar.Barriers.ApertureCoherentLift (system_frozenOptical system_frozenOptical_apply)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

set_option maxHeartbeats 1000000

open ClockAnalysisDilation (ClockLabel)
open OpeningInactiveStore (ReleasedRead)
open private entered positive_eq from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenFeedLaws
open private resolution_positive from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningInstallation
open private spectrumProject clockProjection_mul from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private cut positiveStoreNorm from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis
open private cosAngle sinAngle from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningMultipliers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (s : Live B)

private abbrev j : ℕ := s.val.1

private abbrev hj : B.clock.s.floor ≤ j s := s.property.1.1

private abbrev hr : 0 < r (j s) := by unfold r; positivity

private abbrev inputAngle (T : Table B) :
    OpeningAngle.Data a (activeKey B) (activated B T) (signedLateProjection B true)
      (fun k => (OpeningInstallation.resolution reads k).bounded (cosAngle T) * lateProjection B.clock k)
      (fun k => (OpeningInstallation.resolution reads k).bounded (sinAngle T) * lateProjection B.clock k)
      (OpeningInstallation.resolution reads) :=
  OpeningInactiveStore.openingAngleData T reads (OpeningInstallation.resolution reads)
    (fun _ => OpeningInstallation.resolution_active reads) _ _ (fun _ => rfl) (fun _ => rfl)

private abbrev keyProjection : Op x.H :=
  (OpeningInstallation.resolution reads (j s)).P ({s.val} ×ˢ univ)

private abbrev positiveProjection : Op x.H := signedLateProjection B true (j s)

/-- The source is the original admitted key in the positive half of the
whole late source. Its resolution has the inactive store included. -/
def frozenInputProjection : Op x.H :=
  keyProjection reads s * positiveProjection s

theorem frozenInputProjection_project : IsStarProjection (frozenInputProjection reads s) := by
  have hE := spectrumProject (OpeningInstallation.resolution reads (j s))
    ((measurableSet_singleton s.val).prod MeasurableSet.univ)
  have hP := signedLateProjection_project B true (j s)
  have hCom := resolution_positive reads (j s)
    ((measurableSet_singleton s.val).prod MeasurableSet.univ)
  have h := clockProjection_mul hE hP hCom.symm
  exact ⟨h.2, h.1⟩

private abbrev nativeLp := Lp x.H.E 2 (measure a (r (j s)))

private def inputCoefficients : x.H.E →L[ℂ] nativeLp (a := a) s :=
  (a.released.completed (j s) (hj s)).coefficient.comp
    ((lateIso B.clock (j s)).toContinuousLinearMap.adjoint.comp (frozenInputProjection reads s))

private theorem inputCoefficients_on_key (T : Table B) (v : x.H.E) :
    ∀ᵐ q ∂measure a (r (j s)), IdleLaw.key q.1.1 ≠ s.val → inputCoefficients reads s v q = 0 := by
  let P := positiveProjection s
  have hP := signedLateProjection_project B true (j s)
  have he : P (P v) = P v := DFunLike.congr_fun hP.2 v
  have h := ((inputAngle reads T).rectangles (j s) (hj s) (P v) he s.val s.property
    univ MeasurableSet.univ).2
  filter_upwards [h] with q hq hk
  have hh : inputCoefficients reads s v = (a.released.completed (j s) (hj s)).positive true
      (OpeningAngle.block B (j s) (keyProjection reads s (P v))) := by
    change (a.released.completed (j s) (hj s)).coefficient
      ((lateIso B.clock (j s)).toContinuousLinearMap.adjoint (keyProjection reads s (P v))) = _
    rw [lateIso_adjoint]
    rfl
  exact (congrArg (fun u : nativeLp (a := a) s => u q) hh).trans
    (hq.trans (ite_eq_right fun h => hk h.1))

private theorem inputCoefficients_norm (T : Table B) (v : x.H.E) :
    ‖inputCoefficients reads s v‖ = ‖frozenInputProjection reads s v‖ := by
  let P := positiveProjection s
  let q := frozenInputProjection reads s v
  let u := OpeningAngle.block B (j s) q
  let U := lateIso B.clock (j s)
  let C := a.released.completed (j s) (hj s)
  have hP := signedLateProjection_project B true (j s)
  have hy : P (P v) = P v := DFunLike.congr_fun hP.2 v
  have hQ : P q = q := by
    change (P * (keyProjection reads s * P)) v = (keyProjection reads s * P) v
    rw [← mul_assoc, (resolution_positive reads (j s)
      ((measurableSet_singleton s.val).prod MeasurableSet.univ)).eq, mul_assoc, hP.2]
  have hs : C.store u = 0 :=
    ((inputAngle reads T).rectangles (j s) (hj s) (P v) hy s.val s.property
      univ MeasurableSet.univ).1
  have hvec : U (cut (B := B) (j s) u) = q := by
    rw [(inputAngle reads T).physical, OpeningAngle.half, ite_eq_left (hj s)] at hQ
    exact hQ
  have hcut : cut (B := B) (j s) u = u := by
    have h := congrArg U.toContinuousLinearMap.adjoint hvec
    rw [adjointIso] at h
    exact h.trans (lateIso_adjoint B.clock (j s) q)
  have hu : ‖u‖ = ‖q‖ := by rw [← U.norm_map u, ← hcut, hvec]
  have hn := positiveStoreNorm a (j s) (hj s) u
  rw [hs, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, hu] at hn
  have hcoeff : ‖C.positive true u‖ = ‖q‖ :=
    le_antisymm (le_of_sq_le_sq hn.le (norm_nonneg _)) (le_of_sq_le_sq hn.ge (norm_nonneg _))
  change ‖C.coefficient (U.toContinuousLinearMap.adjoint q)‖ = ‖q‖
  rw [lateIso_adjoint]
  exact hcoeff

variable (T : Table B)
  {S : Sections x (T.atKey s).frame}
  (L : Labelled a (r (j s)) (hr s) S) (G : Split x.H x.H x.H)

private def opticalColumn (v : x.H.E) (q : Points) : x.H.E :=
  system_frozenOptical a (j s) q.1 (inputCoefficients reads s v q)

include T in
private theorem opticalColumn_memLp (v : x.H.E) :
    MemLp (opticalColumn reads s v) 2 (measure a (r (j s))) :=
  (Lp.memLp _).congr_norm
    (frozenOptical_aestronglyMeasurable s (hr s) _ (inputCoefficients_on_key reads s T v))
    (ae_of_all _ fun q => ((system_frozenOptical a (j s) q.1).norm_map
      (inputCoefficients reads s v q)).symm)

variable [IsSeparable (a.released.placement (r (j s))).labelMeasure]
  [SFinite (a.released.placement (r (j s))).labelMeasure]

/-- The return of the completed clock coefficient through the fixed
recoil product is contractive and defined before the emission operator.
Its field equation uses the whole native positive section. -/
theorem exists_preplacementWhole (onto : Function.Surjective L.labels) :
    ∃ U : x.H.E →L[ℂ] RecoilSpace x.H, ‖U‖ ≤ 1 ∧
      (∀ v, ‖U v‖ = ‖frozenInputProjection reads s v‖) ∧
      ∀ v, lift L G (U (frozenInputProjection reads s v)) =ᵐ[measure a (r (j s))]
        fun q => FrozenField.optical a (j s) q.1
          ((a.released.completed (j s) (hj s)).positive true
            (OpeningAngle.block B (j s) (frozenInputProjection reads s v)) q) := by
  let R := inputCoefficients reads s
  let U := LinearIsometryEquiv.ofSurjective (lift L G) (lift_surjective L G onto)
  let h (v : x.H.E) := opticalColumn_memLp reads s T v
  let g (v : x.H.E) := (h v).toLp (opticalColumn reads s v)
  have hg (v : x.H.E) : g v =ᵐ[measure a (r (j s))] opticalColumn reads s v := (h v).coeFn_toLp
  let M : x.H.E →ₗ[ℂ] nativeLp (a := a) s :=
    { toFun := g
      map_add' := fun v w => by
        apply Lp.ext
        filter_upwards [hg (v + w), hg v, hg w, Lp.coeFn_add (g v) (g w), Lp.coeFn_add (R v) (R w)]
          with q hsum hv hw hleft hright
        rw [hsum, hleft, Pi.add_apply, hv, hw]
        simp only [opticalColumn, ← show R = inputCoefficients reads s from rfl,
          map_add R, hright, Pi.add_apply, map_add]
      map_smul' := fun z v => by
        apply Lp.ext
        filter_upwards [hg (z • v), hg v, Lp.coeFn_smul z (g v), Lp.coeFn_smul z (R v)]
          with q hs hv hleft hright
        change g (z • v) q = (z • g v) q
        rw [hs, hleft, Pi.smul_apply, hv]
        simp only [opticalColumn, ← show R = inputCoefficients reads s from rfl,
          map_smul R, hright, Pi.smul_apply, map_smul] }
  have hM (v : x.H.E) : ‖M v‖ ≤ 1 * ‖v‖ := by
    change ‖g v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    have hn : ‖g v‖ = ‖R v‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      filter_upwards [hg v] with q hq
      rw [hq]
      exact (system_frozenOptical a (j s) q.1).norm_map (R v q)
    rw [hn, inputCoefficients_norm reads s T]
    simpa only [one_mul] using (frozenInputProjection reads s).le_of_opNorm_le
      (frozenInputProjection_project reads s).norm_le v
  let V := U.symm.toLinearIsometry.toContinuousLinearMap.comp (M.mkContinuous 1 hM)
  refine ⟨V, V.opNorm_le_bound zero_le_one fun v => ?_, fun v => ?_, ?_⟩
  · change ‖U.symm (M v)‖ ≤ 1 * ‖v‖
    exact (U.symm.norm_map _).trans_le (hM v)
  · change ‖U.symm (g v)‖ = _
    rw [U.symm.norm_map, Lp.norm_def, ← inputCoefficients_norm reads s T v]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [hg v] with q hq
    rw [hq]
    exact (system_frozenOptical a (j s) q.1).norm_map (R v q)
  · intro v
    let Q := frozenInputProjection reads s
    change U (U.symm (M (Q v))) =ᵐ[measure a (r (j s))] _
    rw [U.apply_symm_apply]
    have hq : Q (Q v) = Q v := DFunLike.congr_fun (frozenInputProjection_project reads s).isIdempotentElem.eq v
    filter_upwards [hg (Q v)] with q hread
    change g (Q v) q = _
    rw [hread]
    change system_frozenOptical a (j s) q.1
      ((a.released.completed (j s) (hj s)).coefficient
        ((lateIso B.clock (j s)).toContinuousLinearMap.adjoint (Q (Q v))) q) = _
    rw [hq, lateIso_adjoint, system_frozenOptical_apply]
    rfl

variable {b : Radius} {p : Body.Calibration b}

-- The feed is formed before choosing the admitted contraction; the same
-- read will serve as the canonical old field after placement.
def feedBeforePlacement (onto : Function.Surjective L.labels)
    (W : Bodies p (T.atKey s)) (admission : PartnerEntry.Admission (T.atKey s).axes S)
    (partner : PartnerBody.Data x p (T.atKey s).d (T.atKey s).partnerFrame W.τ W.C W.axis W.large)
    (E : Exit (T.atKey s)) : Feed p (T.atKey s) :=
  let U := exists_preplacementWhole reads s T L G onto
  PhysicalFeed.feed S G W admission partner E (PhysicalPrecut.openingData (T.atKey s))
    U.choose U.choose_spec.1

theorem feedBeforePlacement_whole (onto : Function.Surjective L.labels)
    (W : Bodies p (T.atKey s)) (admission : PartnerEntry.Admission (T.atKey s).axes S)
    (partner : PartnerBody.Data x p (T.atKey s).d (T.atKey s).partnerFrame W.τ W.C W.axis W.large)
    (E : Exit (T.atKey s)) (v : x.H.E) :
    let Fd := feedBeforePlacement reads s T L G onto W admission partner E
    ‖Fd.whole v‖ = ‖frozenInputProjection reads s v‖ ∧
      lift L G (Fd.whole (frozenInputProjection reads s v)) =ᵐ[measure a (r (j s))]
        fun q => FrozenField.optical a (j s) q.1
          ((a.released.completed (j s) (hj s)).positive true
            (OpeningAngle.block B (j s) (frozenInputProjection reads s v)) q) :=
  ⟨(exists_preplacementWhole reads s T L G onto).choose_spec.2.1 v,
    (exists_preplacementWhole reads s T L G onto).choose_spec.2.2 v⟩

/-- The feed prepared on the released spectrum supplies the canonical
frozen read when that spectrum is used in the installed placement. -/
theorem feedBeforePlacement_installed (onto : Function.Surjective L.labels)
    (W : Bodies p (T.atKey s)) (admission : PartnerEntry.Admission (T.atKey s).axes S)
    (partner : PartnerBody.Data x p (T.atKey s).d (T.atKey s).partnerFrame W.τ W.C W.axis W.large)
    (E : Exit (T.atKey s)) {Y : Body.Assignment f p} {D : Placement Y T} {K : Chart D}
    (A : OpeningAngle.Data a (activeKey B) (activated B T) K.positive D.cosine D.sine D.sigma)
    (same : D.sigma (j s) = OpeningInstallation.resolution reads (j s)) :
    WholeRead (D := D) (K := K) s L G
      (feedBeforePlacement reads s T L G onto W admission partner E).whole (hj s) := by
  intro v
  have hQ : entered (D := D) s (K.positive (j s) v) = frozenInputProjection reads s v := by
    unfold entered
    change (D.sigma (j s)).P ({s.val} ×ˢ univ) (K.positive (j s) v) = _
    rw [same, positive_eq A]
    rfl
  rw [hQ]
  exact (feedBeforePlacement_whole reads s T L G onto W admission partner E v).2

end QG.Scalar.Microscopic.PhysicalFrozenChart
