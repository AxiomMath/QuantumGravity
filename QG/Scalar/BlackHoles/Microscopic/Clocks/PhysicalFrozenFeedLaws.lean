import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockSignedCoordinates
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftFrozenField

/-! The original angle's rectangles and multiplier law give the old-feed
age cut and opening equality on the same selected recoil columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Recognition QG.Witness
open QG.Canonical QG.Canonical.BH.OldSource
open QG.ScalarModel.BH.IdleLaw (key)
open QG.Scalar.Barriers.ApertureCoherentLift (system_frozenOptical system_frozenOptical_apply)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFrozenChart

open QG.Canonical.BH.IdleLaw (Live Placement Chart Table RecoilSpace activeKey activated gamma)
open private positive_late from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedClockSignedCoordinates
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private appliedBlockProjection signedLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private cut from QG.Scalar.BlackHoles.Binding.Occupation.ReachedPositiveAnalysis

set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T} {K : Chart D}
  (A : OpeningAngle.Data a (activeKey B) (activated B T) K.positive D.cosine D.sine D.sigma)

include A in
private theorem positive_eq (j : ℕ) : K.positive j = signedLateProjection B true j := by
  ext v
  rw [A.physical]
  unfold OpeningAngle.half signedLateProjection
  unfold appliedBlockProjection
  split_ifs
  · change lateIso B.clock j (signedLeg B true j (OpeningAngle.block B j v)) =
      lateIso B.clock j (signedLeg B true j ((lateIso B.clock j).toContinuousLinearMap.adjoint v))
    rw [lateIso_adjoint]
    rfl
  · rfl

include A in
private theorem positive_sine_commute (j : ℕ) : Commute (K.positive j) (D.sine j) := by
  have hP := (K.halves j).1
  have hQ : K.positive j * D.Q j = K.positive j := by
    have he : D.Q j = lateProjection B.clock j :=
      ContinuousLinearMap.ext fun v => (D.fullLate j v).trans (lateProjection_apply B.clock j v).symm
    rw [positive_eq A, he]
    exact positive_late
  have hQ' : D.Q j * K.positive j = K.positive j := by
    have h := congrArg star hQ
    rwa [star_mul, (D.late j).1.star_eq, hP.1.star_eq] at h
  rw [(D.angle j).2]
  exact (clockProjection_boundedCommutes (D.sigma j) ⟨hP.2, hP.1⟩ (K.summand j).2.2
    (activated_sine_borel T)).mul_right (hQ.trans hQ'.symm)

private theorem optical_smul (j : ℕ) (q : Front.Fine) (t : ℝ) (v : x.H.E) :
    FrozenField.optical a j q (t • v) = t • FrozenField.optical a j q v := by
  unfold FrozenField.optical
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

variable (s : Live B) {hr : 0 < r s.val.1}
  {S : Sections x (T.atKey s).frame}
  (L : Labelled a (r s.val.1) hr S) (G : Split x.H x.H x.H)
  (U : x.H.E →L[ℂ] RecoilSpace x.H)

variable [IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [SFinite (a.released.placement (r s.val.1)).labelMeasure]

private abbrev entered (s : Live B) := (D.sigma s.val.1).P ({s.val} ×ˢ univ)

/-- The exact frozen read required of the whole recoil column. It is
only tested after the selected key projection in the positive half. -/
def WholeRead (hj : B.clock.s.floor ≤ s.val.1) : Prop :=
  ∀ v, lift L G (U (entered (D := D) s (K.positive s.val.1 v))) =ᵐ[measure a (r s.val.1)]
    fun q => FrozenField.optical a s.val.1 q.1 ((a.released.completed s.val.1 hj).positive true
      (OpeningAngle.block B s.val.1 (entered (D := D) s (K.positive s.val.1 v))) q)

include A in
/-- The opening law of the physical `Feed` follows from its frozen
whole-column read and the canonical angle on the same installed key. -/
theorem oldRead_installedOpening (hj : B.clock.s.floor ≤ s.val.1)
    (hWhole : WholeRead (D := D) (K := K) s L G U hj) (l : Fin (T.atKey s).orient) (v : x.H.E) :
    (fun q => PhysicalFeed.oldRead S G U l (entered (D := D) s (K.positive s.val.1 (D.sine s.val.1 v))) q)
      =ᵐ[volume] fun q => Real.sin (gamma (T.atKey s) q.1) •
        PhysicalFeed.oldRead S G U l (entered (D := D) s (K.positive s.val.1 v)) q := by
  let e := entered (D := D) s
  let P := K.positive s.val.1
  let y := P v
  let z := D.sine s.val.1 y
  have hy : P y = y := DFunLike.congr_fun (K.halves s.val.1).1.2 v
  have hc : P (D.sine s.val.1 v) = z := DFunLike.congr_fun (positive_sine_commute A s.val.1).eq v
  have hz : P z = z := by
    change P (D.sine s.val.1 y) = D.sine s.val.1 y
    rw [show P (D.sine s.val.1 y) = D.sine s.val.1 (P y) from
      DFunLike.congr_fun (positive_sine_commute A s.val.1).eq y, hy]
  have hrect (t : x.H.E) (ht : P t = t) :=
    (A.rectangles s.val.1 hj t ht s.val s.property univ MeasurableSet.univ).2
  obtain hreadY := hWhole v
  obtain hreadZ := hWhole (D.sine s.val.1 v)
  rw [hc] at hreadZ
  rw [hc]
  apply oldRead_opening G L U l
  filter_upwards [hreadY, hreadZ, hrect y hy, hrect z hz, A.working s.val.1 hj y hy] with q hy' hz' hye hze hw
  change lift L G (U (e z)) q = _ at hz'
  change lift L G (U (e y)) q = _ at hy'
  rw [hz', hy', hze, hye]
  by_cases hs : key q.1.1 = s.val
  · have he : activated B T (key q.1.1) q.2.1 = gamma (T.atKey s) q.2.1 := by
      rw [hs, activated, dite_eq_left s.property]
    simp only [hs, mem_univ, and_self, ite_true]
    rw [hw.2, he, optical_smul]
  · simp only [hs, false_and, ite_false, ← system_frozenOptical_apply, map_zero, smul_zero]

private theorem optical_norm (k : ℕ) (q : Front.Fine) (v : x.H.E) :
    ‖FrozenField.optical a k q v‖ = ‖v‖ :=
  (system_frozenOptical a k q).norm_map v

include A in
private theorem block_norm_on_positive {k : ℕ} (hk : B.clock.s.floor ≤ k) {v : x.H.E}
    (hv : K.positive k v = v) : ‖OpeningAngle.block B k v‖ = ‖v‖ := by
  let W := lateIso B.clock k
  let u := OpeningAngle.block B k v
  have hu : W (cut (B := B) k u) = v := by
    rw [A.physical, OpeningAngle.half, ite_eq_left hk] at hv
    exact hv
  have hcut : cut (B := B) k u = u := by
    have h := congrArg W.toContinuousLinearMap.adjoint hu
    rw [adjointIso] at h
    exact h.trans (show W.toContinuousLinearMap.adjoint v = u from lateIso_adjoint B.clock k v)
  rw [hcut] at hu
  exact (W.norm_map u).symm.trans (congrArg norm hu)

include A in
/-- The whole recoil field is isometric on the live positive key.
The angle's active rectangle rules out the literal unused-store part. -/
theorem whole_norm_on_key (hj : B.clock.s.floor ≤ s.val.1)
    (hWhole : WholeRead (D := D) (K := K) s L G U hj) (v : x.H.E) :
    ‖U (entered (D := D) s (K.positive s.val.1 v))‖ = ‖entered (D := D) s (K.positive s.val.1 v)‖ := by
  let C := a.released.completed s.val.1 hj
  let e := entered (D := D) s
  let P := K.positive s.val.1
  let y := P v
  let u := e y
  let k := OpeningAngle.block B s.val.1 u
  have hy : P y = y := DFunLike.congr_fun (K.halves s.val.1).1.2 v
  have hp : P u = u := by
    change P (e y) = _
    rw [show P (e y) = e (P y) from DFunLike.congr_fun
      ((K.summand s.val.1).2.2 _ ((measurableSet_singleton _).prod MeasurableSet.univ)).eq y, hy]
  have hz : C.store k = 0 := (A.rectangles s.val.1 hj y hy s.val s.property univ MeasurableSet.univ).1
  let N := (B.clockEntry.reversal s.val.1 hj).negativeJoined
  have hn : N k = 0 := norm_eq_zero.mp ((C.unusedNorm k).symm.trans (by rw [hz, norm_zero]))
  have hc : ‖C.positive true k‖ = ‖k‖ := by
    change ‖C.coefficient k‖ = _
    rw [C.norm, eq_sub_of_add_eq (B.clockEntry.reversal s.val.1 hj).joinedSum]
    change ‖k - N k‖ = ‖k‖
    rw [hn, sub_zero]
  change ‖U u‖ = ‖u‖
  calc
    ‖U u‖ = ‖lift L G (U u)‖ := ((lift L G).norm_map _).symm
    _ = ‖C.positive true k‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      filter_upwards [hWhole v] with q hq
      change lift L G (U u) q = FrozenField.optical a s.val.1 q.1 (C.positive true k q) at hq
      exact (congrArg norm hq).trans (optical_norm _ _ _)
    _ = ‖u‖ := hc.trans (block_norm_on_positive A hj hp)

private theorem key_age_product {I : Set ℝ} (hI : MeasurableSet I) :
    (D.sigma s.val.1).P (univ ×ˢ I) * entered (D := D) s = (D.sigma s.val.1).P ({s.val} ×ˢ I) := by
  rw [show entered (D := D) s = (D.sigma s.val.1).P ({s.val} ×ˢ univ) from rfl,
    ← (D.sigma s.val.1).inter _ _ (MeasurableSet.univ.prod hI)
      ((measurableSet_singleton _).prod MeasurableSet.univ)]
  congr 1
  ext q
  simp [and_comm]

include A in
/-- The whole recoil field sees the literal age selection at every centre,
with the same active key and opening realization. -/
theorem whole_ageMask (hj : B.clock.s.floor ≤ s.val.1)
    (hWhole : WholeRead (D := D) (K := K) s L G U hj)
    (v : x.H.E) {I : Set ℝ} (hI : MeasurableSet I) :
    (fun q => U ((D.sigma s.val.1).P (univ ×ˢ I) (entered (D := D) s (K.positive s.val.1 v))) q)
      =ᵐ[volume] fun q => if q.1 ∈ I then U (entered (D := D) s (K.positive s.val.1 v)) q else 0 := by
  let P := K.positive s.val.1
  let e := entered (D := D) s
  let d := (D.sigma s.val.1).P (univ ×ˢ I)
  let y := P v
  let u := e y
  let z := d u
  have hy : P y = y := DFunLike.congr_fun (K.halves s.val.1).1.2 v
  have hz : e (P (d v)) = z := by
    rw [show P (d v) = d (P v) from DFunLike.congr_fun
      ((K.summand s.val.1).2.2 _ (MeasurableSet.univ.prod hI)).eq v]
    have he : MeasurableSet ({s.val} ×ˢ (univ : Set ℝ)) :=
      (measurableSet_singleton _).prod MeasurableSet.univ
    have hd : MeasurableSet ((univ : Set IdleLaw.Setting) ×ˢ I) := MeasurableSet.univ.prod hI
    have hcomm : e * d = d * e := by
      change (D.sigma s.val.1).P _ * (D.sigma s.val.1).P _ = _
      rw [← (D.sigma s.val.1).inter _ _ he hd, ← (D.sigma s.val.1).inter _ _ hd he, inter_comm]
    exact DFunLike.congr_fun hcomm y
  have hrect (E : Set ℝ) (hE : MeasurableSet E) :=
    (A.rectangles s.val.1 hj y hy s.val s.property E hE).2
  let C := a.released.completed s.val.1 hj
  have hZ := hWhole (d v)
  change lift L G (U (e (P (d v)))) =ᵐ[measure a (r s.val.1)] fun q =>
    FrozenField.optical a s.val.1 q.1 (C.positive true (OpeningAngle.block B s.val.1 (e (P (d v)))) q) at hZ
  rw [hz] at hZ
  apply of_lift_ageMask L G hI
  filter_upwards [hWhole v, hZ, hrect univ MeasurableSet.univ, hrect I hI] with q hu hcut hu' hz'
  have hdu : z = (D.sigma s.val.1).P ({s.val} ×ˢ I) y :=
    DFunLike.congr_fun (key_age_product (D := D) s hI) y
  rw [hcut, hu, hdu, hz', hu']
  by_cases hmem : q.2.1 ∈ I <;> simp [hmem, ← system_frozenOptical_apply]

end QG.Scalar.Microscopic.PhysicalFrozenChart
