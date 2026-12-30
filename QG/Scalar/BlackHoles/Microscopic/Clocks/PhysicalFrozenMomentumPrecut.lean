import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilEventCovariance
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeedBeforePlacement

/-! Momentum selection through the constant old read and the actual
precut of the frozen physical feed. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition
open QG.Canonical QG.Canonical.BH.OldSource
open QG.Canonical.BH.IdleLaw (Opening Live Table Bodies Exit RecoilSpace RecoilTransform)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalRecoilEventCovariance

open PhysicalRecoilSpatialCut (timeFibre timeFibre_ae)
open PhysicalPolygonResidualSupport (recoil_commute_compLp)
open private precutTransform precutTransform_eq from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private insertion from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeed
open OpeningInactiveStore (ReleasedRead)
open PhysicalFrozenChart (feedBeforePlacement)
open private hr j from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeedBeforePlacement

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

/-- A constant bounded fibre map retains every external spatial Fourier
selection. This uses the actual signed recoil transform. -/
theorem FourierSelection.compLp (T : RecoilTransform H) (A : Op H) {S : Set Space3}
    {u u' : RecoilSpace H} (h : FourierSelection T S u u') :
    FourierSelection T S (A.compLp u) (A.compLp u') := by
  unfold FourierSelection at h ⊢
  rw [recoil_commute_compLp, recoil_commute_compLp]
  filter_upwards [A.coeFn_compLp (T.fourier u), A.coeFn_compLp (T.fourier u'), h]
    with q hu hu' hq
  rw [hu, hu', hq]
  split_ifs <;> simp only [map_zero]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s} {b : Radius} {p : Body.Calibration b}

/-- The actual precut preserves the external event. Its scalar age
guard acts only in time, its translating cut is multiplication in the
original Fourier representation, and its old-sector cut is constant
on the vector fibre. -/
theorem precut_selection (G : QG.Canonical.BH.IdleLaw.Feed p P)
    {S : Set Space3} (hS : MeasurableSet S) {u u' : RecoilSpace x.H}
    (h : FourierSelection G.recoil S u u') :
    FourierSelection G.recoil S (G.precut.apply u) (G.precut.apply u') := by
  let A (t : ℝ) : Op x.H := P.radial t • ContinuousLinearMap.id ℂ x.H.E
  have hn (t : ℝ) : ‖A t‖ ≤ 1 := by
    rw [show ‖A t‖ = ‖P.radial t‖ * ‖ContinuousLinearMap.id ℂ x.H.E‖ from norm_smul _ _,
      Real.norm_of_nonneg (G.precut.guardBounds t).1]
    exact (mul_le_mul_of_nonneg_right (G.precut.guardBounds t).2 (norm_nonneg _)).trans
      (by rw [one_mul]; exact ContinuousLinearMap.norm_id_le)
  have hm (v : x.H.E) : StronglyMeasurable (fun t => A t v) := by
    change StronglyMeasurable (fun t => P.radial t • v)
    exact ((G.precut.guardSmooth 0).continuous.smul continuous_const).stronglyMeasurable
  have hGuarded (v : RecoilSpace x.H) : G.precut.guarded v = timeFibre 1 A hn hm v := by
    apply Lp.ext
    exact (G.precut.guarded_ae v).trans (timeFibre_ae 1 A hn hm v).symm
  have hGuard := FourierSelection.timeFibre G.recoil hS 1 A hn hm h
  rw [← hGuarded, ← hGuarded] at hGuard
  let T := precutTransform (G := G)
  have ht : T.fourier = G.recoil.fourier := precutTransform_eq (G := G)
  let R (v : RecoilSpace x.H) :=
    T.fourier.symm (Precut.retainFourier s (T.fourier (G.precut.guarded v)))
  have hR (v : RecoilSpace x.H) : G.recoil.fourier (R v) =
      Precut.retainFourier s (G.recoil.fourier (G.precut.guarded v)) := by
    rw [← ht]
    exact T.fourier.apply_symm_apply _
  have hRet : FourierSelection G.recoil S (R u) (R u') := by
    unfold FourierSelection at hGuard ⊢
    rw [hR, hR]
    filter_upwards [Precut.retainFourier_ae s (G.recoil.fourier (G.precut.guarded u)),
      Precut.retainFourier_ae s (G.recoil.fourier (G.precut.guarded u')), hGuard]
      with q hu hu' hg
    rw [hu, hu']
    by_cases hWin : q ∈ Precut.translatingWindow s
    · rw [indicator_of_mem hWin, indicator_of_mem hWin, hg]
    · rw [indicator_of_notMem hWin, indicator_of_notMem hWin]
      simp
  exact FourierSelection.compLp G.recoil G.precut.fibre hRet

/-- The exact remaining physical comparison can be given on the single
whole recoil field of the same frozen source, before choosing any
orientation or applying the precut. -/
theorem oldRead_selection (S : Sections x P.frame) (D : Split x.H x.H x.H)
    (T : RecoilTransform x.H) (G : x.H.E →L[ℂ] RecoilSpace x.H) {U : Set Space3}
    {v v' : x.H.E} (h : FourierSelection T U (G v) (G v')) (i : Fin P.orient) :
    FourierSelection T U (PhysicalFeed.oldRead S D G i v) (PhysicalFeed.oldRead S D G i v') :=
  FourierSelection.compLp T (insertion S D i).adjoint h

section Frozen

variable {a : QG.Canonical.BH.Inputs B}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (key : Live B) (T : Table B)
  {S : Sections x (T.atKey key).frame}
  (L : Labelled a (r (j key)) (hr key) S) (D : Split x.H x.H x.H)
  [IsSeparable (a.released.placement (r (j key))).labelMeasure]
  [SFinite (a.released.placement (r (j key))).labelMeasure]
  (onto : Function.Surjective L.labels)
  (W : Bodies p (T.atKey key)) (admission : PartnerEntry.Admission (T.atKey key).axes S)
  (partner : PartnerBody.Data x p (T.atKey key).d (T.atKey key).partnerFrame
    W.τ W.C W.axis W.large) (E : Exit (T.atKey key))

local notation "G" => feedBeforePlacement reads key T L D onto W admission partner E

/-- The physical preplacement source builds each old section from the
same whole recoil field by a fixed fibre adjoint. -/
theorem preplacement_old_selection {U : Set Space3} (hU : MeasurableSet U)
    {v v' : x.H.E} (h : FourierSelection (G).recoil U ((G).whole v) ((G).whole v'))
    (i : Fin (T.atKey key).orient) :
    FourierSelection (G).recoil U ((G).precut.apply ((G).old i v))
      ((G).precut.apply ((G).old i v')) := by
  apply precut_selection _ hU
  unfold feedBeforePlacement
  exact oldRead_selection S D _ _ h i

end Frozen

end QG.Scalar.Microscopic.PhysicalRecoilEventCovariance
