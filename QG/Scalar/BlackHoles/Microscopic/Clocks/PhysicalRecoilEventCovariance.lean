import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryFeedMomentum
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilPrecutSupport

/-! Exact momentum selection through the original time-dependent
continuation and final common restoration. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Feed Opening RecoilSpace RecoilTransform seed)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalRecoilEventCovariance

open PhysicalRecoilMomentum (restored restored_ae restored_fourier_supported continuedInput)
open PhysicalRecoilSpatialCut (timeFibre timeFibre_fourier_support)
open PhysicalPackedCoefficientSynthesis (JointContinuation)
open PhysicalStationaryInsertionMomentum (residualEvent residualEvent_measurable)
open QG.Scalar.Binding
open QG.Scalar.Scattering (wave_extensionality)
open private continuedInput_eq_terms placeTerm fibreTerm fibreTerm_norm fibreTerm_measurable
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilPrecutSupport
open private restored_unrestoredInput from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalRecoilMomentum
open private fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

/-- Selection on the external spatial momentum of the original Fourier
class. The pair of input sections is specified by equality almost
everywhere in the original Lebesgue measure on time and space. -/
def FourierSelection (T : RecoilTransform H) (S : Set Space3) (u u' : RecoilSpace H) : Prop :=
  ∀ᵐ q ∂(volume : Measure Four),
    T.fourier u' q = if q.2 ∈ S then T.fourier u q else 0

private theorem selection_support (T : RecoilTransform H) {S : Set Space3}
    {u u' : RecoilSpace H} (h : FourierSelection T S u u') :
    (∀ᵐ q ∂(volume : Measure Four), q.2 ∉ S → T.fourier u' q = 0) ∧
    (∀ᵐ q ∂(volume : Measure Four), q.2 ∉ Sᶜ → T.fourier (u - u') q = 0) := by
  constructor
  · exact h.mono fun q hq hm => by rw [hq, ite_eq_right hm]
  · rw [map_sub]
    filter_upwards [Lp.coeFn_sub (T.fourier u) (T.fourier u'), h] with q hsub hq hm
    rw [hsub, Pi.sub_apply, hq, ite_eq_left (not_not.mp hm), sub_self]

/-- The exact input selection is preserved by a bounded operator acting
only in time and in the vector fibre. -/
theorem FourierSelection.timeFibre (T : RecoilTransform H) {S : Set Space3}
    (hS : MeasurableSet S) (C : ℝ) (A : ℝ → Op H)
    (hn : ∀ t, ‖A t‖ ≤ C) (hm : ∀ v, StronglyMeasurable (fun t => A t v))
    {u u' : RecoilSpace H} (h : FourierSelection T S u u') :
    FourierSelection T S (PhysicalRecoilSpatialCut.timeFibre C A hn hm u) (PhysicalRecoilSpatialCut.timeFibre C A hn hm u') := by
  obtain ⟨hpos, hneg⟩ := selection_support T h
  have hp := timeFibre_fourier_support T C A hn hm u' hS hpos
  have hd := timeFibre_fourier_support T C A hn hm (u - u') hS.compl hneg
  rw [map_sub, map_sub] at hd
  filter_upwards [hp, hd, Lp.coeFn_sub (T.fourier (PhysicalRecoilSpatialCut.timeFibre C A hn hm u))
    (T.fourier (PhysicalRecoilSpatialCut.timeFibre C A hn hm u'))] with q hp hd he
  by_cases hq : q.2 ∈ S
  · rw [ite_eq_left hq]
    rw [he, Pi.sub_apply, sub_eq_zero] at hd
    exact (hd (fun h => h hq)).symm
  · rw [ite_eq_right hq, hp hq]

variable {c : Constants} {x : Realized c}

private theorem restored_sub (u u' : RecoilSpace x.H) :
    restored (u - u') = restored u - restored u' := by
  apply Lp.ext
  filter_upwards [restored_ae (u - u'), restored_ae u, restored_ae u', Lp.coeFn_sub u u',
    Lp.coeFn_sub (restored u) (restored u')] with q h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₅, Pi.sub_apply, h₂, h₃, h₄, Pi.sub_apply, map_sub]

/-- A spatial Fourier selection before restoration is precisely the
shifted residual projection after restoration. -/
theorem restored_fourier_selection (T : RecoilTransform x.H) {U : Set Space3}
    (hU : MeasurableSet U) {u u' : RecoilSpace x.H}
    (h : FourierSelection T ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U) u u') :
    ∀ᵐ q ∂(volume : Measure Four),
      T.fourier (restored u') q =
        RowMomentum.cut x (residualEvent c U q.2) (T.fourier (restored u) q) := by
  let S := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
  have hS : MeasurableSet S := (measurable_const_smul (c.hbar / c.length)) hU
  obtain ⟨hpos, hneg⟩ := selection_support T h
  have hp := restored_fourier_supported T u' hS hpos
  have hd := restored_fourier_supported T (u - u') hS.compl hneg
  rw [restored_sub, map_sub] at hd
  filter_upwards [hp, hd, Lp.coeFn_sub (T.fourier (restored u)) (T.fourier (restored u'))]
    with q hp hd he
  rw [he, Pi.sub_apply] at hd
  let X := T.fourier (restored u) q
  let Y := T.fourier (restored u') q
  apply wave_extensionality x.F
  intro n
  have hSub : x.F.wave n (X - Y) =ᵐ[volume] x.F.wave n X - x.F.wave n Y := by
    rw [sub_eq_add_neg X Y]
    filter_upwards [(fockSections x).wave_add n X (-Y),
      (fockSections x).wave_smul n (-1 : ℂ) Y] with k hadd hneg
    change x.F.wave n (X + -Y) k = _
    change x.F.wave n (X + -Y) k = (x.F.wave n X + x.F.wave n (-Y)) k at hadd
    change x.F.wave n (-1 • Y) k = (-1 • x.F.wave n Y) k at hneg
    have hNeg : x.F.wave n (-Y) k = -x.F.wave n Y k := by
      simpa only [neg_one_smul, Pi.neg_apply] using hneg
    rw [hadd]
    change x.F.wave n X k + x.F.wave n (-Y) k = x.F.wave n X k - x.F.wave n Y k
    rw [hNeg, sub_eq_add_neg]
  filter_upwards [hp n, hd n, hSub,
    RowMomentum.cut_wave x (residualEvent_measurable (c := c) hU q.2) n X] with k hp hd hs hcut
  funext σ
  change x.F.wave n Y k σ = _
  rw [hcut]
  by_cases hm : Body.momentum c k ∈ residualEvent c U q.2
  · rw [ite_eq_left hm]
    have hZero : x.F.wave n (X - Y) k σ = 0 := by
      by_contra hn
      exact (hd σ hn) hm
    rw [show x.F.wave n (X - Y) k σ = x.F.wave n X k σ - x.F.wave n Y k σ
      from congrFun hs σ, sub_eq_zero] at hZero
    exact hZero.symm
  · rw [ite_eq_right hm, Pi.zero_apply]
    by_contra hn
    exact hm (hp σ hn)

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b}
  (G : Feed p P)

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

/-- Each genuine precut old component is an input to one of the
time-dependent linear terms of the original continuation. The physical
opening and body operations preserve its external Fourier selection. -/
theorem continuedInput_selection
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t => P.join.mix t u))
    {S : Set Space3} (hS : MeasurableSet S) {v v' : x.H.E} {z : Slot}
    (R : JointContinuation G v z) (R' : JointContinuation G v' z)
    (hOld : ∀ i, FourierSelection G.recoil S (G.precut.apply (G.old i v))
      (G.precut.apply (G.old i v'))) (a : PartnerFrame.Signs) :
    ∀ᵐ g ∂P.frame.μ, FourierSelection G.recoil S (continuedInput R g a)
      (continuedInput R' g a) := by
  filter_upwards [continuedInput_eq_terms G hJoin R a, continuedInput_eq_terms G hJoin R' a]
    with g hg hg'
  let W i := G.recoil.fourier (placeTerm G hJoin v z g a i)
  let W' i := G.recoil.fourier (placeTerm G hJoin v' z g a i)
  rw [FourierSelection, hg, hg', map_sum, map_sum]
  have hTerms : ∀ᵐ q ∂(volume : Measure Four), ∀ i,
      W' i q = if q.2 ∈ S then W i q else 0 := by
    apply ae_all_iff.mpr
    intro i
    exact FourierSelection.timeFibre G.recoil hS (‖G.place z i.1‖ * (2 * ‖seed G g a i.2‖))
      (fibreTerm G z g a i.1 i.2) (fibreTerm_norm G z g a i.1 i.2)
      (fibreTerm_measurable G hJoin z g a i.1 i.2) (hOld i.2)
  filter_upwards [hTerms, Lp.coeFn_fun_finsetSum Finset.univ W,
    Lp.coeFn_fun_finsetSum Finset.univ W'] with q hTerms hSum hSum'
  change (∑ i, W' i) q = if q.2 ∈ S then (∑ i, W i) q else 0
  rw [hSum, hSum']
  by_cases hm : q.2 ∈ S
  · rw [ite_eq_left hm]
    exact Finset.sum_congr rfl fun i _ => (hTerms i).trans (ite_eq_left hm)
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun i _ => (hTerms i).trans (ite_eq_right hm)

/-- The full restored momentum projection at almost every original
Haar frame and almost every recoil coordinate. -/
theorem nested_transform_selection
    (hJoin : ∀ u : P.join.total.E, StronglyMeasurable (fun t => P.join.mix t u))
    {U : Set Space3} (hU : MeasurableSet U) {v v' : x.H.E} {z : Slot}
    (R : JointContinuation G v z) (R' : JointContinuation G v' z)
    (hOld : ∀ i, FourierSelection G.recoil ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
      (G.precut.apply (G.old i v)) (G.precut.apply (G.old i v'))) (a : PartnerFrame.Signs) :
    ∀ᵐ g ∂P.frame.μ, ∀ᵐ q ∂(volume : Measure Four),
      R'.transform a (g,q) = RowMomentum.cut x (residualEvent c U q.2) (R.transform a (g,q)) := by
  have hS := (measurable_const_smul (c.hbar / c.length)) hU
  filter_upwards [continuedInput_selection G hJoin hS R R' hOld a, R.transform_ae, R'.transform_ae]
    with g hg he he'
  have hSel := restored_fourier_selection G.recoil hU hg
  rw [show restored (continuedInput R g a) = R.input g a from restored_unrestoredInput _,
    show restored (continuedInput R' g a) = R'.input g a from restored_unrestoredInput _] at hSel
  filter_upwards [hSel, he a, he' a] with q hs hq hq'
  change R'.transform a (g,q) = _ at hq' ⊢
  rw [hq']
  exact hs.trans (congrArg _ hq.symm)

end QG.Scalar.Microscopic.PhysicalRecoilEventCovariance
