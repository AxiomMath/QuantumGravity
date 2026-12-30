import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOriginalIncidentMomentum

/-! The exact stationary whole-input selection in the physical fine-label
and recoil coordinates of the constructed source. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Canonical.BH.OldSource QG.Recognition QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Feed Live RecoilSpace RecoilTransform)
open QG.Scalar.Records.RotorFubini (productFubini)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalRecoilEventCovariance

open PhysicalFrozenChart
open OpeningInactiveStore (ReleasedRead)
open PhysicalStationaryLink (FeedInputs source)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

private theorem recoil_kernel_fibre_map {H K : Hilbert} (A : H.E →L[ℂ] K.E)
    {u : Four → H.E} (hu : Integrable u) (p : Four) :
    recoilFourier (H := K) (fun q => A (u q)) p.1 p.2 =
      A (recoilFourier (H := H) u p.1 p.2) := by
  let phase (q : Four) := recoilPhase q.1 p.1 q.2 p.2
  have hc : Continuous phase := by
    unfold phase recoilPhase cis
    fun_prop
  have hnorm (q : Four) : ‖phase q‖ ≤ ‖((2 : ℂ) * (Real.pi : ℂ)) ^ 2‖⁻¹ := by
    simp only [phase, recoilPhase, norm_div, cis, Complex.norm_exp_I_mul_ofReal, one_div, le_rfl]
  have hi : Integrable (fun q => phase q • u q) :=
    hu.bdd_smul _ hc.aestronglyMeasurable (ae_of_all _ hnorm)
  change (∫ q : Four, phase q • A (u q)) = A (∫ q : Four, phase q • u q)
  simpa only [map_smul] using A.integral_comp_comm hi

private theorem recoil_fibre_map {H K : Hilbert} (T : RecoilTransform H)
    (V : RecoilTransform K) (A : H.E →L[ℂ] K.E) (u : RecoilSpace H) :
    V.fourier (A.compLp u) = A.compLp (T.fourier u) := by
  let L : RecoilSpace H →L[ℂ] RecoilSpace K := A.compLpL 2 volume
  let E : Set (RecoilSpace H) := {u | V.fourier (L u) = L (T.fourier u)}
  have hclosed : IsClosed E := isClosed_eq
    (V.fourier.continuous.comp L.continuous) (L.continuous.comp T.fourier.continuous)
  let simple := (Lp.simpleFunc H.E 2 (volume : Measure Four) : Set (RecoilSpace H))
  have hsimple : simple ⊆ E := by
    intro u hu
    let v : Lp.simpleFunc H.E 2 (volume : Measure Four) := ⟨u, hu⟩
    have hi : Integrable (⇑u) :=
      ((SimpleFunc.memLp_iff_integrable (by norm_num) (by norm_num)).mp
        (Lp.simpleFunc.memLp v)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun v)
    have hL : Integrable (⇑(A.compLp u)) :=
      (A.integrable_comp hi).congr (Filter.EventuallyEq.symm (A.coeFn_compLp u))
    change V.fourier (A.compLp u) = A.compLp (T.fourier u)
    apply Lp.ext
    filter_upwards [T.kernel u hi, V.kernel (A.compLp u) hL, A.coeFn_compLp (T.fourier u)]
      with p hp hAp hA
    rw [hAp, hA, hp, ← recoil_kernel_fibre_map A hi]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLp u] with q hq
    rw [hq]
  exact closure_minimal hsimple hclosed ((Lp.simpleFunc.dense (by norm_num)) u)

section Native

variable {H : Hilbert} (μ : Measure Front.Fine)

private abbrev ν := (volume : Measure Four)
private abbrev Lab := Lp H.E 2 μ
private abbrev Native := Lp H.E 2 (μ.prod ν)
variable [IsSeparable μ] [SFinite μ]

private abbrev Fibres := RecoilSpace (Hilbert.mk (Lab (H := H) μ))

private def toFibres (g : Native (H := H) μ) : Fibres (H := H) μ :=
  productFubini ν μ (Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap g)

private def fromFibres (g : Fibres (H := H) μ) : Native (H := H) μ :=
  Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap ((productFubini ν μ).symm g)

private theorem toFibres_fromFibres (g : Fibres (H := H) μ) :
    toFibres μ (fromFibres μ g) = g := by
  unfold toFibres fromFibres
  rw [← Lp.compMeasurePreserving_comp_apply]
  change productFubini ν μ (Lp.compMeasurePreserving id (MeasurePreserving.id _)
    ((productFubini ν μ).symm g)) = g
  rw [Lp.compMeasurePreserving_id_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The original negative-phase recoil transform with the fine labels
kept as vector coordinates on their physical measure. -/
def nativeRecoilFourier (g : Native (H := H) μ) : Native (H := H) μ :=
  fromFibres μ ((QG.Scalar.Microscopic.RecoilTransform.canonical (H := Hilbert.mk (Lab (H := H) μ))).fourier
    (toFibres μ g))

end Native

open private atRecoil from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenChart

section Labelled

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {s : ScalarModel.BH.IdleLaw.Setting} {hr : 0 < r s.1}
  {n m : ℕ} {frames : Canonical.BH.IdleLaw.Frames s n m} {S : Sections x frames}
  (L : Labelled a (r s.1) hr S) (D : Split x.H x.H x.H)
  [IsSeparable (a.released.placement (r s.1)).labelMeasure]
  [SFinite (a.released.placement (r s.1)).labelMeasure]

local notation "μnative" => (a.released.placement (r s.1)).labelMeasure

/-- The literal labelled lifting acts at fixed recoil coordinates and
therefore commutes with the original Fourier transform. -/
theorem nativeRecoilFourier_lift (T : RecoilTransform x.H) (u : RecoilSpace x.H) :
    nativeRecoilFourier μnative (lift L D u) = lift L D (T.fourier u) := by
  have hLift (v : RecoilSpace x.H) : lift L D v = fromFibres μnative (atRecoil L D v) := rfl
  rw [hLift u, nativeRecoilFourier, toFibres_fromFibres, hLift (T.fourier u)]
  exact congrArg (fromFibres μnative)
    (recoil_fibre_map (H := x.H) (K := Hilbert.mk (Lab (H := x.H) μnative))
      T _ (read L D).toContinuousLinearMap u)

private theorem lifted_selection_iff (T : RecoilTransform x.H) {E : Set Space3}
    {u u' : RecoilSpace x.H} :
    FourierSelection T E u u' ↔
      ∀ᵐ q ∂(volume : Measure Four), ∀ᵐ p ∂μnative,
        nativeRecoilFourier μnative (lift L D u') (p,q) =
          if q.2 ∈ E then nativeRecoilFourier μnative (lift L D u) (p,q) else 0 := by
  rw [nativeRecoilFourier_lift L D T u, nativeRecoilFourier_lift L D T u']
  constructor
  · intro h
    filter_upwards [h, lift_fibre L D (T.fourier u), lift_fibre L D (T.fourier u')] with q hq h₁ h₂
    by_cases hE : q.2 ∈ E
    · filter_upwards [h₁, h₂] with p hp hp'
      change lift L D (T.fourier u') (p,q) =
        (if q.2 ∈ E then lift L D (T.fourier u) (p,q) else 0)
      rw [hp, hp', ite_eq_left hE, hq, ite_eq_left hE]
    · rw [ite_eq_right hE] at hq
      filter_upwards [h₂, Lp.coeFn_zero (E := x.H.E) (p := 2) (μ := μnative)] with p hp hp₀
      change lift L D (T.fourier u') (p,q) =
        (if q.2 ∈ E then lift L D (T.fourier u) (p,q) else 0)
      rw [hp, hq, map_zero, hp₀, ite_eq_right hE]
      rfl
  · intro h
    filter_upwards [h, lift_fibre L D (T.fourier u), lift_fibre L D (T.fourier u')] with q hq h₁ h₂
    apply (read L D).injective
    apply Lp.ext
    by_cases hE : q.2 ∈ E
    · rw [ite_eq_left hE]
      filter_upwards [hq, h₁, h₂] with p hp hp₁ hp₂
      change lift L D (T.fourier u') (p,q) =
        (if q.2 ∈ E then lift L D (T.fourier u) (p,q) else 0) at hp
      rwa [hp₁, hp₂, ite_eq_left hE] at hp
    · rw [ite_eq_right hE, map_zero]
      filter_upwards [hq, h₂, Lp.coeFn_zero (E := x.H.E) (p := 2) (μ := μnative)] with p hp hp₂ hp₀
      change lift L D (T.fourier u') (p,q) =
        (if q.2 ∈ E then lift L D (T.fourier u) (p,q) else 0) at hp
      rw [hp₂, ite_eq_right hE] at hp
      exact hp.trans hp₀.symm

end Labelled

section Stationary

open private opticalColumn opticalColumn_memLp inputCoefficients hr j from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeedBeforePlacement
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open QG.Canonical.BH.IdleLaw (Table Bodies Exit)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

variable (key : Live B)
  [IsSeparable (a.released.placement (r (j key))).labelMeasure]
  [SFinite (a.released.placement (r (j key))).labelMeasure]

/-- The original completed coefficient after the original live positive
key projection and the labelwise frozen optical operation. -/
def frozenNativeColumn (T : Table B) (v : x.H.E) :
    Lp x.H.E 2 (measure a (r (j key))) :=
  (opticalColumn_memLp reads key T v).toLp (opticalColumn reads key v)

private theorem preplacement_frozenNativeColumn {T : Table B}
    {S : Sections x (T.atKey key).frame}
    (L : Labelled a (r (j key)) (hr key) S) (D : Split x.H x.H x.H)
    (onto : Function.Surjective L.labels)
    {b : Radius} {p : Body.Calibration b}
    (W : Bodies p (T.atKey key)) (admission : PartnerEntry.Admission (T.atKey key).axes S)
    (partner : PartnerBody.Data x p (T.atKey key).d (T.atKey key).partnerFrame
      W.τ W.C W.axis W.large) (E : Exit (T.atKey key)) (v : x.H.E) :
    let G := feedBeforePlacement reads key T L D onto W admission partner E
    lift L D (G.whole v) = frozenNativeColumn reads key T v := by
  let G := feedBeforePlacement reads key T L D onto W admission partner E
  let Q := frozenInputProjection reads key
  have hQ (z : x.H.E) : Q (Q z) = Q z :=
    DFunLike.congr_fun (frozenInputProjection_project reads key).isIdempotentElem.eq z
  have hRead (z : x.H.E) := feedBeforePlacement_whole reads key T L D onto W admission partner E z
  have hG : G.whole v = G.whole (Q v) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply norm_eq_zero.mp
    rw [(hRead (v - Q v)).1, map_sub, hQ, sub_self, norm_zero]
  have hC : inputCoefficients reads key v =
      (a.released.completed (j key) key.property.1.1).positive true
        (OpeningAngle.block B (j key) (Q v)) := by
    change (a.released.completed (j key) key.property.1.1).coefficient
      ((lateIso B.clock (j key)).toContinuousLinearMap.adjoint (Q v)) = _
    rw [lateIso_adjoint]
    rfl
  change lift L D (G.whole v) = frozenNativeColumn reads key T v
  rw [hG]
  apply Lp.ext
  filter_upwards [(hRead v).2, (opticalColumn_memLp reads key T v).coeFn_toLp] with q hq hc
  change lift L D (G.whole (Q v)) q = _ at hq
  change frozenNativeColumn reads key T v q = opticalColumn reads key v q at hc
  rw [hq, hc]
  unfold opticalColumn
  rw [hC]
  rfl

private theorem preplacement_selection_iff_native {T : Table B}
    {S : Sections x (T.atKey key).frame}
    (L : Labelled a (r (j key)) (hr key) S) (D : Split x.H x.H x.H)
    (onto : Function.Surjective L.labels)
    {b : Radius} {p : Body.Calibration b}
    (W : Bodies p (T.atKey key)) (admission : PartnerEntry.Admission (T.atKey key).axes S)
    (partner : PartnerBody.Data x p (T.atKey key).d (T.atKey key).partnerFrame
      W.τ W.C W.axis W.large) (exit : Exit (T.atKey key)) {E : Set Space3} {v v' : x.H.E} :
    let G := feedBeforePlacement reads key T L D onto W admission partner exit
    FourierSelection G.recoil E (G.whole v) (G.whole v') ↔
      ∀ᵐ q ∂(volume : Measure Four),
        ∀ᵐ l ∂(a.released.placement (r (j key))).labelMeasure,
        nativeRecoilFourier (a.released.placement (r (j key))).labelMeasure
          (frozenNativeColumn reads key T v') (l,q) =
          if q.2 ∈ E then
            nativeRecoilFourier (a.released.placement (r (j key))).labelMeasure
              (frozenNativeColumn reads key T v) (l,q) else 0 := by
  dsimp only
  rw [lifted_selection_iff L D,
    preplacement_frozenNativeColumn reads key L D onto W admission partner exit v,
    preplacement_frozenNativeColumn reads key L D onto W admission partner exit v']

end Stationary

section Source

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
  {C : IncidentCalibration.OnInputs a} {A : PhysicalStationaryOpening.Family B}
  [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (inputs : ∀ key : Live B, FeedInputs (p := p) C A key)
  (key : Live B)

local notation "G" => source reads inputs key
local notation "μnative" => (a.released.placement (r key.val.1)).labelMeasure

/-- A measurable momentum selection on the original whole source is
equivalent to its literal test on the completed native incident column.
In particular, the test requests no action on any individual old section. -/
theorem source_fourierSelection_iff_native {U : Set Space3} {v v' : x.H.E} :
    FourierSelection (G).recoil ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
      ((G).whole v) ((G).whole v') ↔
      ∀ᵐ q ∂(volume : Measure Four), ∀ᵐ l ∂μnative,
        nativeRecoilFourier μnative (frozenNativeColumn reads key A.table v') (l,q) =
          if (c.hbar / c.length) • q.2 ∈ U then
            nativeRecoilFourier μnative (frozenNativeColumn reads key A.table v) (l,q) else 0 := by
  unfold source
  exact preplacement_selection_iff_native reads key _ _ _ _ _ _ _

end Source

end QG.Scalar.Microscopic.PhysicalRecoilEventCovariance
