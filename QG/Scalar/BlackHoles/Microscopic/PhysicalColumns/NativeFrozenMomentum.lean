import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryIncidentCoordinates

/-! The exact momentum selection on the completed input to the frozen optical read. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical QG.Canonical.BH.OldSource QG.Recognition
open QG.ScalarModel.BH.IdleLaw (key opens)
open QG.Canonical.BH.IdleLaw (Live Table)
open QG.Canonical.ReleasedColumn (ReleaseIndex completedMomentum)
open QG.Scalar.Barriers.ApertureCoherentLift (system_frozenOptical)
open QG.Scalar.Records.RotorFubini (productFubini)
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalRecoilEventCovariance

open OpeningInactiveStore (ReleasedRead)
open PhysicalStationaryLink (FeedInputs source)
open PhysicalFrozenChart (frozenInputProjection)
open private freezeTag freezeTag_valid freezeTag_centre release_on_frozen unmodulate
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenMeasurable
open private hr inputCoefficients inputCoefficients_on_key opticalColumn opticalColumn_memLp
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeedBeforePlacement
open private lateIso lateIso_adjoint from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection
open private toFibres fromFibres toFibres_fromFibres recoil_fibre_map
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryIncidentCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B} (s : Live B)

local notation "μnative" => (a.released.placement (r s.val.1)).labelMeasure
local notation "νrecoil" => (volume : Measure Four)

private def opticalOrIdentity (q : Front.Fine) : Iso x.H x.H :=
  if key q.1 = s.val then system_frozenOptical a s.val.1 q else LinearIsometry.id

private theorem opticalOrIdentity_measurable (z : Lp x.H.E 2 μnative) :
    AEStronglyMeasurable (fun q => opticalOrIdentity (a := a) s q (z q)) μnative := by
  by_cases he : ∃ q : Front.Fine, key q.1 = s.val
  · obtain ⟨q, hq⟩ := he
    obtain ⟨U, hU, -⟩ := a.released.outputModulation (r s.val.1) (hr s) (freezeTag s q)
      (freezeTag_valid s hq) q.2.2 (opens s.val)
    let W := a.released.releasedField (r s.val.1) (hr s) 0 true
    let X := (a.released.placement (r s.val.1)).residual.right.pull (unitaryOp U.symm)
    let T : Front.Fine → ReleaseIndex := fun p => (p, opens s.val, 0)
    let : MeasurableSpace x.H.E := borel x.H.E
    let : BorelSpace x.H.E := ⟨rfl⟩
    have hT : Measurable T := measurable_id.prodMk measurable_const
    have hW : AEStronglyMeasurable (fun p => W.fibre (T p) (z p)) μnative :=
      (W.measurable.comp_aemeasurable
        (hT.aemeasurable.prodMk (Lp.aestronglyMeasurable z).aemeasurable)).aestronglyMeasurable
    have hKey : Measurable (fun p : Front.Fine => key p.1) :=
      measurable_fst.fst.prodMk
        ((measurable_fst.comp measurable_fst.snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_fst.snd)))
    have h_cell : MeasurableSet {q : Front.Fine | key q.1 = s.val} := hKey (measurableSet_singleton _)
    apply ((X.continuous.comp_aestronglyMeasurable hW).restrict.piecewise h_cell.nullMeasurableSet
      (Lp.aestronglyMeasurable z).restrict).congr
    apply ae_of_all
    intro p
    by_cases hp : key p.1 = s.val
    · have hW' : W.fibre (T p) (z p) = _ := release_on_frozen s (hr s) hp U
        (by simpa only [freezeTag_centre] using hU) (z p)
      simp only [piecewise, mem_ofPred_eq, hp, ite_true, opticalOrIdentity]
      rw [hW']
      exact unmodulate (a := a) s U _
    · simp [piecewise, opticalOrIdentity, hp]
  · apply (Lp.aestronglyMeasurable z).congr
    apply ae_of_all
    intro p
    have hp : key p.1 ≠ s.val := fun h => he ⟨p, h⟩
    simp [opticalOrIdentity, hp]

private theorem opticalOrIdentity_memLp (z : Lp x.H.E 2 μnative) :
    MemLp (fun q => opticalOrIdentity (a := a) s q (z q)) 2 μnative :=
  (Lp.memLp z).congr_norm (opticalOrIdentity_measurable s z)
    (ae_of_all μnative fun q => ((opticalOrIdentity (a := a) s q).norm_map (z q)).symm)

private def labelOptical : Lp x.H.E 2 μnative →ₗᵢ[ℂ] Lp x.H.E 2 μnative where
  toFun z := (opticalOrIdentity_memLp s z).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(opticalOrIdentity_memLp s (u + v)).coeFn_toLp,
      (opticalOrIdentity_memLp s u).coeFn_toLp, (opticalOrIdentity_memLp s v).coeFn_toLp,
      Lp.coeFn_add u v, Lp.coeFn_add ((opticalOrIdentity_memLp s u).toLp _)
        ((opticalOrIdentity_memLp s v).toLp _)] with q hsum hu hv hplus houtput
    rw [hsum, houtput, hplus]
    simp only [Pi.add_apply, map_add, hu, hv]
  map_smul' d u := by
    apply Lp.ext
    filter_upwards [(opticalOrIdentity_memLp s (d • u)).coeFn_toLp,
      (opticalOrIdentity_memLp s u).coeFn_toLp, Lp.coeFn_smul d u,
      Lp.coeFn_smul d ((opticalOrIdentity_memLp s u).toLp _)] with q hz hu hsmul houtput
    rw [RingHom.id_apply, hz, houtput, hsmul]
    simp only [Pi.smul_apply, map_smul, hu]
  norm_map' u := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    filter_upwards [(opticalOrIdentity_memLp s u).coeFn_toLp] with q hq
    change ‖((opticalOrIdentity_memLp s u).toLp _) q‖ = ‖u q‖
    rw [hq]
    exact (opticalOrIdentity (a := a) s q).norm_map (u q)

private theorem labelOptical_ae (z : Lp x.H.E 2 μnative) :
    labelOptical s z =ᵐ[μnative] fun q => opticalOrIdentity (a := a) s q (z q) :=
  (opticalOrIdentity_memLp s z).coeFn_toLp

variable [IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [SFinite (a.released.placement (r s.val.1)).labelMeasure]

private theorem fibres_ae (g : Lp x.H.E 2 ((μnative).prod νrecoil)) :
    ∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative, toFibres μnative g p l = g (l,p) := by
  let J := Lp.compMeasurePreserving Prod.swap Measure.measurePreserving_swap g
  have hJ := Measure.ae_ae_eq_curry_of_prod
    (Lp.coeFn_compMeasurePreserving g (Measure.measurePreserving_swap (μ := νrecoil) (ν := μnative)))
  have hP := QG.Scalar.Records.RotorFubini.ae_productFubini_coe J
  filter_upwards [hJ, hP] with p hp hpp
  exact hpp.trans hp

private theorem fibreOptical_congr {g z : Lp x.H.E 2 ((μnative).prod νrecoil)}
    (h : ∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative, g (l,p) = opticalOrIdentity (a := a) s l (z (l,p))) :
    toFibres μnative g = (labelOptical (a := a) s).toContinuousLinearMap.compLp (toFibres μnative z) := by
  apply Lp.ext
  filter_upwards [h, fibres_ae s g, fibres_ae s z,
    (labelOptical (a := a) s).toContinuousLinearMap.coeFn_compLp' (toFibres μnative z)]
    with p hp hg hz hOp
  rw [hOp]
  change toFibres μnative g p = labelOptical s (toFibres μnative z p)
  apply Lp.ext
  filter_upwards [hp, hg, hz, labelOptical_ae s (toFibres μnative z p)] with l hlp hlg hlz hll
  rw [hlg, hll, hlz, hlp]

private theorem nativeFourier_optical {g z : Lp x.H.E 2 ((μnative).prod νrecoil)}
    (h : ∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative, g (l,p) = opticalOrIdentity (a := a) s l (z (l,p))) :
    ∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative, nativeRecoilFourier μnative g (l,p) =
      opticalOrIdentity (a := a) s l (nativeRecoilFourier μnative z (l,p)) := by
  let T := QG.Scalar.Microscopic.RecoilTransform.canonical (Hilbert.mk (Lp x.H.E 2 μnative))
  have hF : toFibres μnative (nativeRecoilFourier μnative g) =
      (labelOptical (a := a) s).toContinuousLinearMap.compLp
        (toFibres μnative (nativeRecoilFourier μnative z)) := by
    simp only [nativeRecoilFourier, toFibres_fromFibres]
    rw [fibreOptical_congr s h]
    exact recoil_fibre_map T T (labelOptical (a := a) s).toContinuousLinearMap _
  have hP : ∀ᵐ p ∂νrecoil, toFibres μnative (nativeRecoilFourier μnative g) p =
      labelOptical s (toFibres μnative (nativeRecoilFourier μnative z) p) := by
    rw [hF]
    exact (labelOptical (a := a) s).toContinuousLinearMap.coeFn_compLp'
      (toFibres μnative (nativeRecoilFourier μnative z))
  filter_upwards [hP, fibres_ae s (nativeRecoilFourier μnative g),
    fibres_ae s (nativeRecoilFourier μnative z)] with p hp hg hz
  filter_upwards [hg, hz, labelOptical_ae s (toFibres μnative (nativeRecoilFourier μnative z) p)]
    with l hlg hlz hll
  rw [← hlg, hp]
  exact hll.trans (congrArg (opticalOrIdentity (a := a) s l) hlz)

variable (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

/-- The completed incident coefficient on the actual positive live input projection,
before the original labelwise frozen optical operation. -/
abbrev completedFrozenInput (v : x.H.E) : Lp x.H.E 2 ((μnative).prod νrecoil) :=
  inputCoefficients reads s v

omit [IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [SFinite (a.released.placement (r s.val.1)).labelMeasure] in
/-- Identify the coefficient with the canonical block read on the actual live
positive projection. -/
theorem completedFrozenInput_eq (v : x.H.E) :
    completedFrozenInput s reads v =
      (a.released.completed s.val.1 s.property.1.1).coefficient
        (OpeningAngle.block B s.val.1 (frozenInputProjection reads s v)) := by
  change (a.released.completed s.val.1 s.property.1.1).coefficient
      ((lateIso B.clock s.val.1).toContinuousLinearMap.adjoint (frozenInputProjection reads s v)) = _
  rw [lateIso_adjoint]
  rfl

omit [IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [SFinite (a.released.placement (r s.val.1)).labelMeasure] in
/-- Both input columns independently satisfy the original completed centre
band in the canonical transform. -/
theorem completedFrozenInput_band (v : x.H.E) :
    completedMomentum μnative s.val.1 (completedFrozenInput s reads v) := by
  let K := a.released.completed s.val.1 s.property.1.1
  have h : completedFrozenInput s reads v ∈ Set.range K.coefficient :=
    ⟨OpeningAngle.block B s.val.1 (frozenInputProjection reads s v),
      (completedFrozenInput_eq s reads v).symm⟩
  rw [K.full] at h
  exact h

private theorem frozenColumn_fourier
    (T : Table B) (v : x.H.E) :
    ∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative, nativeRecoilFourier μnative (frozenNativeColumn reads s T v) (l,p) =
      opticalOrIdentity (a := a) s l
        (nativeRecoilFourier μnative (completedFrozenInput s reads v) (l,p)) := by
  apply nativeFourier_optical s
  have h : (frozenNativeColumn reads s T v : Points → x.H.E)
      =ᵐ[((μnative).prod νrecoil)] (fun q => opticalOrIdentity (a := a) s q.1
        (completedFrozenInput s reads v q)) := by
    filter_upwards [(opticalColumn_memLp reads s T v).coeFn_toLp,
      inputCoefficients_on_key reads s T v] with q hq hkey
    change frozenNativeColumn reads s T v q = opticalColumn reads s v q at hq
    rw [hq]
    by_cases hk : key q.1.1 = s.val
    · rw [opticalOrIdentity, ite_eq_left hk]
      rfl
    · rw [opticalOrIdentity, ite_eq_right hk]
      change opticalColumn reads s v q = inputCoefficients reads s v q
      rw [opticalColumn, hkey hk, map_zero]
  have hswap : (fun q : Four × Front.Fine => frozenNativeColumn reads s T v (q.2,q.1))
      =ᵐ[(νrecoil).prod μnative] (fun q => opticalOrIdentity (a := a) s q.2
        (completedFrozenInput s reads v (q.2,q.1))) :=
    (Measure.measurePreserving_swap (μ := νrecoil) (ν := μnative)).quasiMeasurePreserving.ae
      (p := fun q : Points => frozenNativeColumn reads s T v q =
        opticalOrIdentity (a := a) s q.1 (completedFrozenInput s reads v q)) h
  exact Measure.ae_ae_eq_curry_of_prod hswap

/-- The whole frozen momentum test is equivalent to the test on the actual
pre-optical completed coefficient. The frozen optical operation contributes
no extra condition because it only acts on the fine label. -/
theorem frozenColumn_momentum_iff (T : Table B) {U : Set Space3} {v v' : x.H.E} :
    (∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative,
      nativeRecoilFourier μnative (frozenNativeColumn reads s T v') (l,p) =
        if (c.hbar / c.length) • p.2 ∈ U then
          nativeRecoilFourier μnative (frozenNativeColumn reads s T v) (l,p) else 0) ↔
    (∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative,
      nativeRecoilFourier μnative (completedFrozenInput s reads v') (l,p) =
        if (c.hbar / c.length) • p.2 ∈ U then
          nativeRecoilFourier μnative (completedFrozenInput s reads v) (l,p) else 0) := by
  constructor <;> intro h <;>
    filter_upwards [h, frozenColumn_fourier s reads T v, frozenColumn_fourier s reads T v']
      with p hp hv hv'
  · filter_upwards [hp, hv, hv'] with l hl hlv hlv'
    rw [hlv, hlv'] at hl
    apply (opticalOrIdentity (a := a) s l).injective
    split_ifs at hl ⊢ with hU
    · exact hl
    · simpa only [map_zero] using hl
  · filter_upwards [hp, hv, hv'] with l hl hlv hlv'
    rw [hlv, hlv', hl]
    split_ifs
    · rfl
    · exact map_zero _

section Source

open QG.Canonical.BH.IdleLaw (RecoilSpace)

variable {b : Radius} {p : Body.Calibration b} {C : IncidentCalibration.OnInputs a}
  {A : PhysicalStationaryOpening.Family B}
  [∀ k : Live B, IsSeparable (a.released.placement (r k.val.1)).labelMeasure]
  [∀ k : Live B, SFinite (a.released.placement (r k.val.1)).labelMeasure]
  (inputs : ∀ k : Live B, FeedInputs (p := p) C A k)

omit [IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
  [SFinite (a.released.placement (r s.val.1)).labelMeasure] in
/-- The exact native completed-input supplier for the original stationary
source. Its event uses the same recoil wave-vector normalization as the
packed placement consumer. -/
theorem source_fourierSelection_iff_completed {U : Set Space3} {v v' : x.H.E} :
    FourierSelection (source reads inputs s).recoil ((fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U)
      ((source reads inputs s).whole v) ((source reads inputs s).whole v') ↔
    (∀ᵐ p ∂νrecoil, ∀ᵐ l ∂μnative,
      nativeRecoilFourier μnative (completedFrozenInput s reads v') (l,p) =
        if (c.hbar / c.length) • p.2 ∈ U then
          nativeRecoilFourier μnative (completedFrozenInput s reads v) (l,p) else 0) :=
  (source_fourierSelection_iff_native reads inputs s).trans (frozenColumn_momentum_iff s reads A.table)

end Source

end QG.Scalar.Microscopic.PhysicalRecoilEventCovariance
