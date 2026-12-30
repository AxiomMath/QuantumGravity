import QG.Scalar.Measurements.Stations.Variation.StationEquatorLabel
import QG.Scalar.Measurements.Stations.Variation.StationRestoredGauge
import QG.Scalar.Fields.Peierls.WaitStationaryLabelBoundary
import QG.Scalar.Fields.Peierls.WaitRestoredBoundaryPair
import QG.Scalar.Fields.Peierls.WaitBoundaryFourier

/-! The restored canonical Fourier slots at the equator of a signed wait.
Keep the two actual Green solutions when testing labels or a second source. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow
open private strip_complete from QG.Scalar.Measurements.Stations.Optics.StripGreen

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {G : EinsteinFlow c}

private def equatorRestored (e : Canonical.Background x) (z : Label) (τ : ℝ) (R A : Source)
    (u : ℝ → Potential 2) (r : Space3) :=
  let d := stripHistory z τ
  let g := Canonical.waitMetric e d 1
  let φ := Canonical.waitScalar e d 1
  boundaryLegendreDirection c g φ
    (ScalarModel.Null.movePoints g φ (R-A) (wait_flatGaugeCorrectionVector e d 1 u)) (τ,r)

/-- These are data on the translated wait, prior to the change from
retarded minus advanced to the trace convention. -/
private structure EquatorSource (G : EinsteinFlow c) (e : Canonical.Background x)
    (z : Label) (τ : ℝ) (K : Source) where
  ret : Source
  adv : Source
  hR : let d := stripHistory z τ
    Green c (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1) (ScalarModel.interior d 1)
      (faceTranslateSource (-τ) K) ret true
  hA : let d := stripHistory z τ
    Green c (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1) (ScalarModel.interior d 1)
      (faceTranslateSource (-τ) K) adv false
  hRC : WaitSpatialCarrier (stripHistory z τ) 1 ret
  hAC : WaitSpatialCarrier (stripHistory z τ) 1 adv
  u : ℝ → Potential 2
  orbit : ContDiffOn ℝ ∞ (fun p : Four => auxShift p.2 ((0,u p.1) : Auxiliary 2))
    (ScalarModel.interior (stripHistory z τ) 1 ×ˢ univ)
  v : Amp
  core : AmpCore c v
  L2 : CanonicalDirectionL2 (equatorRestored e z τ ret adv u)
  aux : Space3 → ℂ
  shift : Axis → Space3 → ℂ
  config : canonicalConfigFourier L2 =ᵐ[volume]
    boundaryMetricSpectrum c (boundaryPositionSpectrum v) aux
  momentum : canonicalMomentumFourier L2 =ᵐ[volume]
    boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) shift
  slots : ∀ r, equatorRestored e z τ ret adv u r = candidateRayVelocity c v
    (stationarySliceChartDirection G.base (Canonical.segment e (stripHistory z τ) 1 τ) v).2 r
  zero : normAmp (toAmp c v) = 0 →
    let d := stripHistory z τ
    let W := ScalarModel.Null.movePoints (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1)
      (ret-adv) (wait_flatGaugeCorrectionVector e d 1 u)
    ∀ t ∈ ScalarModel.interior d 1, ∀ r, W.1 (t,r) = 0 ∧ W.2 (t,r) = 0

private theorem equator_interior (z : Label) (hτ : 0 < τ) :
    τ ∈ ScalarModel.interior (stripHistory z τ) 1 := by
  rw [stripHistory_interior z hτ]
  exact ⟨hτ,by linarith⟩

private theorem equatorSource_exists {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (D : Canonical.Null.Diamond e b z) (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ)
    (hd : Canonical.Regular e (stripHistory z τ)) {K : Source}
    (hK : CompleteSource D.g D.field D.slab K) : Nonempty (EquatorSource G e z τ K) := by
  obtain ⟨S,_,_,_,both⟩ := hGreen hd (show 1 < (stripHistory z τ).length by simp [stripHistory])
  obtain ⟨R,A,hR,hA,hRC,hAC,u,_,hu,_,_,_,_,_,_,_,h⟩ :=
    both _ (strip_complete D hτ hSlab hd hK)
  obtain ⟨hZ,v,a,Y,hv,hQ,hP,h₀,hSlots,_⟩ := h τ (equator_interior z hτ)
  refine ⟨⟨R,A,hR,hA,hRC,hAC,u,hu,v,hv,hZ,a,Y,hQ,hP,fun r => (hSlots r).1,?_⟩⟩
  intro hz d W t ht r
  obtain ⟨_,w,_,_,hw,_,_,h₁,hfields,_⟩ := h t ht
  let y := Canonical.segment e d 1 t
  have hs := stationRestored_slots G.base y (S τ) (S t) hv hw (h₀.symm.trans h₁) hz
    (coordinates 2 y,G.base.w (coordinates 2 y)) r
  exact ⟨(hfields r).2.1.trans hs.1,(hfields r).2.2.trans hs.2⟩

private def equatorRate (e : Canonical.Background x) (z : Label) (τ : ℝ) :=
  let y := Canonical.segment e (stripHistory z τ) 1 τ
  let A := e.lift y
  let u := Canonical.Energy.data y
  let p := Canonical.Energy.potentials A
  HamiltonianRateJetBounds (u.metric c p) (u.momentum c p) (1 + A.2.1) A.2.2
    u.pi (partialD u.phi)

private def EquatorSource.direction {K : Source} (U : EquatorSource G e z τ K) (r : Space3) :=
  let d := stripHistory z τ
  boundaryLegendreDirection c (Canonical.waitMetric e d 1) (Canonical.waitScalar e d 1)
    (U.ret - U.adv) (τ,r)

private theorem EquatorSource.label {K : Source} (U : EquatorSource G e z τ K)
    (D : Canonical.Null.Diamond e b z) (hLift : e.lift = G.base.lift)
    (hRadius : e.radius ≤ G.base.radius) (hτ : 0 < τ)
    (hd : Canonical.Regular e (stripHistory z τ)) (hr : equatorRate e z τ) (w : Label) :
    fullCanonicalForm
        (fun r => boundaryLegendreDirection c D.g D.field (faceWardVariation D w) (0,r))
        U.direction = 2 * c.hbar * (pairAmp (amplitude c.hbar w) (toAmp c U.v)).im := by
  have hw : AmpCore c (energyData c w) := ⟨Canonical.CarrierLabels.smoothLabels c w,energy_toAmp c w⟩
  have h := wait_causalDifference_stationaryLabelBoundary G.base e hLift hRadius hd
    (show 1 < (stripHistory z τ).length by simp [stripHistory]) U.hR U.hA U.hRC U.hAC
    U.orbit (equator_interior z hτ) hr U.core U.L2 U.config U.momentum U.slots _ hw
  have hS := stationEquator_restart hτ hd
  have ht := segment_branch e hd (show 1 < (stripHistory z τ).length by simp [stripHistory])
    (equator_interior z hτ)
  have hc := Canonical.SmallBranch.coordinates_congr ht.ball.1
    (Canonical.CarrierLabels.smoothLabels c z 2) hS
  rw [sourceSymplectic_apply,ampLp_inner hw.2 U.core.2,
    realFrame_pair_congr (energy_toAmp_ae c w) EventuallyEq.rfl] at h
  simp_rw [stationEquator_label D G.base hLift hRadius w]
  simp only [stationarySliceChartDirection,hc] at h
  exact h

private theorem EquatorSource.pair {K J : Source}
    (U : EquatorSource G e z τ K) (V : EquatorSource G e z τ J)
    (hτ : 0 < τ) (hd : Canonical.Regular e (stripHistory z τ)) (hr : equatorRate e z τ) :
    fullCanonicalForm U.direction V.direction =
      2 * c.hbar * (pairAmp (toAmp c U.v) (toAmp c V.v)).im := by
  have hPair := wait_causalDifferences_eq_restoredCanonicalForm e hd
    (show 1 < (stripHistory z τ).length by simp [stripHistory]) (equator_interior z hτ) hr
    U.hR U.hA V.hR V.hA U.hRC U.hAC V.hRC V.hAC U.orbit V.orbit
  have hp := fullCanonicalForm_of_chartFourier U.L2 V.L2
    (amplitude_norm_of_X (U.core.1 2)).1 (amplitude_norm_of_X (V.core.1 2)).1
    U.core.2 V.core.2 U.aux V.aux U.shift V.shift U.config U.momentum V.config V.momentum
  rw [sourceSymplectic_apply,ampLp_inner U.core.2 V.core.2] at hp
  exact hPair.trans hp

open QG.Scalar.Geometry.DifferenceProof
open QG.Geometry.Hamiltonian (Direction)
open private boundaryLegendreDirection_neg pairing_neg_right
  from QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen
open private strip_return from QG.Scalar.Measurements.Stations.Optics.StripGreen
open private smoothEnergy_congr from QG.Scalar.Geometry.Spacetime.Restart

private theorem equator_reverse (D : Canonical.Null.Diamond e b z)
    (R A : Source) (U : Space3 → Direction) :
    fullCanonicalForm U (fun r => boundaryLegendreDirection c D.g D.field (A-R) (0,r)) =
      -fullCanonicalForm U (fun r => boundaryLegendreDirection c D.g D.field (R-A) (0,r)) := by
  rw [fullCanonicalForm,fullCanonicalForm,← integral_neg,show A - R = -(R - A) by abel]
  exact integral_congr_ae (.of_forall fun r => by
    simp only [boundaryLegendreDirection_neg,pairing_neg_right])

/-- All sources complete on the signed slab, including those through time zero. -/
abbrev StationSlabSource (D : Canonical.Null.Diamond e b z) :=
  {K : Source // CompleteSource D.g D.field D.slab K}

/-- One choice for all sources on the physical diamond. The restored
amplitude is taken with the sign of advanced minus retarded. -/
structure StationEquatorFamily (D : Canonical.Null.Diamond e b z) where
  R : StationSlabSource D → Source
  A : StationSlabSource D → Source
  v : StationSlabSource D → Amp
  green : ∀ K, Green c D.g D.field D.slab K.val (R K) true ∧
    Green c D.g D.field D.slab K.val (A K) false ∧
    stripCarrier D.slab (R K) ∧ stripCarrier D.slab (A K)
  core : ∀ K, AmpCore c (v K)
  dual : ∀ K, Canonical.Null.initialDual D K.val (-toAmp c (v K))
  pair : ∀ J K, fullCanonicalForm
      (fun r => boundaryLegendreDirection c D.g D.field (A J - R J) (0,r))
      (fun r => boundaryLegendreDirection c D.g D.field (A K - R K) (0,r)) =
    2 * c.hbar * (pairAmp (-toAmp c (v J)) (-toAmp c (v K))).im
  restored : ∀ K, normAmp (toAmp c (v K)) = 0 → StationRestoredGauge D (A K - R K)
  ward : ∀ w : Label, let W := faceWardVariation D w
    (∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' D.slab) ∧
      ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' D.slab)) ∧
    ∀ p : Four, p.1 ∈ D.slab → (W.1 p).IsSymm ∧
      HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0

/-- The chart radius needed for the restored Fourier pairing is fixed
before the diamond. Every label tests the very derivative in initialDual. -/
theorem stationEquator_sources (G : EinsteinFlow c)
    (hLift : e.lift = G.base.lift) (hRadius : e.radius ≤ G.base.radius)
    {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) :
    ∃ a > 0, ∀ {b τ : ℝ} {z : Label} (D : Canonical.Null.Diamond e b z),
      0 < τ → D.slab = Ioo (-τ) τ → Canonical.Regular e (stripHistory z τ) →
      xNorm 6 (energyData c z) < a → ∀ {δ : ℝ}, δ ∈ Ioc 0 e.small → τ ≤ e.time/δ →
      xNorm 6 (energyData c z) < δ → Nonempty (StationEquatorFamily D) := by
  obtain ⟨a,ha,hRate⟩ := stationEquator_rate G.base
  refine ⟨a,ha,?_⟩
  intro b τ z D hτ hSlab hd hsmall δ hδ htime hsize
  have he := stationEquator_restart hτ hd
  have hs := (smoothEnergy_congr he).mpr (Canonical.CarrierLabels.smoothLabels c z)
  have hr : equatorRate e z τ := by
    unfold equatorRate
    rw [hLift]
    exact hRate hs ((xNorm_eq_of_ae 6 he).trans_lt hsmall)
  let U (K : StationSlabSource D) : EquatorSource G e z τ K.val :=
    Classical.choice (equatorSource_exists hGreen D hτ hSlab hd K.property)
  let R (K : StationSlabSource D) := faceTranslateSource τ (U K).ret
  let A (K : StationSlabSource D) := faceTranslateSource τ (U K).adv
  have hG (K : StationSlabSource D) : Green c D.g D.field D.slab K.val (R K) true ∧
      Green c D.g D.field D.slab K.val (A K) false ∧
      stripCarrier D.slab (R K) ∧ stripCarrier D.slab (A K) := by
    obtain ⟨hR,hRC⟩ := strip_return D hτ hSlab hd (U K).hR (U K).hRC
    obtain ⟨hA,hAC⟩ := strip_return D hτ hSlab hd (U K).hA (U K).hAC
    exact ⟨hR,hA,hRC,hAC⟩
  have horient (K : StationSlabSource D) (W : Space3 → Direction) :
      fullCanonicalForm W (fun r => boundaryLegendreDirection c D.g D.field (A K - R K) (0,r)) =
        -fullCanonicalForm W (U K).direction := by
    rw [equator_reverse D (R K) (A K)]
    exact congrArg (fun V => -fullCanonicalForm W V) (funext fun r =>
      stationEquator_legendre D hτ hd ((U K).ret - (U K).adv) r)
  have hWard := wardVariation_homogeneous D G.base hLift hRadius hSlab hδ htime hsize
  refine ⟨⟨R,A,fun K => (U K).v,hG,fun K => (U K).core,?_,?_,?_,hWard⟩⟩
  · intro K w
    obtain ⟨hR,hA,hRC,hAC⟩ := hG K
    obtain ⟨hW,hEq⟩ := hWard w
    change sourcePair D.g K.val (faceWardVariation D w) = _
    rw [strip_legendre hτ hSlab hd K.property hR hA hRC hAC _ hW hEq,horient,
      (U K).label D hLift hRadius hτ hd hr w,← neg_one_smul ℝ (toAmp c (U K).v),
      pairRealRight,Complex.im_ofReal_mul,neg_one_mul,mul_neg]
  · intro J K
    rw [horient,fullCanonicalForm_skew,horient,neg_neg,← fullCanonicalForm_skew,
      (U J).pair (U K) hτ hd hr,← neg_one_smul ℝ (toAmp c (U J).v),
      ← neg_one_smul ℝ (toAmp c (U K).v),pairRealLeft,pairRealRight]
    simp
  · intro K hzero
    exact stationRestored_translate D hτ hSlab hd (U K).orbit ((U K).zero hzero)

end QG.Scalar.Measurements.Stations
