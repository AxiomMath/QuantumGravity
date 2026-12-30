import QG.Scalar.Measurements.Stations.Optics.StationOpticalTerms
import QG.Scalar.Measurements.Stations.Optics.StationOpticalLaw
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond

/-! The optical coordinate and areal radius derivatives on the initial cut. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Canonical.BH.FractionSymbol
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open PilotGrazingNewtonMargin (rimSeed_adm_dateParity)
open private singletonPsi singletonConformal singletonLapse singletonShift singleton_spatial_block
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedRaw_regularDate from QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
open private seedShift_zero_at_equator from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal

set_option autoImplicit false

theorem stationChange_jet {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ ε b : ℝ} {χ : Test} {θ : Param} {F : QuotientPoint → QuotientPoint}
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (P : SeedDiamondRawInputs e z τ b)
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {r : ℝ} (hr : r ∈ Ioo 0 ε) :
    let p : QuotientPoint := (0,r)
    fderiv ℝ F p (0,1) = (0,1) ∧
      fderiv ℝ F p (1,0) = (singletonPsi e z p ^ 2 / singletonLapse e z p,0) ∧
      fderiv ℝ (stationOpticalRadius e z F) p (1,0) = 0 := by
  intro p
  have hr' : r ∈ stationOpticalInterval ε := ⟨(neg_lt_zero.mpr A.width).trans hr.1, hr.2⟩
  have hp : p ∈ stationOpticalSquare ε := ⟨⟨neg_lt_zero.mpr A.width, A.width⟩, hr'⟩
  have hSquare : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hF : DifferentiableAt ℝ F p :=
    (A.smooth.contDiffAt (hSquare.mem_nhds hp)).differentiableAt (by simp)
  have hEq : F p = p := A.equator r hr'
  have hRadial : fderiv ℝ F p (0,1) = (0,1) := by
    have hLine : HasDerivAt (fun s : ℝ => ((0 : ℝ),s)) (0,1) r :=
      (hasDerivAt_const r (0 : ℝ)).prodMk (hasDerivAt_id' r)
    have hIdentity : HasDerivAt (fun s : ℝ => F (0,s)) (0,1) r := by
      apply hLine.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hr'] with s hs
      exact A.equator s hs
    exact (hF.hasFDerivAt.comp_hasDerivAt r hLine).unique hIdentity
  let D := P.realize hχ hz
  have hτ : 0 < τ := P.future_mem.1.trans P.future_mem.2
  have hZero : (0 : ℝ) ∈ Ioo (-τ) τ := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have hSpherical := facePast_sphericalFields_of_seed D hχ hz
  obtain ⟨hPsiRadial,hLapseRadial,_⟩ := hSpherical.stationOpticalParity
    (show (0 : ℝ) ∈ D.slab from hZero) r
  let v := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
  let speed := singletonLapse e z p / singletonPsi e z p ^ 2
  have hSpeed : v p = speed := by
    simp only [v, seedUpper_speed, show singletonShift e z p = 0 from
      seedShift_zero_at_equator hz (P.regular 0 hZero) r, add_zero, speed]
  have hSpeedNeg : v (0,-r) = speed := by
    simp only [v, seedUpper_speed, hPsiRadial, hLapseRadial,
      seedShift_zero_at_equator hz (P.regular 0 hZero) (-r), add_zero, speed]
    rfl
  let L := fderiv ℝ F p
  have hPlus : (L (1,1)).2 = speed * (L (1,1)).1 := by
    have h := (A.jets p hp).2.2.1
    change (L (1,1)).2 = v ((F p).1,-(F p).2) * (L (1,1)).1 at h
    rwa [hEq, show v (p.1,-p.2) = speed from hSpeedNeg] at h
  have hMinus : (L (1,-1)).2 = -speed * (L (1,-1)).1 := by
    have h := (A.jets p hp).2.2.2
    change (L (1,-1)).2 = -v (F p) * (L (1,-1)).1 at h
    rwa [hEq, hSpeed] at h
  have hPlusImage : L (1,1) = L (1,0) + (0,1) := by
    rw [← show L (0,1) = (0,1) from hRadial, ← map_add]
    congr 1
    apply Prod.ext <;> norm_num
  have hMinusImage : L (1,-1) = L (1,0) - (0,1) := by
    rw [← show L (0,1) = (0,1) from hRadial, ← map_sub]
    congr 1
    apply Prod.ext <;> norm_num
  have hPlusRow : (L (1,0)).2 + 1 = speed * (L (1,0)).1 := by
    simpa [hPlusImage] using hPlus
  have hMinusRow : (L (1,0)).2 - 1 = -speed * (L (1,0)).1 := by
    simpa [hMinusImage] using hMinus
  have hTimeRadius : (L (1,0)).2 = 0 := by linarith only [hPlusRow,hMinusRow]
  obtain ⟨hPsiPos,hLapsePos,_⟩ := A.pos p (A.original p hp)
  have hTimeDate : (L (1,0)).1 = singletonPsi e z p ^ 2 / singletonLapse e z p := by
    have hProduct : speed * (L (1,0)).1 = 1 := by linarith only [hPlusRow,hTimeRadius]
    have hInverse : speed * (singletonPsi e z p ^ 2 / singletonLapse e z p) = 1 := by
      dsimp only [speed]
      field_simp [hPsiPos.ne',hLapsePos.ne']
    exact mul_left_cancel₀ (div_pos hLapsePos (pow_pos hPsiPos 2)).ne'
      (hProduct.trans hInverse.symm)
  have hTime : fderiv ℝ F p (1,0) = (singletonPsi e z p ^ 2 / singletonLapse e z p,0) :=
    Prod.ext hTimeDate hTimeRadius
  refine ⟨hRadial,hTime,?_⟩
  have hPsiEven (t : ℝ) (ht : t ∈ Ioo (-τ) τ) :
      singletonPsi e z (-t,r) = singletonPsi e z (t,r) := by
    have htNeg : -t ∈ Ioo (-τ) τ := ⟨neg_lt_neg ht.2, neg_lt.mp (by simpa using ht.1)⟩
    let w (u : ℝ) := Canonical.segment e [(z,0)] 0 u
    have hRestart : Canonical.restart e [(z,0)] 0 = energyData c z := by
      simp [Canonical.restart, Canonical.follow]
    have hFlow (u : ℝ) : w u = e.flow (energyData c z) u := by
      unfold w Canonical.segment
      rw [hRestart]
    obtain ⟨d,hd,_,hSize,hWindow⟩ := seedRaw_regularDate (P.regular t ht)
    rw [hRestart] at hSize
    have hMetric : spatialMetric c (w (-t)) (e.lift (w (-t))) =
        spatialMetric c (w t) (e.lift (w t)) := by
      simpa only [hFlow] using (rimSeed_adm_dateParity e hz hd hSize hWindow).1
    have hEntry := congrArg (fun h : Metric3 => h (radialPoint r) 0 0) hMetric
    change spatialMetric c (w (-t)) (e.lift (w (-t))) (radialPoint r) 0 0 =
      spatialMetric c (w t) (e.lift (w t)) (radialPoint r) 0 0 at hEntry
    rw [singleton_spatial_block hSpherical (show -t ∈ D.slab from htNeg),
      singleton_spatial_block hSpherical (show t ∈ D.slab from ht)] at hEntry
    have hConformal : singletonConformal e z (-t,r) = singletonConformal e z (t,r) := by
      simpa [singletonConformal] using hEntry
    exact congrArg (fun u : ℝ => u ^ ((4 : ℝ)⁻¹)) hConformal
  let R (q : QuotientPoint) := singletonPsi e z q ^ 2 * q.2
  have hPsi := (seedRaw_regularFields hχ hz P.regular).1
  have hPsiAt : DifferentiableAt ℝ (singletonPsi e z) p :=
    (hPsi.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show p ∈ Ioo (-τ) τ ×ˢ (univ : Set ℝ) from ⟨hZero,mem_univ _⟩))).differentiableAt (by simp)
  have hR : DifferentiableAt ℝ R p := (hPsiAt.pow 2).mul differentiableAt_snd
  have hRTime : fderiv ℝ R p (1,0) = 0 := by
    let f (t : ℝ) := R (t,r)
    have hEven : (fun t => f (-t)) =ᶠ[𝓝 0] f := by
      filter_upwards [isOpen_Ioo.mem_nhds hZero] with t ht
      simp only [f, R, hPsiEven t ht]
    have hEvenDeriv := hEven.deriv_eq
    rw [deriv_comp_neg f 0, neg_zero] at hEvenDeriv
    have hLine : HasDerivAt (fun t : ℝ => (t,r)) (1,0) 0 :=
      (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 r)
    have hRD : HasFDerivAt R (fderiv ℝ R p) (0,r) := hR.hasFDerivAt
    have hChain := (hRD.comp_hasDerivAt 0 hLine).deriv
    change deriv f 0 = fderiv ℝ R p (1,0) at hChain
    rw [← hChain]
    linarith only [hEvenDeriv]
  change fderiv ℝ (R ∘ F) p (1,0) = 0
  have hRAtF : DifferentiableAt ℝ R (F p) := by rwa [hEq]
  rw [fderiv_comp p hRAtF hF, ContinuousLinearMap.comp_apply, hEq, hTime]
  have hDir : (singletonPsi e z p ^ 2 / singletonLapse e z p, (0 : ℝ)) =
      (singletonPsi e z p ^ 2 / singletonLapse e z p) • ((1,0) : QuotientPoint) := by
    simp [Prod.smul_mk, smul_eq_mul]
  rw [hDir, map_smul, hRTime, smul_zero]

end QG.Scalar.Measurements.Stations
