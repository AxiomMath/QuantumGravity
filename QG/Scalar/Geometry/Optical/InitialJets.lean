import QG.Scalar.Geometry.Optical.ArealMetric
import QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal
import QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The physical characteristic data on the signed equatorial section. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations QG.Canonical.BH.FractionSymbol
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Optical

open PilotGrazingNewtonMargin (rimSeed_adm_dateParity)
open private singletonConformal singletonPsi singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedRaw_regularDate from QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields
open private seedShift_zero_at_equator from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal
open private physical_spatialParity chart_directions from QG.Scalar.Geometry.Optical.ArealMetric
open private conformal_sqrt_det from QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ ε : ℝ} {F : Plane → Plane} {χ : Test} {θ : Param}

private theorem signed_spatial_block (hχ : Completion χ) (hz : Seed c χ θ z)
    {t : ℝ} (ht : Canonical.Regular e [(z,t)]) (r : ℝ) :
    let w := Canonical.segment e [(z,0)] 0 t
    spatialMetric c w (e.lift w) (radialPoint r) = singletonConformal e z (t,r) • (1 : Mat3) := by
  have hTT := (facePast_sphericalSlice_of_regular hχ hz ht).1.1
  ext i j
  simp [spatialMetric,singletonConformal,hTT i j,kr,Matrix.one_apply]

private theorem equatorial_radius_even (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    {t : ℝ} (ht : t ∈ Ioo (-τ) τ) (r : ℝ) :
    singletonPsi e z (-t,r)^2*r = singletonPsi e z (t,r)^2*r := by
  have hNeg : -t ∈ Ioo (-τ) τ := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  obtain ⟨d,hd,_,hSize,hWin⟩ := seedRaw_regularDate (hReg t ht)
  have hStart : Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [Canonical.restart,Canonical.follow]
  rw [hStart] at hSize
  have h := congrArg (fun M : Metric3 => M (radialPoint r))
    (rimSeed_adm_dateParity e hz hd hSize hWin).1
  change spatialMetric c (e.flow (energyData c z) (-t)) _ (radialPoint r) =
    spatialMetric c (e.flow (energyData c z) t) _ (radialPoint r) at h
  rw [← hStart] at h
  change spatialMetric c (Canonical.segment e [(z,0)] 0 (-t))
      (e.lift (Canonical.segment e [(z,0)] 0 (-t))) (radialPoint r) =
    spatialMetric c (Canonical.segment e [(z,0)] 0 t)
      (e.lift (Canonical.segment e [(z,0)] 0 t)) (radialPoint r) at h
  rw [signed_spatial_block hχ hz (hReg _ hNeg),signed_spatial_block hχ hz (hReg _ ht)] at h
  have he := congrArg (fun M : Mat3 => M 0 0) h
  have hConf : singletonConformal e z (-t,r) = singletonConformal e z (t,r) := by
    simpa using he
  dsimp only [singletonPsi]
  rw [hConf]

private theorem equatorial_scalar (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : Canonical.Regular e [(z,0)]) :
    ∀ r : ℝ,
      Canonical.waitScalar e [(z,0)] 0 (0,radialPoint r) = 0 ∧
      HasDerivAt (fun t => Canonical.waitScalar e [(z,0)] 0 (t,radialPoint r))
        (singletonLapse e z (0,r) * (z.2.2 (radialPoint r) / singletonPsi e z (0,r)^6)) 0 := by
  let w := Canonical.segment e [(z,0)] 0
  let a := e.lift (w 0)
  obtain ⟨d,hd,hSmooth,hSize,hWin⟩ := seedRaw_regularDate hReg
  have hDate := abs_le.mp hWin
  have hEvol := (e.evolution _ d hSmooth hSize hd).1
  obtain ⟨hBall,hSmooth₀,_⟩ := hEvol.2 0 hDate
  obtain ⟨hφ,hπ⟩ := RegularSlices.fields_congr hEvol.1
  have hStart : Canonical.restart e [(z,0)] 0 = energyData c z := by
    simp [Canonical.restart,Canonical.follow]
  rw [hStart] at hφ hπ
  have hPosition : position (w 0) sc = 0 := by
    change position (e.flow (Canonical.restart e [(z,0)] 0) 0) sc = 0
    rw [hStart,hφ]
    change (Energy.data (energyData c z)).phi = 0
    rw [Energy.data_energyData]
    simp [QG.Geometry.fields,hz.1]
  have hMomentum : velocity (w 0) sc = z.2.2 := by
    change velocity (e.flow (Canonical.restart e [(z,0)] 0) 0) sc = z.2.2
    rw [hStart,hπ]
    change (Energy.data (energyData c z)).pi = z.2.2
    rw [Energy.data_energyData]
    rfl
  intro r
  let y := radialPoint r
  let ψ := singletonPsi e z (0,r)
  have hBlock := signed_spatial_block hχ hz hReg r
  have hPositive := ((e.constrained (w 0) hBall hSmooth₀).1.margins y).1
  rw [hBlock] at hPositive
  have hConf : 0 < singletonConformal e z (0,r) := by
    simpa using hPositive.diag_pos (i := (0 : Axis))
  have hψ : 0 < ψ := Real.rpow_pos_of_pos hConf _
  have hPower : ψ^4 = singletonConformal e z (0,r) :=
    Real.rpow_inv_natCast_pow (n := 4) hConf.le (by decide)
  have hVolume : Real.sqrt (spatialMetric c (w 0) a y).det = ψ^6 := by
    rw [hBlock,← hPower]
    exact conformal_sqrt_det (fun _ => ψ) y hψ
  have hSpaceGrad (i : Axis) : partialD (position (w 0) sc) i y = 0 := by simp [hPosition,partialD]
  have hVel := ((e.regularSlices _ d hSmooth hSize hd).velocity 0 hDate y).scalarADM
  change HasDerivAt (fun t => Canonical.waitScalar e [(z,0)] 0 (t,y))
    ((1+a.2.1 y) * (velocity (w 0) sc y / Real.sqrt (spatialMetric c (w 0) a y).det) +
      ∑ i, a.2.2 i y * partialD (position (w 0) sc) i y) 0 at hVel
  rw [hVolume,hMomentum] at hVel
  simp only [hSpaceGrad,mul_zero,Finset.sum_const_zero,add_zero] at hVel
  refine ⟨?_,hVel⟩
  change position (w 0) sc y = 0
  rw [hPosition]
  rfl

/-- The null directions agree on signed areal expansion at the equator,
  and the remaining two data are the conformal factor and the scalar momentum. -/
theorem physical_equator (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {v : ℝ} (hv : v ∈ Ioo (-ε) ε) :
    let f := physical e z F
    let p : Plane := (-v,v)
    let ψ := singletonPsi e z (0,-v)
    f.A p = f.B p ∧ f.E p = ψ^4 ∧ f.φ p = 0 ∧
      2 * dv f.φ p = z.2.2 (radialPoint (-v)) / ψ^4 := by
  intro f p ψ
  let r := -v
  let y : Plane := (0,r)
  let α := singletonLapse e z y
  let s := α / ψ^2
  let σ := ψ^2 / α
  let L := fderiv ℝ F y
  let U := L (1,1)
  let V := L (1,-1)
  have hY : chart p = y := by
    apply Prod.ext
    · change (-v+v)/2 = 0; ring
    · change (-v-v)/2 = -v; ring
  have hr : r ∈ stationOpticalInterval ε := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hy : y ∈ stationOpticalSquare ε := ⟨⟨neg_lt_zero.mpr S.width,S.width⟩,hr⟩
  have hEq : F y = y := S.equator r hr
  have hDate : (0:ℝ) ∈ Ioo (-τ) τ := by
    have h := S.date _ (S.image _ hy)
    rwa [hEq] at h
  have hReg₀ := hReg 0 hDate
  have hψ : 0 < ψ := (S.pos _ (S.original _ hy)).1
  have hα : 0 < α := (S.pos _ (S.original _ hy)).2.1
  have hOpt : DifferentiableAt ℝ F y :=
    (S.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hy)).differentiableAt (by simp)
  have hLR : L (0,1) = (0,1) := by
    have hLine : HasDerivAt (fun b : ℝ => ((0:ℝ),b)) (0,1) r :=
      (hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_id' r)
    have heq : HasDerivAt (fun b : ℝ => F (0,b)) (0,1) r := by
      apply hLine.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hr] with b hb
      exact S.equator b hb
    exact (hOpt.hasFDerivAt.comp_hasDerivAt r hLine).unique heq
  have hUV : U = V + (0,2) := by
    have hDouble : L (0,2) = (0,2) := by
      rw [show ((0:ℝ),2) = (2:ℝ) • ((0,1):Plane) by simp, map_smul,hLR]
    change L (1,1) = L (1,-1) + (0,2)
    rw [← hDouble,← map_add]
    congr 1
    norm_num
  obtain ⟨hψr,hαr,_,_⟩ := physical_spatialParity hχ hz hReg₀ r
  let vel := seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)
  have hS₁ : vel y = s := by
    change _ + singletonShift e z (0,r) = _
    rw [seedShift_zero_at_equator hz hReg₀ r,add_zero]
  have hS₂ : vel (y.1,-y.2) = s := by
    change singletonLapse e z (0,-r) / singletonPsi e z (0,-r)^2 + singletonShift e z (0,-r) = _
    rw [hψr,hαr,seedShift_zero_at_equator hz hReg₀ (-r),add_zero]
  have hPlus : U.2 = s * U.1 := by
    have h := (S.jets y hy).2.2.1
    change U.2 = vel ((F y).1,-(F y).2) * U.1 at h
    rwa [hEq,hS₂] at h
  have hMinus : V.2 = -s*V.1 := by
    have h := (S.jets y hy).2.2.2
    change V.2 = -vel (F y)*V.1 at h
    rwa [hEq,hS₁] at h
  have ht : U.1 = V.1 := by simpa using congrArg Prod.fst hUV
  have hx : U.2 = V.2+2 := congrArg Prod.snd hUV
  have hσ : s * σ = 1 := by
    dsimp only [s,σ]
    field_simp [hψ.ne',hα.ne']
  have hV₁ : V.1 = σ := by
    have hprod : s*V.1 = 1 := by rw [ht] at hPlus; linarith only [hPlus,hMinus,hx]
    exact mul_left_cancel₀ (div_pos hα (pow_pos hψ 2)).ne' (hprod.trans hσ.symm)
  have hV₂ : V.2 = -1 := by rw [hMinus,hV₁,neg_mul,hσ]
  have hU₂ : U.2 = 1 := by rw [hx,hV₂]; norm_num
  have hU : U = (σ,1) := Prod.ext (ht.trans hV₁) hU₂
  have hV : V = (σ,-1) := Prod.ext hV₁ hV₂
  let R (a : Plane) := singletonPsi e z a ^ 2 * a.2
  let Φ (a : Plane) := Canonical.waitScalar e [(z,0)] 0 (a.1,radialPoint a.2)
  have hDom : y ∈ Ioo (-τ) τ ×ˢ (univ : Set ℝ) := ⟨hDate, mem_univ _⟩
  have hNear := (isOpen_Ioo.prod isOpen_univ).mem_nhds hDom
  obtain ⟨hΨ,_,_,hΦ,_,_,_,_,_,_⟩ := seedRaw_regularFields hχ hz hReg
  have hR : DifferentiableAt ℝ R y :=
    (((hΨ.contDiffAt hNear).differentiableAt (by simp)).pow 2).mul differentiableAt_snd
  have hΦd : DifferentiableAt ℝ Φ y := (hΦ.contDiffAt hNear).differentiableAt (by simp)
  have hRT : fderiv ℝ R y (1,0) = 0 := by
    have hEven : (fun t : ℝ => R (-t,r)) =ᶠ[𝓝 0] (fun t : ℝ => R (t,r)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hDate] with t ht'
      exact equatorial_radius_even hχ hz hReg ht' r
    have hDer := hEven.deriv_eq
    rw [deriv_comp_neg (fun t : ℝ => R (t,r)) 0,neg_zero] at hDer
    have hDateDir : HasDerivAt (fun t : ℝ => (t,r)) (1,0) 0 :=
      (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 r)
    rw [← (hR.hasFDerivAt.comp_hasDerivAt 0 hDateDir).deriv]
    change deriv (fun t : ℝ => R (t,r)) 0 = 0
    linarith only [hDer]
  have hChart : DifferentiableAt ℝ chart p := by unfold chart; fun_prop
  have hFchart : HasFDerivAt F L (chart p) := hY.symm ▸ hOpt.hasFDerivAt
  have hRchart : HasFDerivAt R (fderiv ℝ R y) (F (chart p)) := by
    rw [hY,hEq]
    exact hR.hasFDerivAt
  have hΦchart : HasFDerivAt Φ (fderiv ℝ Φ y) (F (chart p)) := by
    rw [hY,hEq]
    exact hΦd.hasFDerivAt
  have hRadial := hRchart.comp p (hFchart.comp p hChart.hasFDerivAt)
  have hScalar := hΦchart.comp p (hFchart.comp p hChart.hasFDerivAt)
  have hRu := hRchart.comp_hasDerivAt p.1 (hFchart.comp_hasDerivAt p.1 (chart_directions p).1)
  have hRv := hRchart.comp_hasDerivAt p.2 (hFchart.comp_hasDerivAt p.2 (chart_directions p).2)
  have hΦv := hΦchart.comp_hasDerivAt p.2 (hFchart.comp_hasDerivAt p.2 (chart_directions p).2)
  have hDu := (du_hasDerivAt (show DifferentiableAt ℝ f.r p from hRadial.differentiableAt)).unique hRu
  have hDv := (dv_hasDerivAt (show DifferentiableAt ℝ f.r p from hRadial.differentiableAt)).unique hRv
  have hDvφ := (dv_hasDerivAt (show DifferentiableAt ℝ f.φ p from hScalar.differentiableAt)).unique hΦv
  have hRsum : fderiv ℝ R y U + fderiv ℝ R y V = 0 := by
    rw [← map_add,hU,hV,show ((σ,1):Plane) + (σ,-1) = (2*σ) • ((1,0):Plane) by
      apply Prod.ext <;> simp [Prod.smul_mk,smul_eq_mul]
      ring, map_smul,hRT,smul_zero]
  obtain ⟨hZero,hφT⟩ := equatorial_scalar hχ hz hReg₀ r
  have hΦT : fderiv ℝ Φ y (1,0) = α * (z.2.2 (radialPoint r) / ψ^6) := by
    have hLine : HasDerivAt (fun t : ℝ => (t,r)) ((1,0) : Plane) 0 :=
      (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const 0 r)
    have hT := hΦd.hasFDerivAt.comp_hasDerivAt 0 hLine
    change HasDerivAt (fun t : ℝ => Φ (t,r)) (fderiv ℝ Φ y (1,0)) 0 at hT
    exact hT.unique hφT
  have hΦR : fderiv ℝ Φ y (0,1) = 0 :=
    (hΦd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r (0:ℝ)).prodMk
      (hasDerivAt_id' r))).unique ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun b => (equatorial_scalar hχ hz hReg₀ b).1))
  refine ⟨?_,?_,?_,?_⟩
  · change 2 * du f.r p = -2 * dv f.r p
    rw [hDu,hDv,map_smul,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    linarith only [hRsum]
  · change singletonLapse e z (F (chart p))^2 * (fderiv ℝ F (chart p) (1,1)).1 *
      (fderiv ℝ F (chart p) (1,-1)).1 = ψ^4
    rw [hY,hEq,show (L (1,1)).1 = σ from ht.trans hV₁,show (L (1,-1)).1 = σ from hV₁]
    change α^2*σ*σ = ψ^4
    dsimp only [σ]
    field_simp [hα.ne']
  · change Φ (F (chart p)) = 0
    rwa [hY,hEq]
  · rw [hDvφ,map_smul,map_smul,smul_eq_mul]
    change 2 * (2⁻¹ * fderiv ℝ Φ y V) = _
    rw [hV,show ((σ,-1) : Plane) = σ • ((1,0):Plane) + (-1:ℝ) • ((0,1):Plane) by simp,
      map_add,map_smul,map_smul,hΦT,hΦR]
    simp only [smul_eq_mul,mul_zero,add_zero]
    change 2 * (2⁻¹ * (σ * (α * (z.2.2 (radialPoint r) / ψ^6)))) = z.2.2 (radialPoint r) / ψ^4
    dsimp only [σ]
    field_simp [hα.ne',hψ.ne']

end QG.Scalar.Geometry.Optical
