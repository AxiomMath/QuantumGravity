import QG.Scalar.Geometry.Optical.ArealCoordinates
import QG.Scalar.Measurements.NullFaces.Charts.SeedRawRegularFields

/-! The signed areal metric of the physical optical square. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Measurements.Stations QG.Canonical.BH.FractionSymbol
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Geometry.Optical

open private singletonConformal singletonPsi singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private radialADMBilinear from QG.Scalar.Measurements.NullFaces.Charts.FacePastArealChart
open private apply_direction from QG.Scalar.Geometry.Optical.ArealCoordinates

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ ε : ℝ} {F : Plane → Plane} {χ : Test} {θ : Param}

private theorem physical_spatialParity (hχ : Completion χ) (hz : Seed c χ θ z)
    {t : ℝ} (ht : Canonical.Regular e [(z,t)]) (r : ℝ) :
    singletonPsi e z (t,-r) = singletonPsi e z (t,r) ∧
      singletonLapse e z (t,-r) = singletonLapse e z (t,r) ∧
      singletonShift e z (t,-r) = -singletonShift e z (t,r) ∧
      Canonical.waitScalar e [(z,0)] 0 (t,radialPoint (-r)) =
        Canonical.waitScalar e [(z,0)] 0 (t,radialPoint r) := by
  let U := LinearIsometryEquiv.neg ℝ (E := Space3)
  have hR : U (radialPoint r) = radialPoint (-r) := by simp [U,radialPoint,neg_smul]
  obtain ⟨⟨_,hC,hN,hV⟩,hScalar⟩ := facePast_sphericalSlice_of_regular hχ hz ht
  have hc := hC U (radialPoint r)
  have hn := hN U (radialPoint r)
  have hv := congrArg (fun y : Space3 => y 0) (hV U (radialPoint r))
  have hf := hScalar U (radialPoint r)
  rw [hR] at hc hn hv hf
  refine ⟨congrArg (fun y : ℝ => (1+y)^((4 : ℝ)⁻¹)) hc,
    congrArg (fun y : ℝ => 1+y) hn,?_,hf⟩
  simpa only [singletonShift,U,LinearIsometryEquiv.coe_neg,PiLp.neg_apply] using hv

theorem physical_signedMetric (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    {a : Plane} (ht : a.1 ∈ Ioo (-τ) τ) (hr : a.2 ≠ 0)
    (n : Space3) (hn : ‖n‖ = 1) :
    Canonical.waitMetric e [(z,0)] 0 (a.1,a.2 • n) =
      pilotRadialADM (singletonPsi e z a) (singletonLapse e z a) (singletonShift e z a) n ∧
    Canonical.waitScalar e [(z,0)] 0 (a.1,a.2 • n) =
      Canonical.waitScalar e [(z,0)] 0 (a.1,radialPoint a.2) := by
  obtain ⟨_,_,_,_,_,_,_,hMetric,_,_⟩ := seedRaw_regularFields hχ hz hReg
  rcases a with ⟨t,r⟩
  rcases lt_or_gt_of_ne hr with hNeg | hPos
  · obtain ⟨hψ,hα,hβ,hφ⟩ := physical_spatialParity hχ hz (hReg t ht) r
    obtain ⟨hg,hf⟩ := hMetric (t,-r) ⟨ht,mem_univ _⟩ (neg_pos.mpr hNeg) (-n) (by simpa)
    simp only [neg_smul,smul_neg,neg_neg] at hg hf
    rw [hψ,hα,hβ] at hg
    refine ⟨hg.trans ?_,hf.trans hφ⟩
    simp [pilotRadialADM, PiLp.neg_apply]
  · exact hMetric (t,r) ⟨ht,mem_univ _⟩ hPos n hn

theorem physical_spatialRadius_ne
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {p : Plane} (hp : chart p ∈ stationOpticalSquare ε) (hOff : p.1 ≠ p.2) :
    (F (chart p)).2 ≠ 0 := by
  have hc : (chart p).2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hOff) (by norm_num)
  rcases lt_or_gt_of_ne hc with hn | hpos
  · have hp' : ((chart p).1,-(chart p).2) ∈ stationOpticalSquare ε :=
      ⟨hp.1,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
    have h := S.radius _ hp' (neg_pos.mpr hn)
    rw [S.reflect _ hp] at h
    exact neg_ne_zero.mp (ne_of_gt h)
  · exact (S.radius _ hp hpos).ne'

private theorem chart_directions (p : Plane) :
    HasDerivAt (fun u => chart (u,p.2)) ((2:ℝ)⁻¹ • (1,1) : Plane) p.1 ∧
    HasDerivAt (fun v => chart (p.1,v)) ((2:ℝ)⁻¹ • (1,-1) : Plane) p.2 := by
  constructor
  · simpa [chart,Prod.smul_mk,div_eq_mul_inv] using
      (((hasDerivAt_id' p.1).add (hasDerivAt_const p.1 p.2)).div_const 2).prodMk
        (((hasDerivAt_id' p.1).sub (hasDerivAt_const p.1 p.2)).div_const 2)
  · simpa [chart,Prod.smul_mk,div_eq_mul_inv] using
      (((hasDerivAt_const p.2 p.1).add (hasDerivAt_id' p.2)).div_const 2).prodMk
        (((hasDerivAt_const p.2 p.1).sub (hasDerivAt_id' p.2)).div_const 2)

/-- At a point where the local signed areal chart is invertible, its metric has
mixed coefficient `E/B` and time coefficient `-(E/B)*A`. -/
theorem physical_arealPolar (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {J : Plane → Plane} {a : Plane} (hJ : DifferentiableAt ℝ J a)
    (hp : chart (J a) ∈ stationOpticalSquare ε) (hρ : (F (chart (J a))).2 ≠ 0)
    (hInv : (physical e z F).areal ∘ J =ᶠ[𝓝 a] id)
    (n : Space3) (hn : ‖n‖ = 1) :
    let f := physical e z F
    let q := (F ∘ chart) ∘ J
    ∀ v w Y Z,
      metricPair (Canonical.waitMetric e [(z,0)] 0 (radialMap q a n))
        (polarFrame q a n v Y) (polarFrame q a n w Z) =
        -(f.k (J a) * f.A (J a))*v.1*w.1 + f.k (J a)*(v.1*w.2+v.2*w.1) +
          a.2^2*(⟪Y,Z⟫_ℝ - ⟪n,Y⟫_ℝ * ⟪n,Z⟫_ℝ) := by
  intro f q v w Y Z
  let p := J a
  let P := F ∘ chart
  let y := P p
  let ψ := singletonPsi e z y
  let α := singletonLapse e z y
  let β := singletonShift e z y
  let U := fderiv ℝ F (chart p) (1,1)
  let V := fderiv ℝ F (chart p) (1,-1)
  have hy := S.image _ hp
  have ht : y.1 ∈ Ioo (-τ) τ := S.date _ hy
  have hψ : ψ ≠ 0 := (S.pos _ hy).1.ne'
  obtain ⟨ψpar,αpar,βpar,_⟩ := physical_spatialParity hχ hz (hReg _ ht) y.2
  obtain ⟨_,_,hU,hV⟩ := S.jets _ hp
  change U.2 = seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z) (y.1,-y.2) * U.1 at hU
  change V.2 = -seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z) y * V.1 at hV
  have hU' : U.2 + β*U.1 = (α / ψ^2)*U.1 := by
    rw [hU,seedUpper_speed,ψpar,αpar,βpar]
    change (α / ψ^2 + -β) * U.1 + β * U.1 = _
    ring
  have hV' : V.2 + β*V.1 = -(α / ψ^2)*V.1 := by
    rw [hV,seedUpper_speed]
    change -(α / ψ^2 + β) * V.1 + β * V.1 = _
    ring
  have hF := (S.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).differentiableAt (by simp)
  have hP : DifferentiableAt ℝ P p := hF.comp p (by unfold chart; fun_prop)
  have hq : DifferentiableAt ℝ q a := hP.comp a hJ
  have hR : DifferentiableAt ℝ f.r p := (((S.slope y hy).2.1.comp p hP).pow 2).mul hP.snd
  let D := fderiv ℝ J a
  have hChange (b : Plane) : (D b).1 = b.1 ∧ (D b).2 = (f.A p * b.1 - 2*b.2) / f.B p := by
    have hN : DifferentiableAt ℝ f.areal p := differentiableAt_fst.prodMk hR
    have he := congrArg (fun L : Plane →L[ℝ] Plane => L b) hInv.fderiv_eq
    rw [(hN.hasFDerivAt.comp a hJ.hasFDerivAt).fderiv, fderiv_id] at he
    change fderiv ℝ f.areal p (D b) = b at he
    rw [areal_fderiv hR] at he
    have hf := congrArg (fun b : Plane => b.1) he
    have hs : (D b).1 * (f.A p / 2) - (D b).2 * (f.B p / 2) = b.2 := congrArg (fun b : Plane => b.2) he
    refine ⟨hf,(eq_div_iff (physical_B_pos S hp).ne').mpr ?_⟩
    rw [hf] at hs
    linear_combination -2 * hs
  have hBas₁ : fderiv ℝ P p (1,0) = (2:ℝ)⁻¹ • U := by
    have hd := hF.hasFDerivAt.comp_hasDerivAt p.1 (chart_directions p).1
    rw [map_smul] at hd
    exact ((hP.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).unique hd)
  have hBas₂ : fderiv ℝ P p (0,1) = (2:ℝ)⁻¹ • V := by
    have hd := hF.hasFDerivAt.comp_hasDerivAt p.2 (chart_directions p).2
    rw [map_smul] at hd
    exact ((hP.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).unique hd)
  let W (b : Plane) := fderiv ℝ q a b
  have hFrame (b : Plane) (Z' : Space3) :
      polarFrame q a n b Z' = ((W b).1,(W b).2 • n + y.2 • (Z' - ⟪n,Z'⟫_ℝ • n)) := by
    have hd : HasFDerivAt (fun s => radialMap q s n) _ a :=
      hq.hasFDerivAt.fst.prodMk (hq.hasFDerivAt.snd.smul_const n)
    rw [polarFrame,hd.fderiv]
    change ((W b).1,(W b).2 • n) + (0,y.2 • (Z' - ⟪n,Z'⟫_ℝ • n)) = _
    simp only [Prod.mk_add_mk,add_zero]
  have hW (b : Plane) : W b = ((D b).1 / 2) • U + ((D b).2 / 2) • V := by
    dsimp only [W,q]
    rw [(hP.hasFDerivAt.comp a hJ.hasFDerivAt).fderiv]
    change fderiv ℝ P p (D b) = _
    rw [apply_direction,hBas₁,hBas₂,smul_smul,smul_smul,div_eq_mul_inv,div_eq_mul_inv]
  have hWS (b : Plane) : (W b).2 + β * (W b).1 =
      ((D b).1 / 2) * (α / ψ^2 * U.1) + ((D b).2 / 2) * (-(α / ψ^2) * V.1) := by
    rw [hW]
    change (D b).1 / 2 * U.2 + (D b).2 / 2 * V.2 +
      β * ((D b).1 / 2 * U.1 + (D b).2 / 2 * V.1) = _
    rw [← hU',← hV']
    ring
  have hRad : ψ^2 * y.2 = a.2 := congrArg Prod.snd hInv.eq_of_nhds
  have hSphere : ψ^4 * y.2^2 = a.2^2 := by rw [← hRad]; ring
  have hb : f.B p ≠ 0 := (physical_B_pos S hp).ne'
  have hg := (physical_signedMetric hχ hz hReg ht hρ n hn).1
  change Canonical.waitMetric e [(z,0)] 0 (radialMap q a n) = _ at hg
  rw [hg,hFrame,hFrame,radialADMBilinear ψ α β y.2 hn (W v) (W w) Y Z]
  rw [mul_add,← mul_assoc (ψ^4) (y.2^2),hSphere,hWS,hWS,hW,hW]
  change -α^2 * ((D v).1 / 2 * U.1 + (D v).2 / 2 * V.1) *
      ((D w).1 / 2 * U.1 + (D w).2 / 2 * V.1) + _ = _
  rw [(hChange v).1,(hChange v).2,(hChange w).1,(hChange w).2]
  simp only [Fields.k]
  change _ = -(α^2 * U.1 * V.1 / f.B p * f.A p) * v.1 * w.1 +
    α^2 * U.1 * V.1 / f.B p * (v.1*w.2+v.2*w.1) + _
  field_simp [hb,hψ]
  ring

end QG.Scalar.Geometry.Optical
