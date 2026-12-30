import QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalSlices

/-! Spherical covariance on the actual regular singleton before constructing a diamond. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.FractionSymbol
open NativePilotAdmission PilotGrazingNewtonMargin
open private scalar_tensor_fields from QG.Scalar.Geometry.Radial.Evolution.RadialBase
open private singletonPsi singletonConformal singletonLapse singletonShift spherical_shift_axis
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label}

/-- No Bondi chart or causal frontier is needed for the spherical fields.
Regularity of the actual singleton is enough at each date. -/
theorem facePast_sphericalSlice_of_regular {χ : Test} {p : Param} (hχ : Completion χ)
    (hz : Seed c χ p z) {t : ℝ} (ht : Regular e [(z,t)]) :
    FacePastSphericalSlice e z t ∧
      ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) y, waitScalar e [(z,0)] 0 (t,U y) =
        waitScalar e [(z,0)] 0 (t,y) := by
  have hStart : (fun s : ℝ => Canonical.restart e [(z,s)] 0) = fun _ => energyData c z := by
    funext s
    simp [Canonical.restart,Canonical.follow]
  obtain ⟨hy,d,hd,hsize,hsmall,hwin⟩ := ht ⟨0,by simp⟩
  have hy' : SmoothEnergy (energyData c z) := by
    simpa only [congrFun hStart t] using hy
  have hsize' : xNorm 6 (energyData c z) ≤ d := by
    simpa only [congrFun hStart t] using hsize
  have hWin : |t| ≤ e.time/d := by
    apply (le_div_iff₀ hd).mpr
    simpa using hwin
  have hD : d ∈ Ioc (0 : ℝ) e.small := ⟨hd,by simpa using hsmall⟩
  obtain ⟨hb,hw,_⟩ := (e.evolution _ d hy' hsize' hD).1.2 t (abs_le.mp hWin)
  obtain ⟨hScalar,hPosition,hVelocity⟩ := facePast_radialFreeData_of_orthogonal hw
    (fun U => facePast_seed_flow_orthogonal e U hχ hz hD hsize' hWin)
  obtain ⟨hC,hN,hV⟩ := smallStationaryClass_orthogonal_readings
    e.stationaryBranch hb hw hScalar (e.constrained _ hb hw).1 hPosition hVelocity
  constructor
  · simpa only [FacePastSphericalSlice,Canonical.segment,congrFun hStart 0] using
      (show (∀ i j y, position (e.flow (energyData c z) t) (tt i j) y = 0) ∧ _ from
        ⟨fun i j y => congrFun (scalar_tensor_fields hScalar i j).1 y,hC,hN,hV⟩)
  · simpa only [Canonical.waitScalar,scalarPath,Canonical.segment,congrFun hStart 0] using hPosition

/-- The physical metric on any regular singleton with a radial seed has
the exact isotropic ADM rows before construction of its null cones. -/
theorem facePast_radialMetric_of_regular {χ : Test} {p : Param} (hχ : Completion χ)
    (hz : Seed c χ p z) {t : ℝ} (ht : Regular e [(z,t)])
    {y : Space3} (hr : 0 < ‖y‖) :
    waitMetric e [(z,0)] 0 (t,y) = pilotRadialADM (singletonPsi e z (t,‖y‖))
      (singletonLapse e z (t,‖y‖)) (singletonShift e z (t,‖y‖)) (grazingUnitRadius y) := by
  let w := Canonical.segment e [(z,0)] 0 t
  let a := e.lift w
  let V (q : Space3) : Space3 := WithLp.toLp 2 (fun i : Axis => a.2.2 i q)
  let n := grazingUnitRadius y
  let r := ‖y‖
  obtain ⟨hTT,hRad,hLapse,hVE⟩ := (facePast_sphericalSlice_of_regular hχ hz ht).1
  have hn : ‖n‖ = 1 := grazingUnitRadius_norm (norm_pos_iff.mp hr)
  let U := (ℝ ∙ (axis 0 - n))ᗮ.reflection
  have hU : U (axis 0) = n := Submodule.reflection_sub (by simp [axis,hn])
  have hUy : U (radialPoint r) = y := by
    rw [radialPoint,map_smul,hU]
    change ‖y‖ • (‖y‖⁻¹ • y) = y
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hShift : V y = singletonShift e z (t,r) • n := by
    rw [← hUy,show V (U (radialPoint r)) = U (V (radialPoint r)) from hVE U (radialPoint r),
      spherical_shift_axis V hVE r,map_smul,hU]
    rfl
  have hConf : 1 + a.1.1 y = singletonConformal e z (t,r) := by
    rw [← hUy,show a.1.1 (U (radialPoint r)) = a.1.1 (radialPoint r) from hRad U (radialPoint r)]
    rfl
  have hN : 1 + a.2.1 y = singletonLapse e z (t,r) := by
    rw [← hUy,show a.2.1 (U (radialPoint r)) = a.2.1 (radialPoint r) from hLapse U (radialPoint r)]
    rfl
  have hSpatial (u : Space3) :
      spatialMetric c w a u = (1 + a.1.1 u) • (1 : Mat3) := by
    ext i j
    have h : position w (tt i j) u = 0 := hTT i j u
    simp [spatialMetric,h,kr,Matrix.one_apply]
  obtain ⟨hy,d,hd,hsize,hsmall,hwin⟩ := ht ⟨0,by simp⟩
  have hStart : Canonical.restart e [(z,t)] 0 = Canonical.restart e [(z,0)] 0 := by
    simp [Canonical.restart,Canonical.follow]
  rw [hStart] at hy hsize
  have hWin : |t| ≤ e.time/d := by
    apply (le_div_iff₀ hd).mpr
    simpa using hwin
  obtain ⟨hb,hw,_⟩ := (e.evolution _ d hy hsize ⟨hd,by simpa using hsmall⟩).1.2 t (abs_le.mp hWin)
  have hMetric := ((e.constrained w hb hw).1.margins (radialPoint r)).1
  rw [hSpatial] at hMetric
  have hPos : 0 < singletonConformal e z (t,r) := by
    simpa [singletonConformal,a,w] using hMetric.diag_pos (i := (0 : Axis))
  have hPsi : singletonPsi e z (t,r)^4 = singletonConformal e z (t,r) :=
    Real.rpow_inv_natCast_pow (n := 4) hPos.le (by decide)
  change assemble (spatialMetric c w a y) (1 + a.2.1 y) (fun j => V y j) = _
  rw [hSpatial,hConf,hN,hShift,pilotRadialADM,hPsi]
  rfl

end QG.Scalar.Laboratory
