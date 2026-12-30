import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
import QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
import QG.Scalar.Geometry.Spacetime.ADMRicci
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent
import QG.Scalar.Geometry.Spacetime.HarmonicEinstein

/-! The radial shear read of the ADM second fundamental form. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.Canonical QG.Scalar.Geometry.ADM NativePilotAdmission
open QG.Canonical.BH.FractionSymbol
open private norm_radialPoint_of_pos partialD_axis_eq_deriv partialD_zero_coord_mul
  from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private unit_radial from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace

/-- The Cartesian spatial metric of the original isotropic radial chart. -/
def rimRadialSpatial (ψ : ℝ × ℝ → ℝ) (x : Four) : Mat3 :=
  ψ (x.1,‖x.2‖)^4 • (1 : Mat3)

/-- The Cartesian shift of the original isotropic radial chart. -/
def rimRadialShift (V : ℝ × ℝ → ℝ) (i : Axis) (x : Four) : ℝ :=
  V (x.1,‖x.2‖) * grazingUnitRadius x.2 i

private theorem rimRadialShift_diagonal {V : ℝ × ℝ → ℝ} {t r : ℝ} (hr : 0 < r)
    (hV : DifferentiableAt ℝ V (t,r)) :
    d4 (rimRadialShift V 0) 1 (t,radialPoint r) = deriv (fun s => V (t,s)) r ∧
    d4 (rimRadialShift V 1) 2 (t,radialPoint r) = V (t,r) / r := by
  let y := radialPoint r
  have hNorm : ‖y‖ = r := norm_radialPoint_of_pos hr
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (hNorm ▸ hr.ne')
  have hMap : DifferentiableAt ℝ (fun q : Four => (q.1,‖q.2‖)) (t,y) :=
    differentiableAt_fst.prodMk
      ((differentiableAt_id.norm ℝ hy).comp (t,y) differentiableAt_snd)
  have hRadius : DifferentiableAt ℝ (fun q : Four => ‖q.2‖) (t,y) :=
    (differentiableAt_id.norm ℝ hy).comp (t,y) differentiableAt_snd
  have hValue : DifferentiableAt ℝ (fun q : Four => V (q.1,‖q.2‖)) (t,y) :=
    (hNorm.symm ▸ hV).comp (t,y) hMap
  have hFactor : DifferentiableAt ℝ (fun q : Four => V (q.1,‖q.2‖) * ‖q.2‖⁻¹) (t,y) :=
    hValue.mul (hRadius.inv (norm_ne_zero_iff.mpr hy))
  have hEntry (i : Axis) : DifferentiableAt ℝ (rimRadialShift V i) (t,y) := by
    have hCoord : DifferentiableAt ℝ (fun q : Four => q.2 i) (t,y) := by
      have h : DifferentiableAt ℝ (fun x : Space3 => x i) y :=
        (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).differentiableAt
      have hs : DifferentiableAt ℝ (Prod.snd : Four → Space3) (t,y) := differentiableAt_snd
      exact h.comp (t,y) hs
    convert hFactor.mul hCoord using 1
    funext q
    simp only [rimRadialShift,grazingUnitRadius,PiLp.smul_apply,smul_eq_mul,Pi.mul_apply]
    ring
  constructor
  · change d4 (rimRadialShift V 0) (0 : Axis).succ (t,y) = _
    rw [d4_space (hEntry 0) (0 : Axis)]
    have hFixed : DifferentiableAt ℝ (fun x => rimRadialShift V 0 (t,x)) (radialPoint r) :=
      (hEntry 0).comp y ((differentiableAt_const t).prodMk differentiableAt_id)
    change partialD (fun x => rimRadialShift V 0 (t,x)) 0 (radialPoint r) = _
    rw [partialD_axis_eq_deriv hFixed]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hn : grazingUnitRadius (radialPoint s) = axis 0 := unit_radial (by simp [axis]) hs
    simp [rimRadialShift,hn,norm_radialPoint_of_pos hs,axis]
  · change d4 (rimRadialShift V 1) (1 : Axis).succ (t,y) = _
    rw [d4_space (hEntry 1) (1 : Axis)]
    let g (x : Space3) := V (t,‖x‖) * ‖x‖⁻¹
    have hg : DifferentiableAt ℝ g y :=
      hFactor.comp y ((differentiableAt_const t).prodMk differentiableAt_id)
    have he : (fun x => rimRadialShift V 1 (t,x)) = fun x => x 1 * g x := by
      funext x
      simp only [rimRadialShift,grazingUnitRadius,PiLp.smul_apply,smul_eq_mul,g]
      ring
    have hCoord : y 1 = 0 := by simp [y,radialPoint,axis,PiLp.smul_apply]
    rw [he,partialD_zero_coord_mul hCoord hg]
    simp only [g,hNorm,div_eq_mul_inv]

/-- On the original radial axis the normal Lie transport cancels
between the two equal conformal diagonal entries. The second-form
difference is exactly the radial shift strain with its physical lapse. -/
theorem rimRadial_secondForm_difference {ψ N V : ℝ × ℝ → ℝ} {t r : ℝ}
    (hr : 0 < r) (hV : DifferentiableAt ℝ V (t,r)) :
    let h := rimRadialSpatial ψ
    let n (q : Four) := N (q.1,‖q.2‖)
    let v := rimRadialShift V
    secondForm h n v (t,radialPoint r) 0 0 - secondForm h n v (t,radialPoint r) 1 1 =
      -(ψ (t,r)^4 / N (t,r)) * (deriv (fun s => V (t,s)) r - V (t,r) / r) := by
  intro h n v
  let q : Four := (t,radialPoint r)
  have hn : ‖q.2‖ = r := norm_radialPoint_of_pos hr
  have hEq : (fun p => h p 0 0) = (fun p => h p 1 1) := by
    funext p
    simp [h,rimRadialSpatial]
  have hLower (i : Axis) :
      shiftLower h v q i i = ψ (t,r)^4 * d4 (v i) i.succ q := by
    simp [shiftLower,h,rimRadialSpatial,hn,Matrix.one_apply,show q.1 = t from rfl]
  obtain ⟨h0,h1⟩ := rimRadialShift_diagonal hr hV
  change d4 (v 0) (0 : Axis).succ q = _ at h0
  change d4 (v 1) (1 : Axis).succ q = _ at h1
  change secondForm h n v q 0 0 - secondForm h n v q 1 1 = _
  simp only [secondForm,lapseCurvature,hLower,h0,h1,hEq,n,hn]
  ring

/-- On an initially motionless conformal slice the angular and radial
scalar stresses agree when both spatial scalar gradients vanish. The
original ADM Ricci equation therefore reads the time derivative of
the second-form difference as the lapse Hessian minus the spatial Ricci
term. This uses the same sign convention as the future radial chart. -/
theorem rimADM_secondForm_initialRate {c : Constants} {h : Four → Mat3} {N : Function4}
    {V : Axis → Function4} {φ : Function4} {y : Space3}
    (H : RegularADM h N V (0,y)) (hV : ∀ i, V i (0,y) = 0)
    (hK : ∀ i j, secondForm h N V (0,y) i j = 0)
    (hφ₀ : d4 φ (0 : Axis).succ (0,y) = 0) (hφ₁ : d4 φ (1 : Axis).succ (0,y) = 0)
    (hEq : fieldEq c (admMetric h N V) φ (0,y) = 0) :
    deriv (fun t => secondForm h N V (t,y) 0 0 - secondForm h N V (t,y) 1 1) 0 =
      (sliceLapseHessian h N (0,y) 0 0 - sliceLapseHessian h N (0,y) 1 1) -
        N (0,y) * (ricci3 (fun x => h (0,x)) y 0 0 - ricci3 (fun x => h (0,x)) y 1 1) := by
  let g := admMetric h N V
  let p : Four := (0,y)
  have hRic := (QG.Scalar.Geometry.Gauge.ricci_eq_scalarDyad_of_fieldEq
    H.metric_unit H.symmetry.self_of_nhds hEq).1
  have hRicci : ricci g p (0 : Axis).succ (0 : Axis).succ =
      ricci g p (1 : Axis).succ (1 : Axis).succ := by
    rw [hRic]
    simp only [scalarDyad,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,hφ₀,hφ₁,mul_zero]
  have hRead (i : Axis) :
      N p * ricci g p i.succ i.succ =
        N p * ricci3 (fun x => h (0,x)) y i i +
          deriv (fun s => secondForm h N V (s,y) i i) 0 -
          sliceLapseHessian h N p i i := by
    have hD := ((H.secondForm_smooth i i).differentiableAt (by decide))
    have hc := H.ricci_spatial i i
    dsimp only at hc
    simpa only [g,p,normalD,hV,hK,zero_mul,mul_zero,sub_zero,
      Finset.sum_const_zero,add_zero,d4_time hD] using hc
  have hD (i : Axis) : DifferentiableAt ℝ (fun s => secondForm h N V (s,y) i i) 0 := by
    have hh : DifferentiableAt ℝ (fun q => secondForm h N V q i i) (0,y) :=
      (H.secondForm_smooth i i).differentiableAt (by decide)
    have hLine : DifferentiableAt ℝ (fun s : ℝ => (s,y)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const y)
    exact hh.comp 0 hLine
  rw [deriv_fun_sub (hD 0) (hD 1)]
  have h0 := hRead 0
  rw [hRicci] at h0
  linarith only [h0,hRead 1]

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
