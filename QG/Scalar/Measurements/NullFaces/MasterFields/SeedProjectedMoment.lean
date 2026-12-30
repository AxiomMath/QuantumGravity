import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClock
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixed
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarPrimitive

/-! The local momentum of Volume III on the original curved Bondi cut. -/

noncomputable section

open Filter Matrix MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param Duo Harmonics ModeIndex angular polarA movePoints)
open QG.Canonical.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedProjectedMomentum (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Source) (r : ℝ) : Duo :=
  let a := angular j
  let ell := seedProjectedLapse D H j v.1
  let U := seedProjectedShift D H j v.1
  let Q := r^4 * deriv U r / D.k (0,r)
  let Y := rawEven D H v j r
  let V := D.V (0,r)
  ![a/c.gamma * (Q + r^2*ell r) + polarA c a*r*Y 0,
    (2*r*φu D r - V*φr D r)*Y 1 -
      2/c.gamma * (seedProjectedClock D H j v.1 r + a*r^2*U r - V*ell r)]

private theorem seedProjectedMomentum_background
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
      HasDerivAt (fun s => 2*s*φu D s - D.V (0,s)*φr D s) (D.V (0,r)*φr D r/r) r := by
  intro D r hr
  have hp : ((0 : ℝ),r) ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc (Ioc_subset_Icc_self hr)⟩
  have hAt := (P.open_u.prod P.open_s).mem_nhds hp
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth (P.open_u.prod P.open_s) P.fields.smooth.2.2
  have hU' := seedUpper_sliceR ((hU.contDiffAt hAt).differentiableAt (by simp))
  have hF' := seedUpper_sliceR ((hF.contDiffAt hAt).differentiableAt (by simp))
  have hV := P.fields.radialEinstein (0,r) hp hr.1
  have hWave := P.scalarWave hχ hz (a := (0,r)) hp hr.1
  let G (s : ℝ) := s * angularSliceDeriv P.fields.φ (0,s)
  have hG : HasDerivAt G
      ((P.fields.k (0,r) * radialSliceDeriv P.fields.φ (0,r) +
        P.fields.V (0,r) * (radialSliceDeriv (radialSliceDeriv P.fields.φ) (0,r) +
          radialSliceDeriv P.fields.φ (0,r)/r))/2) r := by
    apply ((hasDerivAt_id' r).fun_mul hU').congr_deriv
    change 2 * (angularSliceDeriv P.fields.φ (0,r) + r *
      radialSliceDeriv (angularSliceDeriv P.fields.φ) (0,r)) = _ at hWave
    rw [one_mul]
    exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2 (by linarith only [hWave])
  have h := (hG.const_mul 2).sub (hV.mul hF')
  change HasDerivAt (fun s => 2 * (s*φu D s) - D.V (0,s)*φr D s) _ r at h
  have he : (fun s => 2 * (s*φu D s) - D.V (0,s)*φr D s) =
      fun s => 2*s*φu D s - D.V (0,s)*φr D s := by
    funext s
    ring
  rw [he] at h
  apply h.congr_deriv
  change 2 * ((P.fields.k (0,r) * radialSliceDeriv P.fields.φ (0,r) +
    P.fields.V (0,r) * (radialSliceDeriv (radialSliceDeriv P.fields.φ) (0,r) +
      radialSliceDeriv P.fields.φ (0,r)/r))/2) -
    (P.fields.k (0,r) * radialSliceDeriv P.fields.φ (0,r) +
      P.fields.V (0,r) * radialSliceDeriv (radialSliceDeriv P.fields.φ) (0,r)) = _
  change _ = P.fields.V (0,r) * radialSliceDeriv P.fields.φ (0,r)/r
  ring

/-- The three projected Einstein constraints and the background wave give
the momentum equation through the marked rim, in ordinary radial derivatives. -/
theorem SeedDiamondRawInputs.signedGreen_projectedMomentum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j → ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
        HasDerivAt (seedProjectedMomentum D H j v)
          ((2 : ℝ) • (polarB D (angular j) r).transpose.mulVec (deriv (rawEven D H v j) r) -
            (polarJ D r).transpose.mulVec (seedProjectedMomentum D H j v r)) r := by
  intro D J R A hR hA ξ v hGauge hBondi H j ha r hr
  let a := angular j
  let ell := seedProjectedLapse D H j v.1
  let U := seedProjectedShift D H j v.1
  let w := seedProjectedClock D H j v.1
  let ψ := seedProjectedScalar D H j v.2
  let Y := rawEven D H v j
  let X (s : ℝ) := Y s 0
  let Z (s : ℝ) := Y s 1
  let V (s : ℝ) := D.V (0,s)
  let k (s : ℝ) := D.k (0,s)
  let Q (s : ℝ) := s^4 * deriv U s / k s
  let N := seedProjectedMomentum D H j v
  have hγ := (QG.Geometry.gamma_pos c).ne'
  have ha₀ : 0 < a := lt_trans (by norm_num) ha
  have hr₀ := hr.1.ne'
  have hp := D.chart.2.1 hr
  have hk : k r ≠ 0 := (D.chart.2.2.2 (0,r) hp).1.ne'
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hFields (n : Angle) (m : ℕ) :=
    seedSphere_fields_contDiffAt D v.1 (p := ((0,r),n.val)) hp
      (hReg (0,r) hp n.val (mem_sphere_zero_iff_norm.mp n.property) m).1
      (P.seedSphere_V_contDiffAt hχ hz (0,r) hp m)
  have hU : DifferentiableAt ℝ U r :=
    seedSphere_shift_differentiableAt D H j v.1 hr₀ (fun n => (hFields n 1).2.2)
  have hψ := seedSphere_readScalar_hasDerivAt H j
    (F := seedSphereScalar D v.2) (r := r) (fun n =>
      seedSphere_scalar_contDiffAt D v.2 (p := ((0,r),n.val)) hp
        (hReg (0,r) hp n.val (mem_sphere_zero_iff_norm.mp n.property) 1).2.1)
  change HasDerivAt ψ _ r at hψ
  have hZ : HasDerivAt Z (ψ r + r*deriv ψ r) r := by
    change HasDerivAt (fun s => s * ψ s) _ r
    simpa only [one_mul] using (hasDerivAt_id' r).fun_mul hψ.differentiableAt.hasDerivAt
  have hXdiv := seedSphere_rawShape_differentiableAt D H j v hr₀
    (fun n i l => seedSphere_block_contDiffAt D v.1 (p := ((0,r),n.val)) hp
      (hReg (0,r) hp n.val (mem_sphere_zero_iff_norm.mp n.property) 1).1 i l)
  change DifferentiableAt ℝ (fun s => X s/s) r at hXdiv
  have hXe : X =ᶠ[𝓝 r] fun s => s*(X s/s) := by
    filter_upwards [isOpen_ne.mem_nhds hr₀] with s hs
    field_simp
  have hX := ((hasDerivAt_id' r).fun_mul hXdiv.hasDerivAt).congr_of_eventuallyEq hXe
  have hX' : HasDerivAt X (deriv X r) r := hX.differentiableAt.hasDerivAt
  have hXd : deriv X r = X r/r + r*deriv (fun s => X s/s) r := by simpa using hX.deriv
  have hY : HasDerivAt Y ![deriv X r,ψ r + r*deriv ψ r] r := by
    apply hasDerivAt_pi.mpr
    rw [Fin.forall_fin_two]
    exact ⟨hX',hZ⟩
  have hL := P.signedGreen_projectedRadial hχ hz hR hA hGauge hBondi H j hr
  change HasDerivAt ell (c.gamma/2*r*φr D r*deriv ψ r) r at hL
  have hMix := P.signedGreen_projectedMixed hχ hz hR hA hGauge hBondi H j hr ha₀
  change HasDerivAt Q
    (r^2*deriv ell r - 2*r*ell r + r^2*(c.gamma*polarA c a/a)*
      deriv (fun s => X s/s) r + c.gamma*r^2*φr D r*ψ r) r at hMix
  have hClock := P.signedGreen_projectedClock hχ hz hR hA hGauge hBondi H j hr
  change HasDerivAt w (((2+a)*k r*ell r + k r*(c.gamma*polarA c a*(X r/r)) -
    a*deriv (fun s => s^4*U s) r/r^2)/2) r at hClock
  have hFlux : deriv (fun s => s^4*U s) r = 4*r^3*U r+r^4*deriv U r := by
    simpa using (((hasDerivAt_id' r).fun_pow 4).fun_mul hU.hasDerivAt).deriv
  have hV : HasDerivAt V (k r) r :=
    P.fields.radialEinstein (0,r) ⟨P.zero_u,P.arc (Ioc_subset_Icc_self hr)⟩ hr.1
  have hP₀ := seedProjectedMomentum_background P hχ hz hr
  have hFirst : HasDerivAt (fun s => N s 0)
      (2*polarA c a*r*deriv X r + a*r^2*φr D r*(ψ r+r*deriv ψ r)) r := by
    have h := ((hMix.add (((hasDerivAt_id' r).fun_pow 2).fun_mul hL)).const_mul
      (a/c.gamma)).add (((hasDerivAt_id' r).const_mul (polarA c a)).mul hX')
    refine h.congr_deriv ?_
    rw [hL.deriv,hXd]
    field_simp [ha₀.ne',hγ,hr₀]
    ring
  have hResidual : HasDerivAt (fun s => w s+a*s^2*U s - V s*ell s)
      (c.gamma*k r*(N r 0)/(2*r^2) - V r*(c.gamma/2*r*φr D r*deriv ψ r)) r := by
    have h := (hClock.add ((((hasDerivAt_id' r).fun_pow 2).const_mul a).mul
      hU.hasDerivAt)).sub (hV.mul hL)
    apply h.congr_deriv
    rw [hFlux]
    change _ = c.gamma*k r*(a/c.gamma*(Q r+r^2*ell r)+polarA c a*r*X r)/(2*r^2) -
      V r*(c.gamma/2*r*φr D r*deriv ψ r)
    unfold Q
    field_simp [hr₀,hk,hγ]
    ring
  have hSecond : HasDerivAt (fun s => N s 1)
      (2*r*φu D r*(ψ r+r*deriv ψ r) - k r/r^2*N r 0) r := by
    have h := (hP₀.mul hZ).sub (hResidual.const_mul (2/c.gamma))
    apply h.congr_deriv
    change _ * Z r + _ - _ = _
    change V r*φr D r/r*(r*ψ r) + (2*r*φu D r-V r*φr D r)*(ψ r+r*deriv ψ r) -
      (2/c.gamma)*(c.gamma*k r*(N r 0)/(2*r^2) -
        V r*(c.gamma/2*r*φr D r*deriv ψ r)) = _
    field_simp [hr₀,hγ]
    ring
  rw [hY.deriv]
  apply hasDerivAt_pi.mpr
  rw [Fin.forall_fin_two]
  constructor
  · refine hFirst.congr_deriv ?_
    simp [polarB,polarC,polarG,polarJ]
    ring
  · refine hSecond.congr_deriv ?_
    simp [polarB,polarC,polarG,polarJ,k]
    ring

end QG.Scalar.Laboratory
