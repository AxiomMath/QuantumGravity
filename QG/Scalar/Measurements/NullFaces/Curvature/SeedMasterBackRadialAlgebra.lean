import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialSetup

/-! Conversion of the raw coordinate radial coefficients to the characteristic momenta. -/

noncomputable section

open Filter QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterReduced_radial_mul seedMasterReduced_radial_radius
  seedMasterReduced_radial_radiusSq seedMasterReduced_radial_radiusFour
  seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "R" => radialSliceDeriv

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterBackRadial_neg {g : QuotientPoint → ℝ} {a : QuotientPoint}
    (hg : DifferentiableAt ℝ g a) :
    radialSliceDeriv (fun q => -g q) a = -radialSliceDeriv g a :=
  (seedUpper_sliceR hg).neg.deriv

theorem chart_radial_algebra (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a) :
    let D := P.realize hχ hz
    let r := a.2
    let K (q : QuotientPoint) := -D.k q
    let E (q : QuotientPoint) := D.k q * (D.V q/q.2)
    let k := K a
    let kr := radialSliceDeriv K a
    let ell := v.lapse a
    let ellr := radialSliceDeriv v.lapse a
    let L := v.chartLapse D
    let T := v.chartTime D
    let U := v.chartShift
    let S := v.chartShear
    (-R L a / k + L a*kr/k^2 + 2*L a/(r*k) = -ellr + 2*ell/r) ∧
    ((R (R U) a - 2*U a/r^2)/k - kr*(R U a-2*U a/r)/k^2 =
      R (seedMasterOddQ D v.shift) a/r^2) ∧
    (R S a - 2*S a/r = r^2*R v.shear a) ∧
    (R U a + 2*U a/r = -R (fun q => q.2^4*v.shift q) a/r^2) ∧
    ((T a+2*E a*ell)/k + r*(R T a+2*R E a*ell+E a*ellr)/k -
      r*(T a+2*E a*ell)*kr/k^2 = R v.clock a - D.k a*ell) := by
  intro D r K E k kr ell ellr L T U S
  obtain ⟨hs,_,hU,hL,hw⟩ := hv
  have hk₂ := (D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds ha)
  have hkd := hk₂.differentiableAt two_ne_zero
  have hk : D.k a ≠ 0 := (D.chart.2.2.2 a ha).1.ne'
  have hr : r ≠ 0 := (D.chart.2.2.2 a ha).2.1.ne'
  have hUd := hU.differentiableAt (by simp)
  have hU₂ := hU.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hUrd := (radialSliceDeriv_contDiffAt (m := 1) hU₂).differentiableAt_one
  have hLd := hL.differentiableAt (by simp)
  have hwd := hw.differentiableAt (by simp)
  have hkr : kr = -R D.k a := seedMasterBackRadial_neg hkd
  have hLr : R L a = (-R D.k a)*ell + k*ellr := by
    change R (fun q => (-D.k q) * v.lapse q) a = _
    rw [seedMasterReduced_radial_mul (g := fun q => -D.k q) hkd.neg hLd,
      seedMasterBackRadial_neg hkd]
  have hUr {q : QuotientPoint} (hq : DifferentiableAt ℝ v.shift q) :
      R U q = -(2*q.2*v.shift q+q.2^2*R v.shift q) := by
    rw [show U = (fun q => -(q.2^2*v.shift q)) from funext fun q => neg_mul _ _]
    rw [seedMasterBackRadial_neg (g := fun q => q.2^2*v.shift q)
      ((differentiableAt_snd.pow 2).mul hq),
      seedMasterReduced_radial_radiusSq hq]
  have hUrr : R (R U) a = -(2*v.shift a+4*r*R v.shift a+r^2*R (R v.shift) a) := by
    have he : R U =ᶠ[𝓝 a] fun q => -(2*q.2*v.shift q+q.2^2*R v.shift q) :=
      (hU₂.eventually (by simp)).mono fun _ hq => hUr (hq.differentiableAt two_ne_zero)
    rw [seedMasterReduced_radial_congr he]
    have h₁ := (hasDerivAt_id' r).const_mul 2 |>.fun_mul (seedUpper_sliceR hUd)
    have h₂ := ((hasDerivAt_id' r).pow 2).fun_mul (seedUpper_sliceR hUrd)
    have hd := (h₁.fun_add h₂).neg.deriv
    change R (fun q => -(2*q.2*v.shift q+q.2^2*R v.shift q)) a = _ at hd
    rw [hd]
    simp only [Pi.pow_apply,r,Prod.mk.eta]
    ring
  have hQr : R (seedMasterOddQ D v.shift) a =
      ((4*r^3*R v.shift a+r^4*R (R v.shift) a)*D.k a-r^4*R v.shift a*R D.k a)/(D.k a)^2 := by
    have hN := seedUpper_sliceR (f := fun q => q.2^4*R v.shift q)
      ((differentiableAt_snd.pow 4).mul hUrd)
    have hd := (hN.div (seedUpper_sliceR hkd) hk).deriv
    change R (seedMasterOddQ D v.shift) a = _ at hd
    rw [hd,seedMasterReduced_radial_radiusFour hUrd]
  have hV := P.seedSphere_V_contDiffAt hχ hz a ha 1
  let B (q : QuotientPoint) := D.V q/q.2
  let W (q : QuotientPoint) := v.clock q/q.2
  have hBd : DifferentiableAt ℝ B a := (hV.div contDiffAt_snd hr).differentiableAt_one
  have hBr : R B a = (D.k a-B a)/r := P.seedMasterChart_background_ratio hχ hz ha
  have hWd : DifferentiableAt ℝ W a := by
    exact ((hw.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).div contDiffAt_snd hr).differentiableAt_one
  have hWr : R W a = (R v.clock a*r-v.clock a)/r^2 := by
    have hd := ((seedUpper_sliceR hwd).div (hasDerivAt_id' r) hr).deriv
    change R W a = _ at hd
    simpa only [mul_one] using hd
  have hE : R E a = R D.k a*B a+D.k a*R B a := seedMasterReduced_radial_mul hkd hBd
  have hTE : T = fun q => (-D.k q)*(B q*v.lapse q+W q) := by
    funext q
    dsimp only [T,chartTime,B,W]
    ring
  have hSum : R (fun q => B q*v.lapse q+W q) a =
      R B a*ell+B a*ellr+R W a :=
    (((seedUpper_sliceR hBd).fun_mul (seedUpper_sliceR hLd)).fun_add (seedUpper_sliceR hWd)).deriv
  have hTr : R T a = (-R D.k a)*(B a*ell+W a) +
      k*(R B a*ell+B a*ellr+R W a) := by
    rw [hTE,seedMasterReduced_radial_mul (g := fun q => -D.k q)
      (f := fun q => B q*v.lapse q+W q) hkd.neg ((hBd.mul hLd).add hWd),
      seedMasterBackRadial_neg hkd,hSum]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hLr,hkr]
    dsimp only [L,chartLapse,k,K]
    field_simp [hk,hr]
    ring
  · rw [hUrr,hUr hUd,hQr,hkr]
    dsimp only [U,chartShift,k,K]
    field_simp [hk,hr]
    ring
  · change R (fun q => q.2^2*v.shear q) a - 2*(r^2*v.shear a)/r = _
    rw [seedMasterReduced_radial_radiusSq (hs.differentiableAt (by simp))]
    field_simp [hr]
    ring
  · rw [hUr hUd,seedMasterReduced_radial_radiusFour hUd]
    dsimp only [U,chartShift]
    field_simp [hr]
    ring
  · rw [hTr,hE,hBr,hWr,hkr,hTE]
    dsimp only [k,K,W,E,B,r,ell]
    field_simp [hk,show a.2 ≠ 0 from hr]
    ring

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
