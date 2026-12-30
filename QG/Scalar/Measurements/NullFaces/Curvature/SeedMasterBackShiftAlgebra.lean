import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackShiftAlgebraDefs
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealRadialEinstein

/-! Conversion of the mixed time-angular coefficients to the characteristic momentum. -/

noncomputable section

open Filter QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint ModeIndex angular)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private radialSliceDeriv angularSliceDeriv radialSliceDeriv_contDiffAt radial_angular_comm
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMasterReduced_angular_smooth seedMasterReduced_radial_mul
  seedMasterReduced_radial_radiusSq seedMasterReduced_radial_congr
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "R" => radialSliceDeriv
local notation "T" => angularSliceDeriv

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

theorem timeAngular_algebra (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (j : ModeIndex) {a : QuotientPoint}
    (ha : a ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt a) :
    let D := P.realize hχ hz
    let r := a.2
    (2*r^2*v.timeAngularVector D j a =
      2*r^2*v.shift a - T (seedMasterReducedQ P v.shift) a -
        (angular j-2)*r^2*(T v.shear a - D.V a/r*R v.shear a) -
        (if j.type = .odd then angular j else 0)*r^2*v.shift a) ∧
    (2*r^2*v.timeAngularScalar D a =
      (c.gamma*r^2*(R D.φ a)^2/4-1)*v.clock a -
        2*D.V a*v.lapse a + r*D.V a*R v.lapse a + r*R v.clock a - r^2*T v.lapse a -
        c.gamma*r^2*(T D.φ a - D.V a/r*R D.φ a)*v.scalar a) := by
  intro D r
  let K (q : QuotientPoint) := -D.k q
  let E (q : QuotientPoint) := D.k q*(D.V q/q.2)
  let B (q : QuotientPoint) := D.V q/q.2
  let W (q : QuotientPoint) := v.clock q/q.2
  let k := K a
  let U := v.chartShift
  let S := v.chartShear
  obtain ⟨hs,_,hu,hℓ,hw⟩ := hv
  have hkb := (D.chart.2.2.2 a ha).1.ne'
  have hrp := (D.chart.2.2.2 a ha).2.1
  have hr : r ≠ 0 := hrp.ne'
  have hk : k ≠ 0 := neg_ne_zero.mpr hkb
  have hKsd := (D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds ha)
  have hK₁ : DifferentiableAt ℝ K a := (hKsd.differentiableAt two_ne_zero).neg
  have hV := P.seedSphere_V_contDiffAt hχ hz a ha 1
  have hBd : DifferentiableAt ℝ B a := (hV.div contDiffAt_snd hr).differentiableAt_one
  have hBr : R B a = (D.k a - B a)/r := P.seedMasterChart_background_ratio hχ hz ha
  have hER : R E a = -(R K a*B a + k*R B a) := by
    have hd := ((seedUpper_sliceR hK₁).fun_mul (seedUpper_sliceR hBd)).neg.deriv
    change R (fun q => -(K q*B q)) a = _ at hd
    rw [show E = (fun q => -(K q*B q)) by funext q; simp [E,K,B],hd]
  have hEB : E a = -k*B a := by simp [E,k,K,B]
  have hD : E a/k = -B a := by
    rw [hEB]
    field_simp [hk]
  have hCombined : R E a + E a/k*(k/r - R K a) = k^2/r := by
    rw [hD,hER,hBr]
    rw [show D.k a = -k by simp [k,K]]
    ring
  have hu₂ := hu.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hud := hu₂.differentiableAt two_ne_zero
  have hUR : R U a = -(2*r*v.shift a+r^2*R v.shift a) := by
    have hd := (((hasDerivAt_id' r).pow 2).fun_mul (seedUpper_sliceR hud)).neg.deriv
    change R (fun q => -(q.2^2*v.shift q)) a = _ at hd
    rw [show U = (fun q => -(q.2^2*v.shift q)) by funext q; simp [U,chartShift],hd]
    simp only [r,Pi.pow_apply,Prod.mk.eta,mul_one]
    norm_num
  have hUT {q : QuotientPoint} (hq : DifferentiableAt ℝ v.shift q) :
      T U q = -(q.2^2*T v.shift q) := by
    have hd := ((seedUpper_sliceU hq).const_mul (-(q.2^2))).deriv
    exact hd.trans (neg_mul _ _)
  have hURT : R (T U) a = -(2*r*T v.shift a+r^2*T (R v.shift) a) := by
    have he : T U =ᶠ[𝓝 a] fun q => -(q.2^2*T v.shift q) :=
      (hu₂.eventually (by decide)).mono fun _ hq => hUT (hq.differentiableAt two_ne_zero)
    have huT := (seedMasterReduced_angular_smooth hu₂).differentiableAt_one
    have hd := (((hasDerivAt_id' r).pow 2).fun_mul (seedUpper_sliceR huT)).neg.deriv
    change R (fun q => -(q.2^2*T v.shift q)) a = _ at hd
    rw [seedMasterReduced_radial_congr he,hd,radial_angular_comm hu₂]
    simp only [r,Pi.pow_apply,Prod.mk.eta,mul_one]
    norm_num
  have hQ : T (seedMasterReducedQ P v.shift) a =
      -(r^4*T (R v.shift) a)/k + r^4*R v.shift a*T K a/k^2 := by
    have huR := (radialSliceDeriv_contDiffAt (m := 1) hu₂).differentiableAt_one
    have hd := ((seedUpper_sliceU huR).const_mul (-(r^4))).div (seedUpper_sliceU hK₁) hk
    have hq : (fun t => seedMasterReducedQ P v.shift (t,a.2)) =
        fun t => -(r^4)*R v.shift (t,a.2)/K (t,a.2) := by
      funext t
      change r^4*R v.shift (t,a.2)/D.k (t,a.2) = _
      dsimp only [K]
      rw [div_neg,neg_mul,neg_div,neg_neg]
    change deriv (fun t => seedMasterReducedQ P v.shift (t,a.2)) a.1 = _
    have hh := hd.deriv
    change deriv (fun t => -(r^4)*R v.shift (t,a.2)/K (t,a.2)) a.1 =
      (-(r^4)*T (R v.shift) a*k - (-(r^4)*R v.shift a)*T K a)/k^2 at hh
    rw [hq,hh]
    field_simp [hk]
    ring
  have hsT : T S a = r^2*T v.shear a :=
    ((seedUpper_sliceU (hs.differentiableAt (by simp))).const_mul (r^2)).deriv
  have hsR : R S a - 2*S a/r = r^2*R v.shear a := by
    change R (fun q => q.2^2*v.shear q) a - 2*(r^2*v.shear a)/r = _
    rw [seedMasterReduced_radial_radiusSq (hs.differentiableAt (by simp))]
    field_simp [hr]
    ring
  have hℓd := hℓ.differentiableAt (by simp)
  have hwd := hw.differentiableAt (by simp)
  have hWd : DifferentiableAt ℝ W a :=
    ((hw.of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).div contDiffAt_snd hr).differentiableAt_one
  have hWr : R W a = (R v.clock a*r - v.clock a)/r^2 := by
    have hd := ((seedUpper_sliceR hwd).div (hasDerivAt_id' r) hr).deriv
    change R W a = _ at hd
    simpa only [mul_one] using hd
  have hLT : T (v.chartLapse D) a = T K a*v.lapse a + k*T v.lapse a :=
    ((seedUpper_sliceU hK₁).fun_mul (seedUpper_sliceU hℓd)).deriv
  have hTime : v.chartTime D = fun q => K q*(B q*v.lapse q+W q) := by
    funext q
    dsimp only [chartTime,K,B,W]
    ring
  have hRT : R (v.chartTime D) a = R K a*(B a*v.lapse a+W a) +
      k*(R B a*v.lapse a+B a*R v.lapse a+R W a) := by
    rw [hTime,seedMasterReduced_radial_mul (f := fun q => B q*v.lapse q+W q)
      hK₁ ((hBd.mul hℓd).add hWd)]
    rw [show R (fun q => B q*v.lapse q+W q) a = _ from
      (((seedUpper_sliceR hBd).fun_mul (seedUpper_sliceR hℓd)).fun_add
        (seedUpper_sliceR hWd)).deriv]
  have hKR : R K a = c.gamma/4*r*k*(R D.φ a)^2 := by
    have hd := (P.radialConstraint hχ hz (show a ∈ P.U ×ˢ P.S from ⟨ha.1,ha.2.1⟩) hrp).neg.deriv
    change R K a = -(c.gamma/4*r*D.k a*(R D.φ a)^2) at hd
    rw [hd]
    change -(c.gamma/4*r*D.k a*(R D.φ a)^2) =
      c.gamma/4*r*(-D.k a)*(R D.φ a)^2
    ring
  constructor
  · change 2*r^2*((2*T U a/r - R (T U) a)/(2*k) + T K a*R U a/(2*k^2) -
      (R E a + T K a + E a/k*(k/r-R K a))/(k^2*r)*U a +
        ((if j.type = .odd then 4*angular j else 0)*U a -
          4*(angular j-2)*(T S a+E a/k*(R S a-2*S a/r)))/(8*r^2)) = _
    rw [show R E a + T K a + E a/k*(k/r - R K a) =
      R E a + E a/k*(k/r - R K a) + T K a by ring,hCombined]
    rw [hUT hud,hURT,hUR,hQ,hsR,hsT,hD]
    dsimp only [U,chartShift,B]
    split_ifs <;> field_simp [hk,hr] <;> ring
  · change 2*r^2*((R (v.chartTime D) a-T (v.chartLapse D) a)/(2*k) +
        (R E a+T K a+2*E a/r)/(2*k^2)*v.chartLapse D a -
        c.gamma/2*(T D.φ a+E a/k*R D.φ a)*v.scalar a) = _
    rw [hD,hRT,hLT,hER,hEB,hWr,hKR]
    change _ * ((_ - _)/_ + _ * (k*v.lapse a) - _) = _
    dsimp only [W,B]
    field_simp [hk,hr]
    ring

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
