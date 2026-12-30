import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTimeRaw
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackFluxComponents

/-! The physical time-time residual after subtracting the time-radial row. -/

noncomputable section

open Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular)
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open QG.Scalar.Laboratory

open private seedMasterBackTime_raw from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackTimeRaw
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- In odd parity the angular shift has zero divergence and the scalar,
lapse and clock are absent. The time-time residual is proportional to
the time-radial residual at every rotated pole. -/
theorem backTime_odd (v : SeedMasterAmplitude)
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H : Harmonics) {j : ModeIndex} (O : Space3 ≃ₗᵢ[ℝ] Space3) (hj : j.type = .odd)
    {u r : ℝ} (hq : (u,r) ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt (u,r))
    (hScalar : v.scalar = 0) (hLapse : v.lapse = 0) (hClock : v.clock = 0) :
    let d := P.realize hχ hz
    let T := seedMasterBackResidual d (v.metric P H j) O (facePastArealPole u r)
    r^2 * (T 0 0 - (d.V (u,r) / r) * T 0 1) = 0 := by
  intro d T
  have hk : d.k (u,r) ≠ 0 := (d.chart.2.2.2 _ hq).1.ne'
  have hRatio : d.k (u,r) * (d.V (u,r) / r) / (-d.k (u,r)) = -(d.V (u,r) / r) := by
    rw [div_neg, mul_div_cancel_left₀ _ hk]
  have hT : v.chartTime d = 0 := by
    funext q
    simp [chartTime, hLapse, hClock]
  have hL : v.chartLapse d = 0 := by
    funext q
    simp [chartLapse, hLapse]
  have hRaw := seedMasterBackTime_raw v P hχ hz H j O hq hv
  dsimp only at hRaw
  rw [ite_eq_left hj, hRatio, hT, hL, hScalar] at hRaw
  simpa [angularSliceDeriv, radialSliceDeriv, sub_eq_add_neg, neg_mul] using hRaw

/-- In even parity the time row is the scalar harmonic times the defect
of the temporal momentum equation for `w − Vℓ`. This includes the
monopole and uses no mode-degree lower bound. -/
theorem backTime_even (v : SeedMasterAmplitude)
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (H : Harmonics) {j : ModeIndex} (O : Space3 ≃ₗᵢ[ℝ] Space3) (hj : j.type ≠ .odd)
    {u r : ℝ} (hq : (u,r) ∈ (P.realize hχ hz).patch) (hv : v.SmoothAt (u,r)) :
    let d := P.realize hχ hz
    let q := (u,r)
    let p := facePastArealPole u r
    let T := seedMasterBackResidual d (v.metric P H j) O p
    let a := angular j
    let k := P.fields.k q
    let V := P.fields.V q
    let f := radialSliceDeriv P.fields.φ q
    let g := r * angularSliceDeriv P.fields.φ q
    let D := V/r
    let κ := angularSliceDeriv P.fields.k q / k
    let α := a*k/(2*r)
    let h := c.gamma*r^2*f^2/4
    let W := (a+1)*r*k+(h-3)*V
    let P₀ := 2*g-V*f
    let Q (q' : QuotientPoint) := seedMasterReducedQ P v.shift q' + q'.2^2 * v.lapse q'
    let v₀ (q' : QuotientPoint) := v.clock q' - P.fields.V q' * v.lapse q'
    r^2 * (T 0 0 - D * T 0 1) =
      seedMasterSphereScalar H j O p * (angularSliceDeriv v₀ q +
        a*r^2*angularSliceDeriv v.shift q - (a*r^2*(κ+α)-a/2*W)*v.shift q +
        c.gamma/2*g^2*v.lapse q - a/2*D*(k/r^2)*Q q -
        (κ+α-c.gamma/2*f*g)*v₀ q -
        c.gamma/2*(P₀*r*angularSliceDeriv v.scalar q - V*g*radialSliceDeriv v.scalar q)) := by
  intro d q p T a k V f g D κ α h W P₀ Q v₀
  let K (q' : QuotientPoint) := -P.fields.k q'
  let E (q' : QuotientPoint) := P.fields.k q' * (P.fields.V q' / q'.2)
  let ku := angularSliceDeriv P.fields.k q
  let Vu := angularSliceDeriv P.fields.V q
  let ℓu := angularSliceDeriv v.lapse q
  let wu := angularSliceDeriv v.clock q
  have hPos : 0 < r := (d.chart.2.2.2 _ hq).2.1
  have hr := hPos.ne'
  have hk : k ≠ 0 := (d.chart.2.2.2 _ hq).1.ne'
  have hRawChart : q ∈ P.U ×ˢ P.S := ⟨hq.1,hq.2.1⟩
  have hNear := (P.open_u.prod P.open_s).mem_nhds hRawChart
  have hkd := (P.fields.smooth.1.contDiffAt hNear).differentiableAt (by simp)
  have hVd := (P.fields.smooth.2.1.contDiffAt hNear).differentiableAt (by simp)
  have hUd := hv.2.2.1.differentiableAt (by simp)
  have hLd := hv.2.2.2.1.differentiableAt (by simp)
  have hwd := hv.2.2.2.2.differentiableAt (by simp)
  have hkU := seedUpper_sliceU hkd
  have hVU := seedUpper_sliceU hVd
  have hLU := seedUpper_sliceU hLd
  have hwU := seedUpper_sliceU hwd
  have hkR := P.radialConstraint hχ hz hRawChart hPos
  have hVR := P.fields.radialEinstein q hRawChart hPos
  have hrU := hasDerivAt_const u r
  have hRatio : E q / K q = -D := by
    change k * D / (-k) = -D
    rw [div_neg, mul_div_cancel_left₀ _ hk]
  have hKr : K q = -k := rfl
  have hKU : angularSliceDeriv K q = -ku := hkU.neg.deriv
  have hEU : angularSliceDeriv E q = ku * (V/r) + k * (Vu/r) := by
    have h := (hkU.mul (hVU.div hrU hr)).deriv
    change angularSliceDeriv E q = _ at h
    rw [h]
    change ku * (V/r) + k * ((Vu*r - V*0)/r^2) = _
    field_simp [hr]
    ring
  have hER : radialSliceDeriv E q =
      (c.gamma/4*r*k*f^2)*(V/r) + k*((k*r - V)/r^2) := by
    have hd := (hkR.mul (hVR.div (hasDerivAt_id' r) hr)).deriv
    change radialSliceDeriv E q =
      (c.gamma/4*r*k*f^2)*(V/r) + k*((k*r - V*1)/r^2) at hd
    simpa only [mul_one] using hd
  have hBU : angularSliceDeriv v.chartShift q = -r^2 * angularSliceDeriv v.shift q := by
    have hd := ((seedUpper_sliceU hUd).const_mul (-r^2)).deriv
    exact hd
  have hBR : radialSliceDeriv v.chartShift q =
      -(2*r)*v.shift q + (-r^2)*radialSliceDeriv v.shift q := by
    have hd := (((hasDerivAt_id' r).pow 2).neg.mul (seedUpper_sliceR hUd)).deriv
    change radialSliceDeriv v.chartShift q = _ at hd
    rw [hd]
    norm_num [q]
  have hTU : angularSliceDeriv (v.chartTime d) q =
      (-ku*(V*v.lapse q+v.clock q) - k*(Vu*v.lapse q+V*ℓu+wu))/r := by
    have hd := ((hkU.neg.mul ((hVU.mul hLU).add hwU)).div hrU hr).deriv
    change angularSliceDeriv (v.chartTime d) q = _ at hd
    rw [hd]
    change ((-ku*(V*v.lapse q+v.clock q) + (-k)*(Vu*v.lapse q+V*ℓu+wu))*r -
      ((-k)*(V*v.lapse q+v.clock q))*0)/r^2 = _
    field_simp [hr]
    ring
  have hLU' : angularSliceDeriv (v.chartLapse d) q = -ku*v.lapse q - k*ℓu := by
    have hd := (hkU.neg.mul hLU).deriv
    change angularSliceDeriv (v.chartLapse d) q = _ at hd
    rw [hd]
    change -ku * v.lapse q + (-k) * ℓu = _
    ring
  have hv₀u : angularSliceDeriv v₀ q = wu - (Vu*v.lapse q+V*ℓu) :=
    (hwU.sub (hVU.mul hLU)).deriv
  have hTemporal : Vu - κ*V = c.gamma/2*g*(g-V*f) := P.temporalConstraint hχ hz hRawChart hPos
  have hRaw := seedMasterBackTime_raw v P hχ hz H j O hq hv
  let s := E q / K q
  let y := seedMasterSphereScalar H j O p
  let t := v.chartTime d
  let l := v.chartLapse d
  let B := v.chartShift
  change r^2 * (T 0 0 + s * T 0 1) = y * (
    (-(if j.type = .odd then 0 else a) / 2) *
      (2 * angularSliceDeriv B q + s * radialSliceDeriv B q -
        ((radialSliceDeriv E q + 2 * angularSliceDeriv K q) / K q) * B q) +
    a / 2 * (t q + s * l q) +
    r * (angularSliceDeriv t q + 2 * s * angularSliceDeriv l q) / K q +
    r * (angularSliceDeriv E q * l q - 2 * angularSliceDeriv K q * (t q + 2 * s * l q)) / (K q)^2 +
    r^2 * ((t q + s * l q) / K q) * (c.gamma / 2 * angularSliceDeriv P.fields.φ q * f) -
    r^2 * (c.gamma / 2) * (2 * angularSliceDeriv P.fields.φ q * angularSliceDeriv v.scalar q +
      s * (angularSliceDeriv P.fields.φ q * radialSliceDeriv v.scalar q +
        f * angularSliceDeriv v.scalar q))) at hRaw
  have hs : s = -D := hRatio
  have ht : t q = -k*(V*v.lapse q+v.clock q)/r := rfl
  have hl : l q = -k*v.lapse q := rfl
  have hB : B q = -r^2*v.shift q := rfl
  have hQ : Q q = r^4*radialSliceDeriv v.shift q/k + r^2*v.lapse q := rfl
  rw [ite_eq_right hj, hs, hKU, hEU, hER, hBU, hBR, hTU, hLU', ht, hl, hB, hKr] at hRaw
  rw [hv₀u, hQ]
  change _ = y * _
  dsimp only [D, κ, α, h, W, P₀, g, v₀] at hRaw hTemporal ⊢
  linear_combination (norm := skip) hRaw + (y * v.lapse q) * hTemporal
  dsimp only [ku]
  field_simp [hr, hk]
  ring

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
