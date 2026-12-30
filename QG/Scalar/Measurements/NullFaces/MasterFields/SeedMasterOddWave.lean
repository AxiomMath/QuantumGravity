import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond
import QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

/-! Reduction of the odd characteristic equations to the scalar master equation. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radial_angular_comm
  radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x₀ : Realized c} {e : QG.Canonical.Background x₀}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Odd radial momentum of the marked shift. -/
def seedMasterOddQ (D : Diamond e b z) (U : QuotientPoint → ℝ) (p : QuotientPoint) : ℝ :=
  p.2^4 * radialSliceDeriv U p / D.k p

/-- The undifferentiated combination determined by the odd radial and angular equations. -/
def seedMasterOddDefect (D : Diamond e b z) (a : ℝ) (x U : QuotientPoint → ℝ)
    (p : QuotientPoint) : ℝ :=
  angularSliceDeriv (seedMasterOddQ D U) p -
    (D.V p / p.2) * radialSliceDeriv (seedMasterOddQ D U) p +
    (a - 2) * p.2^2 * (U p + angularSliceDeriv x p)

theorem seedMasterOddQ_contDiffAt (D : Diamond e b z) {U : QuotientPoint → ℝ}
    {p : QuotientPoint} (hp : p ∈ D.patch) (hU : ContDiffAt ℝ 3 U p) :
    ContDiffAt ℝ 2 (seedMasterOddQ D U) p :=
  ((contDiffAt_snd.pow 4).mul (radialSliceDeriv_contDiffAt (m := 2) hU)).div
    ((D.chart.2.2.1 2).2.1.contDiffAt (D.chart.1.mem_nhds hp))
    (D.chart.2.2.2 p hp).1.ne'

private theorem seedMasterOdd_angular_contDiffAt {F : QuotientPoint → ℝ} {p : QuotientPoint}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 1 (angularSliceDeriv F) p := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ F) p := hF.fderiv_right (by norm_num)
  apply (hD.clm_apply (contDiffAt_const (c := ((1,0) : QuotientPoint)))).congr_of_eventuallyEq
  exact (hF.eventually (by simp)).mono fun _ hq => angularSliceDeriv_eq
    (hq.differentiableAt two_ne_zero)

private theorem seedMasterOdd_radial_congr {F G : QuotientPoint → ℝ} {p : QuotientPoint}
    (h : F =ᶠ[𝓝 p] G) : radialSliceDeriv F p = radialSliceDeriv G p :=
  (h.comp_tendsto
    (show Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) from
      (continuous_const.prodMk continuous_id).continuousAt)).deriv_eq

private theorem seedMasterOdd_angular_congr {F G : QuotientPoint → ℝ} {p : QuotientPoint}
    (h : F =ᶠ[𝓝 p] G) : angularSliceDeriv F p = angularSliceDeriv G p :=
  (h.comp_tendsto
    (show Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) from
      (continuous_id.prodMk continuous_const).continuousAt)).deriv_eq

private theorem seedMasterOdd_seedV_contDiffAt
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    ContDiffAt ℝ 1 (P.realize hχ hz).V p :=
  (contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt
    ((P.open_u.prod P.open_s).mem_nhds ⟨hp.1,hp.2.1⟩)

private theorem seedMasterOdd_mixed_Q {Q x : QuotientPoint → ℝ} {p : QuotientPoint} (a : ℝ)
    (hQ : ContDiffAt ℝ 2 Q p) (hx : ContDiffAt ℝ 2 x p)
    (hQ' : radialSliceDeriv Q =ᶠ[𝓝 p] fun q => (a - 2) * q.2^2 * radialSliceDeriv x q) :
    radialSliceDeriv (angularSliceDeriv Q) p =
      (a - 2) * p.2^2 * radialSliceDeriv (angularSliceDeriv x) p := by
  rw [radial_angular_comm hQ, seedMasterOdd_angular_congr hQ', radial_angular_comm hx]
  exact deriv_const_mul_field ((a - 2) * p.2^2)

private theorem seedMasterOdd_defect_jet (D : Diamond e b z) (a : ℝ)
    {x U : QuotientPoint → ℝ} {p : QuotientPoint}
    (hV : ContDiffAt ℝ 1 (fun q => D.V q / q.2) p) (hx : ContDiffAt ℝ 2 x p)
    (hU : ContDiffAt ℝ 1 U p) (hQ : ContDiffAt ℝ 2 (seedMasterOddQ D U) p) :
    let Q := seedMasterOddQ D U
    let D₀ (q : QuotientPoint) := D.V q / q.2
    DifferentiableAt ℝ (seedMasterOddDefect D a x U) p ∧
      radialSliceDeriv (seedMasterOddDefect D a x U) p =
        radialSliceDeriv (angularSliceDeriv Q) p -
          radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Q q) p +
          (a - 2) * (radialSliceDeriv (fun q => q.2^2 * U q) p +
            2*p.2*angularSliceDeriv x p + p.2^2 * radialSliceDeriv (angularSliceDeriv x) p) := by
  intro Q D₀
  have hQu : DifferentiableAt ℝ (angularSliceDeriv Q) p :=
    (seedMasterOdd_angular_contDiffAt hQ).differentiableAt_one
  have hQr : DifferentiableAt ℝ (fun q => D₀ q * radialSliceDeriv Q q) p :=
    hV.differentiableAt_one.mul (radialSliceDeriv_contDiffAt (m := 1) hQ).differentiableAt_one
  have hxu := (seedMasterOdd_angular_contDiffAt hx).differentiableAt_one
  have hSourceU : DifferentiableAt ℝ (fun q => q.2^2 * U q) p :=
    (differentiableAt_snd.pow 2).mul hU.differentiableAt_one
  have hSource : DifferentiableAt ℝ
      (fun q => (a - 2) * (q.2^2 * U q + q.2^2 * angularSliceDeriv x q)) p :=
    (hSourceU.add ((differentiableAt_snd.pow 2).mul hxu)).const_mul (a - 2)
  constructor
  · refine ((hQu.sub hQr).add hSource).congr_of_eventuallyEq (.of_forall fun q => ?_)
    change seedMasterOddDefect D a x U q =
      angularSliceDeriv Q q - D₀ q * radialSliceDeriv Q q +
        (a-2) * (q.2^2 * U q + q.2^2 * angularSliceDeriv x q)
    simp only [seedMasterOddDefect,Q,D₀]
    ring
  · have hScale := ((hasDerivAt_id' p.2).fun_pow 2).fun_mul (seedUpper_sliceR hxu)
    have hDeriv := ((seedUpper_sliceR hQu).fun_sub (seedUpper_sliceR hQr)).fun_add
      (((seedUpper_sliceR hSourceU).fun_add
        hScale).const_mul (a - 2))
    have hEq : (fun s => seedMasterOddDefect D a x U (p.1,s)) =
        fun s => (angularSliceDeriv Q (p.1,s) - D₀ (p.1,s) * radialSliceDeriv Q (p.1,s)) +
          (a - 2) * (s^2 * U (p.1,s) + s^2 * angularSliceDeriv x (p.1,s)) := by
      funext s
      simp only [seedMasterOddDefect,Q,D₀]
      ring
    change deriv (fun s => seedMasterOddDefect D a x U (p.1,s)) p.2 = _
    rw [hEq,hDeriv.deriv]
    ring

/-- The odd defect is differentiable with zero radial derivative on the open seed chart. -/
theorem SeedDiamondRawInputs.seedMasterOddDefect_radial
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) {x U : QuotientPoint → ℝ} :
    let D := P.realize hχ hz
    ContDiffOn ℝ 2 x D.patch → ContDiffOn ℝ 3 U D.patch →
    (∀ q ∈ D.patch, radialSliceDeriv (seedMasterOddQ D U) q =
      (a - 2) * q.2^2 * radialSliceDeriv x q) →
    (∀ q ∈ D.patch, 2*q.2*radialSliceDeriv (angularSliceDeriv (fun s => s.2*x s)) q =
      radialSliceDeriv (fun s => s.2 * D.V s * radialSliceDeriv x s) q -
        radialSliceDeriv (fun s => s.2^2 * U s) q) →
    ∀ p ∈ D.patch,
      DifferentiableAt ℝ (seedMasterOddDefect D a x U) p ∧
        radialSliceDeriv (seedMasterOddDefect D a x U) p = 0 := by
  intro D hx hU hQ' hShape p hp
  let Q := seedMasterOddQ D U
  let D₀ (q : QuotientPoint) := D.V q / q.2
  have hPatch : ∀ᶠ q in 𝓝 p, q ∈ D.patch := D.chart.1.mem_nhds hp
  have hx₂ := (hx p hp).contDiffAt hPatch
  have hU₃ := (hU p hp).contDiffAt hPatch
  have hU₁ : ContDiffAt ℝ 1 U p := hU₃.of_le (by norm_num)
  have hQ : ContDiffAt ℝ 2 Q p := seedMasterOddQ_contDiffAt D hp hU₃
  have hD₀ : ContDiffAt ℝ 1 D₀ p :=
    (seedMasterOdd_seedV_contDiffAt P hχ hz hp).div contDiffAt_snd
      (D.chart.2.2.2 p hp).2.1.ne'
  obtain ⟨hDiff,hDef⟩ := seedMasterOdd_defect_jet D a hD₀ hx₂ hU₁ hQ
  refine ⟨hDiff, ?_⟩
  have hMix := seedMasterOdd_mixed_Q a hQ hx₂ (hPatch.mono fun q hq => hQ' q hq)
  have hFlux : (fun q => D₀ q * radialSliceDeriv Q q) =ᶠ[𝓝 p]
      fun q => (a - 2) * (q.2 * D.V q * radialSliceDeriv x q) := by
    filter_upwards [hPatch] with q hq
    change (D.V q / q.2) * radialSliceDeriv Q q = _
    rw [hQ' q hq]
    field_simp [(D.chart.2.2.2 q hq).2.1.ne']
  have hRX :
      radialSliceDeriv (angularSliceDeriv (fun q => q.2*x q)) p =
        angularSliceDeriv x p + p.2 * radialSliceDeriv (angularSliceDeriv x) p := by
    rw [show angularSliceDeriv (fun q => q.2*x q) =
      (fun q => q.2 * angularSliceDeriv x q) from funext fun q => deriv_const_mul_field q.2]
    have h := ((hasDerivAt_id' p.2).fun_mul
      (seedUpper_sliceR (seedMasterOdd_angular_contDiffAt hx₂).differentiableAt_one)).deriv
    change deriv (fun s => s * angularSliceDeriv x (p.1,s)) p.2 = _
    simpa only [one_mul] using h
  have he := hShape p hp
  rw [hRX] at he
  rw [hDef,hMix,seedMasterOdd_radial_congr hFlux,
    show radialSliceDeriv (fun q => (a-2) * (q.2 * D.V q * radialSliceDeriv x q)) p =
      (a-2) * radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv x q) p from
        deriv_const_mul_field (a-2)]
  linear_combination (a - 2) * he

private theorem seedMasterOdd_wave_rescale
    {Q D₀ : QuotientPoint → ℝ} {p : QuotientPoint} (a k scale : ℝ) (hr : p.2 ≠ 0)
    (hQ : ContDiffAt ℝ 2 Q p) (hD : ContDiffAt ℝ 1 D₀ p)
    (hDr : radialSliceDeriv D₀ p = (k - D₀ p) / p.2)
    (hBalance : 2 * radialSliceDeriv (angularSliceDeriv Q) p -
      2 * angularSliceDeriv Q p / p.2 -
      radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Q q) p +
      2 * D₀ p * radialSliceDeriv Q p / p.2 + (a - 2) * k * Q p / p.2^2 = 0) :
    let Z (q : QuotientPoint) := scale * Q q / q.2
    2 * radialSliceDeriv (angularSliceDeriv Z) p =
      radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Z q) p -
        (a * k - 3 * (k - D₀ p)) * Z p / p.2^2 := by
  intro Z
  have hQ₁ := hQ.differentiableAt two_ne_zero
  have hQr := (radialSliceDeriv_contDiffAt (m := 1) hQ).differentiableAt_one
  have hQu := (seedMasterOdd_angular_contDiffAt hQ).differentiableAt_one
  have hZ : ContDiffAt ℝ 2 Z p := (contDiffAt_const.mul hQ).div contDiffAt_snd hr
  have hZu : angularSliceDeriv Z = fun q => scale * angularSliceDeriv Q q / q.2 := by
    funext q
    change deriv (fun s => scale * Q (s,q.2) / q.2) q.1 = _
    rw [deriv_div_const, deriv_const_mul_field]
    rfl
  have hZr : radialSliceDeriv Z =ᶠ[𝓝 p] fun q =>
      scale * radialSliceDeriv Q q / q.2 - scale * Q q / q.2^2 := by
    have hrNear : ∀ᶠ q in 𝓝 p, q.2 ≠ 0 :=
      continuous_snd.continuousAt.tendsto.eventually (eventually_ne_nhds hr)
    filter_upwards [hQ.eventually (by simp), hrNear] with q hq hrq
    have h := (((seedUpper_sliceR (hq.differentiableAt two_ne_zero)).const_mul scale).div
      (hasDerivAt_id' q.2) hrq).deriv
    change radialSliceDeriv Z q = _ at h
    rw [h]
    field_simp [hrq]
  have hZur : radialSliceDeriv (angularSliceDeriv Z) p =
      scale * radialSliceDeriv (angularSliceDeriv Q) p / p.2 -
        scale * angularSliceDeriv Q p / p.2^2 := by
    rw [hZu]
    have h := (((seedUpper_sliceR hQu).const_mul scale).div (hasDerivAt_id' p.2) hr).deriv
    change radialSliceDeriv (fun q => scale * angularSliceDeriv Q q / q.2) p = _ at h
    rw [h]
    field_simp [hr]
  have hZrr : radialSliceDeriv (radialSliceDeriv Z) p =
      scale * radialSliceDeriv (radialSliceDeriv Q) p / p.2 -
        2 * scale * radialSliceDeriv Q p / p.2^2 + 2 * scale * Q p / p.2^3 := by
    rw [seedMasterOdd_radial_congr hZr]
    have h₁ := ((seedUpper_sliceR hQr).const_mul scale).div (hasDerivAt_id' p.2) hr
    have h₂ := ((seedUpper_sliceR hQ₁).const_mul scale).div
      ((hasDerivAt_id' p.2).fun_pow 2) (pow_ne_zero 2 hr)
    have h := (h₁.fun_sub h₂).deriv
    change radialSliceDeriv (fun q => scale * radialSliceDeriv Q q / q.2 - scale * Q q / q.2^2) p = _ at h
    rw [h]
    norm_num
    field_simp [hr]
    ring
  have hQFlux : radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Q q) p =
      radialSliceDeriv D₀ p * radialSliceDeriv Q p +
        D₀ p * radialSliceDeriv (radialSliceDeriv Q) p :=
    ((seedUpper_sliceR hD.differentiableAt_one).fun_mul (seedUpper_sliceR hQr)).deriv
  have hZFlux : radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Z q) p =
      radialSliceDeriv D₀ p * radialSliceDeriv Z p +
        D₀ p * radialSliceDeriv (radialSliceDeriv Z) p :=
    ((seedUpper_sliceR hD.differentiableAt_one).fun_mul
      (seedUpper_sliceR (radialSliceDeriv_contDiffAt (m := 1) hZ).differentiableAt_one)).deriv
  rw [hQFlux,hDr] at hBalance
  rw [hZur,hZFlux,hDr,hZr.eq_of_nhds,hZrr]
  dsimp only [Z]
  linear_combination (norm := (field_simp [hr]; ring)) (scale / p.2) * hBalance

/-- A vanishing odd defect gives the scalar wave equation at that point,
including any constant rescaling of the master variable. -/
theorem SeedDiamondRawInputs.seedMasterOddWave
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) {x U : QuotientPoint → ℝ} :
    let D := P.realize hχ hz
    ContDiffOn ℝ 2 x D.patch → ContDiffOn ℝ 3 U D.patch →
    (∀ q ∈ D.patch, radialSliceDeriv (seedMasterOddQ D U) q =
      (a - 2) * q.2^2 * radialSliceDeriv x q) →
    (∀ q ∈ D.patch, 2*q.2*radialSliceDeriv (angularSliceDeriv (fun s => s.2*x s)) q =
      radialSliceDeriv (fun s => s.2 * D.V s * radialSliceDeriv x s) q -
        radialSliceDeriv (fun s => s.2^2 * U s) q) →
    ∀ {p : QuotientPoint}, p ∈ D.patch → seedMasterOddDefect D a x U p = 0 →
    ∀ scale : ℝ,
      let D₀ (q : QuotientPoint) := D.V q / q.2
      let Z (q : QuotientPoint) := scale * seedMasterOddQ D U q / q.2
      2 * radialSliceDeriv (angularSliceDeriv Z) p =
        radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Z q) p -
          (a * D.k p - 3 * (D.k p - D₀ p)) * Z p / p.2^2 := by
  intro D hx hU hQ' hShape p hp hZero scale D₀ Z
  let Q := seedMasterOddQ D U
  have hPatch : ∀ᶠ q in 𝓝 p, q ∈ D.patch := D.chart.1.mem_nhds hp
  have hr : p.2 ≠ 0 := (D.chart.2.2.2 p hp).2.1.ne'
  have hk : D.k p ≠ 0 := (D.chart.2.2.2 p hp).1.ne'
  have hx₂ := (hx p hp).contDiffAt hPatch
  have hU₃ := (hU p hp).contDiffAt hPatch
  have hU₁ : ContDiffAt ℝ 1 U p := hU₃.of_le (by norm_num)
  have hQ : ContDiffAt ℝ 2 Q p := seedMasterOddQ_contDiffAt D hp hU₃
  have hV := seedMasterOdd_seedV_contDiffAt P hχ hz hp
  have hD₀ : ContDiffAt ℝ 1 D₀ p := hV.div contDiffAt_snd hr
  have hV' : HasDerivAt (fun s => D.V (p.1,s)) (D.k p) p.2 :=
    (seedUpper_sliceR hV.differentiableAt_one).congr_deriv (D.chart.2.2.2 p hp).2.2.1
  have hDr : radialSliceDeriv D₀ p = (D.k p - D₀ p) / p.2 := by
    have h := (hV'.div (hasDerivAt_id' p.2) hr).deriv
    change radialSliceDeriv D₀ p = _ at h
    rw [h]
    dsimp only [D₀]
    field_simp [hr]
  have hDefZero := (P.seedMasterOddDefect_radial hχ hz a hx hU hQ' hShape p hp).2
  have hDefJet := (seedMasterOdd_defect_jet D a hD₀ hx₂ hU₁ hQ).2
  have hMix := seedMasterOdd_mixed_Q a hQ hx₂ (hPatch.mono fun q hq => hQ' q hq)
  have hShift : radialSliceDeriv (fun q => q.2^2 * U q) p =
      2*p.2*U p + p.2^2*radialSliceDeriv U p := by
    change deriv (fun s => s^2 * U (p.1,s)) p.2 = _
    simpa using (((hasDerivAt_id' p.2).fun_pow 2).fun_mul
      (seedUpper_sliceR hU₁.differentiableAt_one)).deriv
  have hMomentum : (a-2) * p.2^2 * radialSliceDeriv U p = (a-2) * D.k p * Q p / p.2^2 := by
    dsimp only [Q,seedMasterOddQ]
    field_simp [hr,hk]
  have hBalance : 2 * radialSliceDeriv (angularSliceDeriv Q) p -
      2 * angularSliceDeriv Q p / p.2 -
      radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Q q) p +
      2 * D₀ p * radialSliceDeriv Q p / p.2 + (a - 2) * D.k p * Q p / p.2^2 = 0 := by
    rw [hDefJet,hShift] at hDefZero
    change radialSliceDeriv (angularSliceDeriv Q) p -
      radialSliceDeriv (fun q => D₀ q * radialSliceDeriv Q q) p +
      (a-2) * (2*p.2*U p + p.2^2*radialSliceDeriv U p + 2*p.2*angularSliceDeriv x p +
        p.2^2*radialSliceDeriv (angularSliceDeriv x) p) = 0 at hDefZero
    change angularSliceDeriv Q p - D₀ p * radialSliceDeriv Q p +
      (a-2)*p.2^2*(U p + angularSliceDeriv x p) = 0 at hZero
    linear_combination (norm := (field_simp [hr]; ring))
      hDefZero - (2 / p.2) * hZero + hMix - hMomentum
  exact seedMasterOdd_wave_rescale a (D.k p) scale hr hQ hD₀ hDr hBalance

end QG.Scalar.Laboratory
