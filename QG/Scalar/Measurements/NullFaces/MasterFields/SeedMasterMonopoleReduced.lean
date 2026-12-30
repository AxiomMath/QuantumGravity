import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterClock
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRegular
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

/-! The original degree-zero fields and their first-order radial constraints. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi polarGauge)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG monopoleD monopoleK monopoleN monopoleD₁ monopoleMu
  from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReduced_radial_mul seedMasterReduced_radial_radius
  seedMasterReduced_radial_congr seedMasterReduced_radius_wave
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The constraint momentum for the signed scalar monopole. -/
def seedMasterMonopoleMomentum (P : SeedDiamondRawInputs e z τ b)
    (ψ ℓ w : QuotientPoint → ℝ) (q : QuotientPoint) : ℝ :=
  (2 * monopoleG P q - P.fields.V q * radialSliceDeriv P.fields.φ q) * (q.2 * ψ q) -
    (2 / c.gamma) * (w q - P.fields.V q * ℓ q)

/-- The scalar wave and the two radial constraints for degree zero on
the signed Green chart. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterMonopoleReduced
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex), j.degree = 0 →
        let ψ := seedMasterReadScalar D H j v.2
        let w := seedMasterReadClock D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let Z (q : QuotientPoint) := q.2 * ψ q
        let n := seedMasterMonopoleMomentum P ψ ℓ w
        ContDiffAt ℝ 2 Z p ∧ ContDiffAt ℝ 2 n p ∧ ContDiffAt ℝ 2 ℓ p ∧
        2 * radialSliceDeriv (angularSliceDeriv Z) p =
          radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv Z q) p +
          monopoleK P p * Z p + monopoleN P p * n p +
          2 * radialSliceDeriv (monopoleG P) p * ℓ p ∧
        radialSliceDeriv ℓ p = monopoleD₁ P p * (radialSliceDeriv Z p - Z p / p.2) ∧
        radialSliceDeriv n p = 2 * monopoleG P p * radialSliceDeriv Z p := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j hj ψ w ℓ Z n
  let r := p.2
  let V := P.fields.V
  let g := monopoleG P
  let F := radialSliceDeriv P.fields.φ
  let μ := monopoleMu P p
  let d := monopoleD P
  let P₀ (q : QuotientPoint) := 2 * g q - V q * F q
  have hr : 0 < r := (D.chart.2.2.2 p hp).2.1
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hOpen := P.open_u.prod P.open_s
  have hNear := hOpen.mem_nhds hp'
  have hγ := (QG.Geometry.gamma_pos c).ne'
  have hj₀ : angular j = 0 := by simp [angular,hj]
  obtain ⟨_,hψ,_,hℓ,hw,_,_⟩ := P.signedGreen_seedMasterRegular hχ hz hR hA hGauge hp H j
  have hψ₂ : ContDiffAt ℝ 2 ψ p := hψ.of_le (by decide)
  have hℓ₂ : ContDiffAt ℝ 2 ℓ p := hℓ.of_le (by decide)
  have hw₂ : ContDiffAt ℝ 2 w p := hw.of_le (by decide)
  have hZ : ContDiffAt ℝ 2 Z p := contDiffAt_snd.mul hψ₂
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
  have hV₂ : ContDiffAt ℝ 2 V p := (contDiffOn_infty.mp P.fields.smooth.2.1 2).contDiffAt hNear
  have hF₂ : ContDiffAt ℝ 2 F p := (contDiffOn_infty.mp hφr 2).contDiffAt hNear
  have hφu₂ : ContDiffAt ℝ 2 (angularSliceDeriv P.fields.φ) p :=
    (contDiffOn_infty.mp hφu 2).contDiffAt hNear
  have hg₂ : ContDiffAt ℝ 2 g p := contDiffAt_snd.mul hφu₂
  have hP₂ : ContDiffAt ℝ 2 P₀ p :=
    (contDiffAt_const.mul hg₂).sub (hV₂.mul hF₂)
  have hn : ContDiffAt ℝ 2 n p :=
    (hP₂.mul hZ).sub (contDiffAt_const.mul (hw₂.sub (hV₂.mul hℓ₂)))
  have hClock := P.signedGreen_seedMasterClock hχ hz hR hA hGauge hBondi hp H j
  dsimp only at hClock
  simp only [hj₀,add_zero,zero_mul,mul_zero,zero_div,sub_zero] at hClock
  have hw' : radialSliceDeriv w p = P.fields.k p * ℓ p := by
    change 2 * radialSliceDeriv w p = 2 * P.fields.k p * ℓ p at hClock
    linarith
  have hL := P.signedGreen_seedMasterLapse hχ hz hR hA hGauge hBondi hp H j
  change radialSliceDeriv ℓ p = c.gamma / 2 * r * F p * radialSliceDeriv ψ p at hL
  have hZ' : radialSliceDeriv Z p = ψ p + r * radialSliceDeriv ψ p :=
    seedMasterReduced_radial_radius (hψ₂.differentiableAt two_ne_zero)
  have hZr : Z p / r = ψ p := mul_div_cancel_left₀ _ hr.ne'
  have hℓ' : radialSliceDeriv ℓ p = monopoleD₁ P p * (radialSliceDeriv Z p - Z p / r) := by
    rw [hL,hZ',hZr]
    change c.gamma / 2 * r * F p * radialSliceDeriv ψ p =
      c.gamma / 2 * F p * (ψ p + r * radialSliceDeriv ψ p - ψ p)
    ring
  have hg' : 2 * radialSliceDeriv g p = P.fields.k p * F p + V p * μ := by
    change 2 * radialSliceDeriv (fun q => q.2 * angularSliceDeriv P.fields.φ q) p = _
    rw [seedMasterReduced_radial_radius (hφu₂.differentiableAt two_ne_zero)]
    exact P.scalarWave hχ hz hp' hr
  have hV' := P.fields.radialEinstein p hp' hr
  have hF' := seedUpper_sliceR (hF₂.differentiableAt two_ne_zero)
  have hP' : HasDerivAt (fun s => P₀ (p.1,s)) (V p * F p / r) r := by
    have hgR := seedUpper_sliceR (hg₂.differentiableAt two_ne_zero)
    refine ((hgR.const_mul 2).sub (hV'.fun_mul hF')).congr_deriv ?_
    change 2 * radialSliceDeriv g p - (P.fields.k p * F p + V p * radialSliceDeriv F p) = _
    rw [hg']
    change P.fields.k p * F p + V p * (radialSliceDeriv F p + F p / r) -
      (P.fields.k p * F p + V p * radialSliceDeriv F p) = V p * F p / r
    ring
  refine ⟨hZ,hn,hℓ₂,?_,hℓ',?_⟩
  · have hShape := (P.signedGreen_seedMasterShape hχ hz hR hA hGauge hBondi hp H j).1
    simp only [hj₀,zero_mul,sub_zero,add_zero] at hShape
    change 2 * r * radialSliceDeriv (angularSliceDeriv Z) p =
      radialSliceDeriv (fun q => q.2 * V q * radialSliceDeriv ψ q) p +
      radialSliceDeriv (fun q => q.2 * w q * F q) p at hShape
    have hd : DifferentiableAt ℝ d p := by
      change DifferentiableAt ℝ (fun q : QuotientPoint => V q / q.2) p
      simp_rw [div_eq_mul_inv]
      exact (hV₂.differentiableAt two_ne_zero).mul (differentiableAt_snd.inv hr.ne')
    have hProp : (fun q : QuotientPoint => q.2 * V q * radialSliceDeriv ψ q) =ᶠ[𝓝 p]
        fun q => q.2^2 * d q * radialSliceDeriv ψ q := by
      filter_upwards [continuous_snd.continuousAt (isOpen_Ioi.mem_nhds hr)] with q hq
      have hq₀ : 0 < q.2 := hq
      change q.2 * V q * radialSliceDeriv ψ q = q.2^2 * (V q / q.2) * radialSliceDeriv ψ q
      field_simp [hq₀.ne']
    rw [seedMasterReduced_radial_congr hProp] at hShape
    have hPrincipal : radialSliceDeriv (fun q => q.2^2 * d q * radialSliceDeriv ψ q) p / r =
        radialSliceDeriv (fun q => d q * radialSliceDeriv Z q) p - radialSliceDeriv d p * ψ p :=
      seedMasterReduced_radius_wave hd hψ₂ hr.ne'
    have hSource : radialSliceDeriv (fun q => q.2 * w q * F q) p / r =
        μ * w p + F p * radialSliceDeriv w p := by
      have hwd := hw₂.differentiableAt two_ne_zero
      have hRw : DifferentiableAt ℝ (fun q : QuotientPoint => q.2 * w q) p :=
        differentiableAt_snd.mul hwd
      rw [seedMasterReduced_radial_mul hRw (hF₂.differentiableAt two_ne_zero),
        seedMasterReduced_radial_radius hwd]
      change ((w p + r * radialSliceDeriv w p) * F p +
        r * w p * radialSliceDeriv F p) / r =
        (radialSliceDeriv F p + F p / r) * w p + F p * radialSliceDeriv w p
      field_simp [hr.ne']
      ring
    have hField : 2 * radialSliceDeriv (angularSliceDeriv Z) p =
        radialSliceDeriv (fun q => d q * radialSliceDeriv Z q) p -
          radialSliceDeriv d p * ψ p + μ * w p + F p * radialSliceDeriv w p := by
      linear_combination (norm := (field_simp [hr.ne']; ring)) hShape/r + hPrincipal + hSource
    have hw₀ : w p = c.gamma / 2 * (P₀ p * Z p - n p) + V p * ℓ p := by
      change w p = c.gamma / 2 *
        (P₀ p * Z p - (P₀ p * Z p - (2 / c.gamma) * (w p - V p * ℓ p))) + V p * ℓ p
      field_simp [hγ]
      ring
    rw [hField,hw',hw₀,← hZr]
    change _ = radialSliceDeriv (fun q => d q * radialSliceDeriv Z q) p +
      (-radialSliceDeriv d p / r + c.gamma / 2 * P₀ p * μ) * Z p +
      (-(c.gamma / 2) * μ) * n p + 2 * radialSliceDeriv g p * ℓ p
    linear_combination -ℓ p * hg'
  · have hZd := seedUpper_sliceR (hZ.differentiableAt two_ne_zero)
    have hwd := seedUpper_sliceR (hw₂.differentiableAt two_ne_zero)
    have hℓd := seedUpper_sliceR (hℓ₂.differentiableAt two_ne_zero)
    have hd := (hP'.fun_mul hZd).fun_sub
      ((hwd.fun_sub (hV'.fun_mul hℓd)).const_mul (2 / c.gamma))
    have hnd : HasDerivAt (fun s => n (p.1,s)) (2 * g p * radialSliceDeriv Z p) r := by
      refine hd.congr_deriv ?_
      change V p * F p / r * Z p + P₀ p * radialSliceDeriv Z p -
        (2 / c.gamma) * (radialSliceDeriv w p -
          (P.fields.k p * ℓ p + V p * radialSliceDeriv ℓ p)) = _
      rw [hw',hℓ']
      dsimp only [P₀,monopoleD₁]
      field_simp [hγ,hr.ne']
      ring
    exact hnd.deriv

end QG.Scalar.Laboratory
