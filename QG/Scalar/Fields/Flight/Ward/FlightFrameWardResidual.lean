import QG.Scalar.Fields.Flight.Ward.FlightFrameWardForcing
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRadial
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardMixed
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardTrace
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardShift
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardShape
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardClock
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardLieJets

/-! Values and derivatives of the forced Bondi displacement.
The residual column depends only on the two free coordinates
and their time derivatives at the given sphere. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open QG.Canonical.Null (tangentMix tangentBlock)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedPolarLie_coefficientsContDiff
  from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets

theorem flight_frame_ward_residual
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {h : Source} (V : SeedMasterMove P hχ hz h) (H : Harmonics) (j : ModeIndex)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    let D := P.realize hχ hz
    let X := P.polarLieCoordinate V.ξ
    let α := seedPolarLieAlpha H j X
    let y := seedPolarLieY H j X
    let αu := fderiv ℝ α p (1,0)
    let yu := fderiv ℝ y p (1,0)
    let L : Source := (ScalarModel.Null.lie D.g V.ξ, fun q => fderiv ℝ D.field q (V.ξ q))
    let Y := SeedMasterAmplitude.project D H j L
    let A := flightFrameWardRadial D H j h.1
    let B := flightFrameWardMixed D H j h.1
    let T := flightFrameWardTrace D H j h.1
    let a := angular j
    let r := p.2
    let k := P.fields.k
    let m := fun q : QuotientPoint => k q/q.2^2
    let d := fun q : QuotientPoint => P.fields.V q/q.2
    let β₀ := a*r*y p/2
    let βr := a/2*(y p+r*m p*α p)
    let βu := a*r*yu/2
    let U := -yu + m p*(d p*α p+β₀)
    let Ur := -(fderiv ℝ m p (1,0)*α p+m p*αu) +
      fderiv ℝ m p (0,1)*(d p*α p+β₀) + m p*(fderiv ℝ d p (0,1)*α p+βr)
    let ℓ := αu+βr+(fderiv ℝ k p (1,0)*α p+fderiv ℝ k p (0,1)*β₀)/k p
    let w := r*(fderiv ℝ d p (1,0)*α p+fderiv ℝ d p (0,1)*β₀ +
      d p*αu+2*βu-d p*βr)
    let t := fderiv ℝ T p (0,1) + a*r*B p/2
    Y.scalar p = angularSliceDeriv P.fields.φ p * α p +
      radialSliceDeriv P.fields.φ p * β₀ - radialSliceDeriv P.fields.φ p * T p ∧
    (2 < a → Y.shear p = y p) ∧
    Y.lapse p = ℓ - (t + fderiv ℝ k p (0,1)*T p/k p + d p*A p) ∧
    Y.clock p = w - r*(fderiv ℝ d p (0,1)*T p + 2*fderiv ℝ T p (1,0) -
      d p*t - (d p)^2*A p) ∧
    (a ≠ 0 → Y.shift p = U - m p*T p ∧
      radialSliceDeriv Y.shift p = Ur - (-fderiv ℝ B p (1,0) +
        fderiv ℝ m p (0,1)*T p + m p*(d p*A p+t))) := by
  intro D X α y αu yu L Y A B T a r k m d β₀ βr βu U Ur ℓ w t
  let β := seedPolarLieBeta H j X
  have hξ (q : QuotientPoint) (hq : q ∈ D.patch) (n : Angle) :
      ContDiffAt ℝ 2 V.ξ (radialMap D.q q n.val) :=
    V.gauge.1 q hq n.val (mem_sphere_zero_iff_norm.mp n.property) 2
  have hX (n : Angle) := P.polarLieCoordinate_smooth_cut hχ hz hp 2 (hξ p hp) n
  obtain ⟨hα,hβ,hy⟩ := seedPolarLie_coefficientsContDiff H j hX
  have hDomain := (P.open_u.prod P.open_s).mem_nhds (show p ∈ P.U ×ˢ P.S from ⟨hp.1,hp.2.1⟩)
  have hk := ((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hDomain).differentiableAt_one
  have hV := ((contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt hDomain).differentiableAt_one
  have hRadius : DifferentiableAt ℝ (fun q : QuotientPoint => q.2) p := differentiableAt_snd
  have hr : p.2 ≠ 0 := (show 0 < p.2 from hp.2.2).ne'
  have hm : DifferentiableAt ℝ m p := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.k q/q.2^2) p
    simp_rw [div_eq_mul_inv]
    exact hk.fun_mul ((hRadius.fun_pow 2).inv (pow_ne_zero 2 hr))
  have hd : DifferentiableAt ℝ d p := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p
    simp_rw [div_eq_mul_inv]
    exact hV.fun_mul (hRadius.inv hr)
  have hForce := flight_frame_ward_forcing P hχ hz V H j
  have hαr : fderiv ℝ α p (0,1) = -A p :=
    (flight_frame_ward_radial P hχ hz hp (hξ p hp) H j).symm.trans (hForce p hp).1
  have ht : ∀ᶠ q in 𝓝 p, β q = a*q.2*y q/2 - T q := by
    filter_upwards [D.chart.1.mem_nhds hp] with q hq
    have he : β q - a*q.2*y q/2 = -T q :=
      (flight_frame_ward_trace P hχ hz hq (hξ q hq) H j).symm.trans (hForce q hq).2.2
    exact sub_eq_iff_eq_add'.mp he |>.trans (sub_eq_add_neg _ _).symm
  have hb (ha : a ≠ 0) : ∀ᶠ q in 𝓝 p, fderiv ℝ y q (0,1) = m q * α q - B q := by
    filter_upwards [D.chart.1.mem_nhds hp] with q hq
    have he : fderiv ℝ y q (0,1) - m q * α q = -B q :=
      (flight_frame_ward_mixed P hχ hz hq (hξ q hq) H j ha).symm.trans (hForce q hq).2.1
    exact sub_eq_iff_eq_add'.mp he |>.trans (sub_eq_add_neg _ _).symm
  have hu (ha : a ≠ 0) : ∀ᶠ q in 𝓝 p, Y.shift q =
      -fderiv ℝ y q (1,0) + m q * (d q * α q + β q) := by
    filter_upwards [D.chart.1.mem_nhds hp] with q hq
    exact flight_frame_ward_shift P hχ hz hq (hξ q hq) H j ha
  obtain ⟨hβr,hβu,hUr⟩ := flight_frame_ward_lie_jets («λ₀» := a) (α := α) (β := β)
    (y := y) (T := T) (B := B) (U := Y.shift) hα hβ hy hm hd hαr ht hb hu
  change fderiv ℝ β p (0,1) = βr - t at hβr
  change fderiv ℝ β p (1,0) = βu - fderiv ℝ T p (1,0) at hβu
  have hβp : β p = β₀ - T p := ht.self_of_nhds
  obtain ⟨hS,hShear⟩ := flight_frame_ward_shape P hχ hz hp (hξ p hp) H j
  obtain ⟨hL,hW⟩ := flight_frame_ward_clock P hχ hz hp (hξ p hp) H j
  change Y.scalar p = angularSliceDeriv P.fields.φ p * α p +
    radialSliceDeriv P.fields.φ p * β p at hS
  change Y.lapse p = αu + fderiv ℝ β p (0,1) +
    (fderiv ℝ k p (1,0)*α p + fderiv ℝ k p (0,1)*β p)/k p + d p*fderiv ℝ α p (0,1) at hL
  change Y.clock p = r*(fderiv ℝ d p (1,0)*α p+fderiv ℝ d p (0,1)*β p +
    d p*αu + 2*fderiv ℝ β p (1,0) - d p*fderiv ℝ β p (0,1) -
    (d p)^2*fderiv ℝ α p (0,1)) at hW
  refine ⟨?_,hShear,?_,?_,fun ha => ⟨?_,(hUr ha).deriv⟩⟩
  · rw [hS,hβp]
    ring
  · rw [hL,hβr,hβp,hαr]
    dsimp only [ℓ]
    ring
  · rw [hW,hβp,hβu,hβr,hαr]
    dsimp only [w]
    ring
  · rw [(hu ha).self_of_nhds,hβp]
    dsimp only [U,yu]
    ring

end QG.Scalar.Fields
