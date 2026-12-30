import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarReadProjection
import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxRimHighWeight
import QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimShiftJets
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum

/-! Harmonic coefficients of the two scalar Komar rim reads. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular movePoints readScalar)
open QG.Canonical.Null (Bondi completeIn polarGauge φr φu)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private SeedDiamondRawInputs.rimBackgroundJets
  from QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum

set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- For the signed Green move the two Komar coefficient projections are
the same rim weight times the opposite displacement component, with the
sign fixed by the clock and radial slots. -/
theorem SeedDiamondRawInputs.signedGreen_komarRead
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      let X := P.polarLieCoordinate ξ
      let a : QuotientPoint := (0,D.rim)
      (∀ n : Angle, ContinuousAt (seedFluxKomarReadA D v) n.val ∧
        ContinuousAt (seedFluxKomarReadB D v X) n.val) ∧
      ∀ (H : Harmonics) (j : ModeIndex),
        readScalar H j (seedFluxKomarReadA D v) =
          -(c.gamma*seedFluxRimWeight D (angular j))*seedPolarLieBeta H j X a ∧
        readScalar H j (seedFluxKomarReadB D v X) =
          (c.gamma*seedFluxRimWeight D (angular j))*seedPolarLieAlpha H j X a := by
  intro D J R A hJ hR hA ξ v hGauge hBondi X p
  obtain ⟨hCont,hReads⟩ := P.signedGreen_komarRead_projections hχ hz hJ hR hA hGauge
  refine ⟨hCont,?_⟩
  intro H j
  let r := D.rim
  let a := angular j
  let α := seedPolarLieAlpha H j X
  let β := seedPolarLieBeta H j X
  let y := seedPolarLieY H j X
  let k := D.k p
  let V := D.V p
  let m (q : QuotientPoint) := D.k q/q.2^2
  let d (q : QuotientPoint) := D.V q/q.2
  let yu := fderiv ℝ y p (1,0)
  let βr := a/2*(y p+r*m p*α p)
  let βu := a*r*yu/2
  let S := seedProjectedShift D H j v.1 r
  have hGaugeRim := P.signedGreen_lowRimProjectedGauge hχ hz hJ hR hA hGauge hBondi H j
  have hr : r ≠ 0 := P.rim_pos.ne'
  have hk : k ≠ 0 := (D.chart.2.2.2 p hGaugeRim.self_of_nhds.1).1.ne'
  have hγ := (QG.Geometry.gamma_pos c).ne'
  have hβ : β p = a*r*y p/2 := hGaugeRim.self_of_nhds.2.2.2
  have hβjets : fderiv ℝ β p (0,1) = βr ∧ fderiv ℝ β p (1,0) = βu := by
    by_cases ha : a = 0
    · have hZero : β =ᶠ[𝓝 p] (0 : QuotientPoint → ℝ) :=
        hGaugeRim.mono fun q hq => by
          have h := (show β q = a*q.2*y q/2 from hq.2.2.2)
          simpa only [ha,zero_mul,zero_div,Pi.zero_apply] using h
      rw [hZero.fderiv_eq]
      simp [βr,βu,ha]
    · have hJets := P.signedGreen_lowRimShiftJets hχ hz hJ hR hA hGauge hBondi H j ha
      exact ⟨hJets.1,hJets.2.1⟩
  obtain ⟨hβr,hβu⟩ := hβjets
  have hShift : a*S = a*(-yu+m p*(d p*α p+β p)) := by
    by_cases ha : a = 0
    · simp [ha]
    · have hS : S = -yu+m p*(d p*α p+β p) :=
        (P.signedGreen_lowRimShift hχ hz hJ hR hA hGauge H j ha).self_of_nhds
      rw [hS]
  let ku := fderiv ℝ P.fields.k p (1,0)
  let kr := c.gamma/4*r*k*(φr D r)^2
  let Vu := ku/k*V+c.gamma/2*(r*φu D r)*(r*φu D r-V*φr D r)
  let Ψ := φu D r*α p + φr D r*β p
  obtain ⟨hL,hw⟩ := P.signedGreen_rimLapseClock hχ hz hJ hR hA hGauge hBondi H j
  obtain ⟨hkr,hmr,hmu,hdr,hdu⟩ := SeedDiamondRawInputs.rimBackgroundJets P hχ hz
  obtain ⟨hA,hB⟩ := hReads H j
  change fderiv ℝ P.fields.k p (0,1) = kr at hkr
  change fderiv ℝ m p (0,1) = kr/r^2-2*k/r^3 at hmr
  change fderiv ℝ m p (1,0) = ku/r^2 at hmu
  change fderiv ℝ d p (0,1) = (k-d p)/r at hdr
  change fderiv ℝ d p (1,0) = Vu/r at hdu
  change seedProjectedLapse D H j v.1 r =
    fderiv ℝ α p (1,0) + fderiv ℝ β p (0,1) +
      (ku*α p + fderiv ℝ P.fields.k p (0,1)*β p)/k at hL
  change seedProjectedClock D H j v.1 r =
    r*(fderiv ℝ d p (1,0)*α p + fderiv ℝ d p (0,1)*β p +
      d p*fderiv ℝ α p (1,0) + 2*fderiv ℝ β p (1,0) - d p*fderiv ℝ β p (0,1)) at hw
  change readScalar H j (seedFluxKomarReadA D v) =
    2*V*seedProjectedLapse D H j v.1 r - 2*seedProjectedClock D H j v.1 r +
      c.gamma*r^2*(φu D r-d p*φr D r)*Ψ - 2*r^2*a*S at hA
  change readScalar H j (seedFluxKomarReadB D v X) =
    2*r*seedProjectedLapse D H j v.1 r - c.gamma*r^2*φr D r*Ψ +
      2*(r^4/k*(fderiv ℝ m p (0,1)*(d p*α p+β p) +
        m p*(fderiv ℝ d p (0,1)*α p+fderiv ℝ β p (0,1)) -
        fderiv ℝ m p (1,0)*α p - m p*fderiv ℝ α p (1,0)))/r at hB
  have hm : m p = k/r^2 := rfl
  have hd : d p = V/r := rfl
  have hWeight : seedFluxRimWeight D a =
    2/c.gamma*((a+1)*k-3*V/r) + V*r*(φr D r)^2/2-r^2*φr D r*φu D r := rfl
  rw [hkr,hβr] at hL
  rw [hdu,hdr,hβu,hβr] at hw
  change readScalar H j (seedFluxKomarReadA D v) = -(c.gamma*seedFluxRimWeight D a)*β p ∧
    readScalar H j (seedFluxKomarReadB D v X) = c.gamma*seedFluxRimWeight D a*α p
  constructor
  · rw [hA,mul_assoc (2*r^2) a S,hShift,hL,hw,hWeight]
    simp only [Ψ,βr,βu,kr,Vu,hm,hd,hβ]
    field_simp [hr,hk,hγ]
    ring
  · rw [hB,hL,hmr,hmu,hdr,hβr,hWeight]
    simp only [Ψ,βr,kr,hm,hd,hβ]
    field_simp [hr,hk,hγ]
    ring

end QG.Scalar.Laboratory
