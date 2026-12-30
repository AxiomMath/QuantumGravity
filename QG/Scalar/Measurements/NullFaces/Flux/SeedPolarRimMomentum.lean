import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieMomentum
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimLapseClock
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein

/-! The normalized momentum of the original moved pair at the marked rim. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Duo Harmonics ModeIndex angular movePoints)
open QG.Canonical.Null (Bondi completeIn polarGauge polarB polarM rawEven φr φu)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedPolarLie_sectionR seedPolarLie_sectionU from
  QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimShiftJets
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.rimBackgroundJets
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    let r := D.rim
    let p : QuotientPoint := (0,r)
    let k := P.fields.k
    let V := P.fields.V
    let m (q : QuotientPoint) := k q/q.2^2
    let d (q : QuotientPoint) := V q/q.2
    let ku := fderiv ℝ k p (1,0)
    let kr := c.gamma/4*r*k p*(φr D r)^2
    let g := r*φu D r
    let Vu := ku/k p*V p+c.gamma/2*g*(g-V p*φr D r)
    fderiv ℝ k p (0,1) = kr ∧
    fderiv ℝ m p (0,1) = kr/r^2-2*k p/r^3 ∧
    fderiv ℝ m p (1,0) = ku/r^2 ∧
    fderiv ℝ d p (0,1) = (k p-d p)/r ∧
    fderiv ℝ d p (1,0) = Vu/r := by
  intro D r p k V m d ku kr g Vu
  have hr : 0 < r := P.rim_pos
  have hp : p ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc ⟨hr.le,le_rfl⟩⟩
  have hNear := (P.open_u.prod P.open_s).mem_nhds hp
  have hk : DifferentiableAt ℝ k p :=
    ((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hNear).differentiableAt_one
  have hV : DifferentiableAt ℝ V p :=
    ((contDiffOn_infty.mp P.fields.smooth.2.1 1).contDiffAt hNear).differentiableAt_one
  have hRadius : DifferentiableAt ℝ (fun q : QuotientPoint => q.2) p := differentiableAt_snd
  have hm : DifferentiableAt ℝ m p := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => k q/q.2^2) p
    simp_rw [div_eq_mul_inv]
    exact hk.fun_mul ((hRadius.fun_pow 2).inv (pow_ne_zero 2 hr.ne'))
  have hd : DifferentiableAt ℝ d p := by
    change DifferentiableAt ℝ (fun q : QuotientPoint => V q/q.2) p
    simp_rw [div_eq_mul_inv]
    exact hV.fun_mul (hRadius.inv (show p.2 ≠ 0 from hr.ne'))
  have hkr : HasDerivAt (fun s => k (0,s)) kr r := P.radialConstraint hχ hz hp hr
  have hVr : HasDerivAt (fun s => V (0,s)) (k p) r := P.fields.radialEinstein p hp hr
  have hku := seedPolarLie_sectionU hk
  have hVu : HasDerivAt (fun u => V (u,r)) Vu 0 := by
    apply (seedPolarLie_sectionU hV).congr_deriv
    have ht := P.temporalConstraint hχ hz hp hr
    change angularSliceDeriv V p - angularSliceDeriv k p/k p*V p =
      c.gamma/2*g*(g-V p*φr D r) at ht
    have hkU : angularSliceDeriv k p = ku := hku.deriv
    have hVU : angularSliceDeriv V p = fderiv ℝ V p (1,0) := (seedPolarLie_sectionU hV).deriv
    rw [hkU,hVU] at ht
    change _ = ku/k p*V p+c.gamma/2*g*(g-V p*φr D r)
    linarith only [ht]
  refine ⟨(seedPolarLie_sectionR hk).unique hkr,?_,?_,?_,?_⟩
  · refine ((seedPolarLie_sectionR hm).unique
      (hkr.fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr.ne'))).trans ?_
    dsimp only [id_eq, p]
    field_simp [hr.ne']
    ring
  · exact (seedPolarLie_sectionU hm).unique (hku.div_const (r^2))
  · refine ((seedPolarLie_sectionR hd).unique (hVr.fun_div (hasDerivAt_id' r) hr.ne')).trans ?_
    change (k p*r-V p*1)/r^2 = (k p-V p/r)/r
    field_simp [hr.ne']
  · exact (seedPolarLie_sectionU hd).unique (hVu.div_const r)

/-- The raw even data and local momentum have the same explicit
residual orbit coefficients of the Bondi displacement. -/
theorem SeedDiamondRawInputs.signedGreen_rimOrbit_explicit
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
      let p : QuotientPoint := (0,D.rim)
      let X := P.polarLieCoordinate ξ
      let q : Duo := ![seedPolarLieY H j X p,seedPolarLieAlpha H j X p]
      rawEven D H v j D.rim = (polarB D (angular j) D.rim).mulVec q ∧
        seedProjectedMomentum D H j v D.rim = (polarM D (angular j) D.rim).mulVec q := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj
  let r := D.rim
  let p : QuotientPoint := (0,r)
  let X := P.polarLieCoordinate ξ
  let α := seedPolarLieAlpha H j X
  let β := seedPolarLieBeta H j X
  let y := seedPolarLieY H j X
  let a := angular j
  let k := P.fields.k p
  let V := P.fields.V p
  let d := V/r
  let m := k/r^2
  let ku := fderiv ℝ P.fields.k p (1,0)
  let kr := c.gamma/4*r*k*(φr D r)^2
  let g := r*φu D r
  let Vu := ku/k*V+c.gamma/2*g*(g-V*φr D r)
  let αu := fderiv ℝ α p (1,0)
  let yu := fderiv ℝ y p (1,0)
  let β₀ := a*r*y p/2
  let βr := a/2*(y p+r*m*α p)
  let βu := a*r*yu/2
  have hr : 0 < r := P.rim_pos
  have hp : p ∈ P.U ×ˢ P.S := ⟨P.zero_u,P.arc ⟨hr.le,le_rfl⟩⟩
  have hk : D.k p ≠ 0 := (P.fields.k_pos p hp).ne'
  have hRaw := P.signedGreen_rimRaw hχ hz hJ hR hA hGauge hBondi H j hj
  refine ⟨hRaw,?_⟩
  have hβ : β p = β₀ :=
    (P.signedGreen_rimProjectedGauge hχ hz hJ hR hA hGauge hBondi H j hj).self_of_nhds.2.2.2
  have hU : seedProjectedShift D H j v.1 r = -yu+m*(d*α p+β₀) := by
    have h := (P.signedGreen_rimShift hχ hz hJ hR hA hGauge H j hj).self_of_nhds
    change _ = -yu+m*(d*α p+β p) at h
    rwa [hβ] at h
  obtain ⟨hkr,hmr,hmu,hdr,hdu⟩ := P.rimBackgroundJets hχ hz
  obtain ⟨hβr,hβu,hUr⟩ := P.signedGreen_rimShiftJets hχ hz hJ hR hA hGauge hBondi H j hj
  obtain ⟨hL,hClock⟩ := P.signedGreen_rimLapseClock hχ hz hJ hR hA hGauge hBondi H j
  change fderiv ℝ β p (0,1) = βr at hβr
  change fderiv ℝ β p (1,0) = βu at hβu
  change seedProjectedLapse D H j v.1 r =
    αu+fderiv ℝ β p (0,1)+(ku*α p+fderiv ℝ P.fields.k p (0,1)*β p)/k at hL
  change seedProjectedClock D H j v.1 r = r *
    (fderiv ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p (1,0)*α p +
      fderiv ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p (0,1)*β p +
      d*αu+2*fderiv ℝ β p (1,0)-d*fderiv ℝ β p (0,1)) at hClock
  have hU' := hUr.deriv
  change deriv (seedProjectedShift D H j v.1) r =
    -(fderiv ℝ (fun q : QuotientPoint => P.fields.k q/q.2^2) p (1,0)*α p+m*αu) +
      fderiv ℝ (fun q : QuotientPoint => P.fields.k q/q.2^2) p (0,1)*(d*α p+β p) +
      m*(fderiv ℝ (fun q : QuotientPoint => P.fields.V q/q.2) p (0,1)*α p+βr) at hU'
  rw [hβr,hkr,hβ] at hL
  rw [hβr,hβu,hdu,hdr,hβ] at hClock
  rw [hmu,hmr,hdr,hβ] at hU'
  dsimp only [seedProjectedMomentum]
  rw [hRaw,hU,hU',hL,hClock]
  rw [mul_assoc (2 : ℝ) D.rim (φu D D.rim)]
  exact seedPolarLie_momentum D (a := a) (r := r) hr hk (y p) (α p) yu αu ku

/-- The signed zero germ forces both raw even data and local momentum to
lie in the residual orbit of the very same Bondi displacement. -/
theorem SeedDiamondRawInputs.signedGreen_rimOrbit
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ (H : Harmonics) (j : ModeIndex), 2 < angular j →
      ∃ q : Duo, rawEven D H v j D.rim = (polarB D (angular j) D.rim).mulVec q ∧
        seedProjectedMomentum D H j v D.rim = (polarM D (angular j) D.rim).mulVec q := by
  intro D J R A hJ hR hA ξ v hGauge hBondi H j hj
  exact ⟨_,P.signedGreen_rimOrbit_explicit hχ hz hJ hR hA hGauge hBondi H j hj⟩

end QG.Scalar.Laboratory
