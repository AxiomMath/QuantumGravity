import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeLapseClock
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBondiWave
import QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein

/-! The even master read on a local Bondi Lie variation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Measurements.Stations
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedMaster_localGaugeSectionR seedMaster_localGaugeSectionU
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeShiftJets
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM seedHighPolarX seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarEntries polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private lowRim_polarA_zero from QG.Scalar.Measurements.NullFaces.Flux.SeedLowRimLocal
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.seedMaster_localGaugeBackgroundJets
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2) :
    let r := p.2
    let f := radialSliceDeriv P.fields.φ p
    let k := P.fields.k
    let V := P.fields.V
    let m (q : QuotientPoint) := k q/q.2^2
    let d (q : QuotientPoint) := V q/q.2
    let ku := fderiv ℝ k p (1,0)
    let kr := c.gamma/4*r*k p*(f)^2
    let g := r*angularSliceDeriv P.fields.φ p
    let Vu := ku/k p*V p+c.gamma/2*g*(g-V p*f)
    fderiv ℝ k p (0,1) = kr ∧
    fderiv ℝ m p (0,1) = kr/r^2-2*k p/r^3 ∧
    fderiv ℝ m p (1,0) = ku/r^2 ∧
    fderiv ℝ d p (0,1) = (k p-d p)/r ∧
    fderiv ℝ d p (1,0) = Vu/r := by
  intro r f k V m d ku kr g Vu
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
    exact hV.fun_mul (hRadius.inv (hr.ne'))
  have hkr : HasDerivAt (fun s => k (p.1,s)) kr r := P.radialConstraint hχ hz hp hr
  have hVr : HasDerivAt (fun s => V (p.1,s)) (k p) r := P.fields.radialEinstein p hp hr
  have hku := seedMaster_localGaugeSectionU hk
  have hVu : HasDerivAt (fun u => V (u,r)) Vu p.1 := by
    apply (seedMaster_localGaugeSectionU hV).congr_deriv
    have ht := P.temporalConstraint hχ hz hp hr
    change angularSliceDeriv V p - angularSliceDeriv k p/k p*V p =
      c.gamma/2*g*(g-V p*f) at ht
    have hkU : angularSliceDeriv k p = ku := hku.deriv
    have hVU : angularSliceDeriv V p = fderiv ℝ V p (1,0) := (seedMaster_localGaugeSectionU hV).deriv
    rw [hkU,hVU] at ht
    change _ = ku/k p*V p+c.gamma/2*g*(g-V p*f)
    linarith only [ht]
  refine ⟨(seedMaster_localGaugeSectionR hk).unique hkr,?_,?_,?_,?_⟩
  · refine ((seedMaster_localGaugeSectionR hm).unique
      (hkr.fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr.ne'))).trans ?_
    dsimp only [id_eq,r]
    field_simp [hr.ne']
    ring
  · exact (seedMaster_localGaugeSectionU hm).unique (hku.div_const (r^2))
  · refine ((seedMaster_localGaugeSectionR hd).unique (hVr.fun_div (hasDerivAt_id' r) hr.ne')).trans ?_
    change (k p*r-V p*1)/r^2 = (k p-V p/r)/r
    have hr₀ : r ≠ 0 := hr.ne'
    field_simp [hr₀]
  · exact (seedMaster_localGaugeSectionU hd).unique (hVu.div_const r)

theorem SeedDiamondRawInputs.seedMaster_localGaugeMomentum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {p : QuotientPoint} {ξ : Four → Four} {v : Source}
    (hNear : seedMasterLocalLie (P.realize hχ hz) v ξ p) (H : Harmonics) (j : ModeIndex) :
    let D := P.realize hχ hz
    let X := P.polarLieCoordinate ξ
    let q : Duo := ![seedPolarLieY H j X p,seedPolarLieAlpha H j X p]
    let F := SeedMasterAmplitude.project D H j v
    seedMasterReducedH c (angular j) F.shear F.scalar p = seedHighPolarB P (angular j) p *ᵥ q ∧
      seedMasterReducedMomentum P (angular j) F.shear F.scalar F.shift F.lapse F.clock p =
        seedHighPolarM P (angular j) p *ᵥ q := by
  intro D X q F
  let r := p.2
  let a := angular j
  let k := P.fields.k p
  let V := P.fields.V p
  let m (q : QuotientPoint) := P.fields.k q/q.2^2
  let d (q : QuotientPoint) := P.fields.V q/q.2
  let α := seedPolarLieAlpha H j X
  let β := seedPolarLieBeta H j X
  let y := seedPolarLieY H j X
  let αu := fderiv ℝ α p (1,0)
  let yu := fderiv ℝ y p (1,0)
  let f := radialSliceDeriv P.fields.φ p
  let g := monopoleG P p
  let ku := fderiv ℝ P.fields.k p (1,0)
  let kr := c.gamma/4*r*k*f^2
  let Vu := ku/k*V+c.gamma/2*g*(g-V*f)
  let β₀ := a*r*y p/2
  let βr := a/2*(y p+r*m p*α p)
  let βu := a*r*yu/2
  have hp : p ∈ D.patch := hNear.self_of_nhds.1
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < r := hp.2.2
  have hk : P.fields.k p ≠ 0 := (P.fields.k_pos p hp').ne'
  have hr₀ : p.2 ≠ 0 := hr.ne'
  have hγ := (QG.Geometry.gamma_pos c).ne'
  have hβ : β p = β₀ := (P.seedMaster_localGaugeProjected hχ hz hNear H j).self_of_nhds.2.2.2
  have hψ : F.scalar p = angularSliceDeriv P.fields.φ p * α p + f * β₀ := by
    have h := P.seedMaster_localGaugeScalar hχ hz hNear H j
    change F.scalar p = angularSliceDeriv P.fields.φ p * α p + f * β p at h
    simpa only [hβ] using h
  have hH : seedMasterReducedH c a F.shear F.scalar p = seedHighPolarB P a p *ᵥ q := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · change polarA c a * (r * F.shear p) = _
      simp [seedHighPolarB,seedHighPolarX,polarColumns,q,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      by_cases hdeg : 2 ≤ j.degree
      · have ha := seedMasterEven_angular_ge hdeg
        have hs : F.shear p = y p := P.seedMaster_localGaugeShear hχ hz hNear H j (by linarith)
        rw [hs]
        ring
      · have hzero : polarA c a = 0 := lowRim_polarA_zero j (Nat.lt_of_not_ge hdeg)
        simp [hzero]
    · change r * F.scalar p = _
      rw [hψ]
      simp [seedHighPolarB,seedHighPolarY,polarColumns,q,monopoleG,Matrix.mulVec,dotProduct,
        Fin.sum_univ_two,β₀,f,r,α,y]
      ring
  refine ⟨hH,?_⟩
  obtain ⟨hkr,hmr,hmu,hdr,hdu⟩ := P.seedMaster_localGaugeBackgroundJets hχ hz hp' hr
  obtain ⟨hβr,hβu,hShift⟩ := P.seedMaster_localGaugeShiftJets hχ hz hNear H j
  obtain ⟨hL,hW⟩ := P.seedMaster_localGaugeLapseClock hχ hz hNear H j
  change fderiv ℝ P.fields.k p (0,1) = kr at hkr
  change fderiv ℝ m p (0,1) = kr/r^2-2*k/r^3 at hmr
  change fderiv ℝ m p (1,0) = ku/r^2 at hmu
  change fderiv ℝ d p (0,1) = (k-d p)/r at hdr
  change fderiv ℝ d p (1,0) = Vu/r at hdu
  change fderiv ℝ β p (0,1) = βr at hβr
  change fderiv ℝ β p (1,0) = βu at hβu
  change F.lapse p = αu + fderiv ℝ β p (0,1) +
    (ku*α p + fderiv ℝ P.fields.k p (0,1)*β p) / k at hL
  change F.clock p = r * (fderiv ℝ d p (1,0)*α p + fderiv ℝ d p (0,1)*β p +
    d p*αu + 2*fderiv ℝ β p (1,0) - d p*fderiv ℝ β p (0,1)) at hW
  rw [hkr,hβr,hβ] at hL
  rw [hdu,hdr,hβr,hβu,hβ] at hW
  have hU (hj : a ≠ 0) : F.shift p = -yu + m p*(d p*α p+β₀) := by
    have h := (P.seedMaster_localGaugeShift hχ hz hNear H j hj).self_of_nhds
    change F.shift p = -yu + m p*(d p*α p+β p) at h
    simpa only [hβ] using h
  have hUr (hj : a ≠ 0) : radialSliceDeriv F.shift p =
      -(ku/r^2*α p+m p*αu)+(kr/r^2-2*k/r^3)*(d p*α p+β₀)+m p*((k-d p)/r*α p+βr) := by
    have h := (hShift hj).deriv
    change radialSliceDeriv F.shift p =
      -(fderiv ℝ m p (1,0)*α p+m p*αu) + fderiv ℝ m p (0,1)*(d p*α p+β p) +
        m p*(fderiv ℝ d p (0,1)*α p+βr) at h
    simpa only [hmu,hmr,hdr,hβ] using h
  unfold seedMasterReducedMomentum seedMasterReducedQ
  rw [hH,hL,hW]
  by_cases ha : a = 0
  · have hj : angular j = 0 := ha
    apply funext
    rw [Fin.forall_fin_two]
    simp only [ha]
    constructor <;>
      norm_num [seedHighPolarM,seedHighPolarB,seedHighPolarX,seedHighPolarY,seedHighPolarW,
        polarEntries,polarColumns,Matrix.mulVec,dotProduct,Fin.sum_univ_two,q,seedMasterReducedP₀,
        g,monopoleG,β₀,βr,βu,ha,hj,r,k,V,d,f,Vu,a,α,y] <;>
      field_simp [hk,hr₀,hγ] ; ring
  · rw [hU ha,hUr ha]
    apply funext
    rw [Fin.forall_fin_two]
    constructor <;>
      norm_num [seedHighPolarM,seedHighPolarB,seedHighPolarX,seedHighPolarY,seedHighPolarW,
        polarEntries,polarColumns,Matrix.mulVec,dotProduct,Fin.sum_univ_two,q,seedMasterReducedP₀,
        g,monopoleG,β₀,βr,βu,r,k,V,d,m,f,Vu,kr,a,α,y] <;>
      field_simp [hk,hr₀,hγ] <;> ring

end QG.Scalar.Laboratory
