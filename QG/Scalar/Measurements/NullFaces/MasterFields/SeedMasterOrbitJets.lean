import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

/-! Mixed and radial jets of the literal orbit on the signed seed patch. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt radial_angular_comm
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarJ
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedMaster_block_contDiffAt from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCoefficients
open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
open private seedMaster_orbit_radial seedMaster_orbitSliceR seedMaster_orbitSliceU seedMaster_orbit_invertible_near
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMaster_orbit_connection_contDiffAt
    (E : SeedDiamondRawInputs e z τ b) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) :
    ContDiffAt ℝ 1 (seedHighPolarJ E) p := by
  have hK := (E.fields.smooth.1.contDiffAt ((E.open_u.prod E.open_s).mem_nhds hp)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hRatio : ContDiffAt ℝ 1 (fun q : QuotientPoint => E.fields.k q/q.2^2) p :=
    hK.div (contDiffAt_snd.pow 2) (pow_ne_zero _ hr.ne')
  apply seedMaster_block_contDiffAt
  intro i j
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const
  · exact hRatio
  · exact contDiffAt_const
  · exact contDiffAt_const

/-- At each cut of the signed patch, the original momentum equation fixes
the radial orbit law and its time derivative. The two differentiated
reads of the original field use the same principal and gauge columns. -/
theorem SeedDiamondRawInputs.seedMaster_orbitJets
    (E : SeedDiamondRawInputs e z τ b) {χ : Test} {θ : Param}
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 2 ≤ a)
    (H n : QuotientPoint → Duo)
    (hH : ContDiffOn ℝ 2 H (E.realize hχ hz).patch)
    (hn : ContDiffOn ℝ 2 n (E.realize hχ hz).patch)
    (hMom : ∀ q ∈ (E.realize hχ hz).patch,
      radialSliceDeriv n q+(seedHighPolarJ E q)ᵀ *ᵥ n q =
        (2 : ℝ) • ((seedHighPolarB E a q)ᵀ *ᵥ radialSliceDeriv H q))
    {p : QuotientPoint} (hp : p ∈ (E.realize hχ hz).patch)
    (hM : IsUnit (seedHighPolarM E a p).det) :
    let t := seedMasterOrbit E a n
    let T := seedMasterTransform E a H n
    let J := seedHighPolarJ E
    let B₁ := seedHighPolarB₁ E a
    let P := seedMasterP E a
    let O := seedMasterO E a
    let Tr := radialSliceDeriv T p
    let Tru := radialSliceDeriv (angularSliceDeriv T) p
    let Trr := radialSliceDeriv (radialSliceDeriv T) p
    let tu := angularSliceDeriv t p
    let tr := radialSliceDeriv t p
    ContDiffAt ℝ 2 t p ∧ ContDiffAt ℝ 2 T p ∧
    n p = seedHighPolarM E a p *ᵥ t p ∧
    tr = J p *ᵥ t p+P p *ᵥ Tr ∧
    radialSliceDeriv H p = O p *ᵥ Tr+B₁ p *ᵥ t p ∧
    radialSliceDeriv (angularSliceDeriv H) p =
      angularSliceDeriv O p *ᵥ Tr+O p *ᵥ Tru+angularSliceDeriv B₁ p *ᵥ t p+B₁ p *ᵥ tu ∧
    radialSliceDeriv (radialSliceDeriv H) p =
      radialSliceDeriv O p *ᵥ Tr+O p *ᵥ Trr+radialSliceDeriv B₁ p *ᵥ t p+B₁ p *ᵥ tr ∧
    radialSliceDeriv (angularSliceDeriv t) p =
      angularSliceDeriv J p *ᵥ t p+J p *ᵥ tu+angularSliceDeriv P p *ᵥ Tr+P p *ᵥ Tru := by
  rcases p with ⟨u,r⟩
  let p : QuotientPoint := (u,r)
  intro t T J B₁ P O Tr Tru Trr tu tr
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.2 := hp.2.2
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ (E.realize hχ hz).patch :=
    (E.realize hχ hz).chart.1.mem_nhds hp
  have hAt (q : QuotientPoint) (hq : q ∈ (E.realize hχ hz).patch)
      (hMq : IsUnit (seedHighPolarM E a q).det) :=
    seedMaster_orbit_radial E hχ hz ha H n hH hn hMom hq hMq
  obtain ⟨htC,hTC,hnVal,htr,hHr⟩ := hAt p hp hM
  have hMc := (E.seedMaster_momentumColumns_contDiffAt a hp' 1).1.continuousAt
  have hMNear := seedMaster_orbit_invertible_near hMc hM
  have hPathU : Tendsto (fun s : ℝ => (s,r)) (𝓝 u) (𝓝 p) :=
    continuousAt_id.prodMk continuousAt_const
  have hPathR : Tendsto (fun s : ℝ => (u,s)) (𝓝 r) (𝓝 p) :=
    continuousAt_const.prodMk continuousAt_id
  have htC' : ContDiffAt ℝ 2 t p := htC
  have hTC' : ContDiffAt ℝ 2 T p := hTC
  have htD := htC'.differentiableAt two_ne_zero
  have hTrD := (radialSliceDeriv_contDiffAt (m := 1) hTC').differentiableAt_one
  obtain ⟨_,hPC,hOC⟩ := E.seedMaster_inverse_contDiffAt a hp' hM 1
  have hHrNear : (fun q => radialSliceDeriv H q) =ᶠ[𝓝 p]
      fun q => O q *ᵥ radialSliceDeriv T q+B₁ q *ᵥ t q :=
    (hNear.and hMNear).mono fun q hq => (hAt q hq.1 hq.2).2.2.2.2
  refine ⟨htC,hTC,hnVal,htr,hHr,?_,?_,?_⟩
  · have hOu := seedMaster_orbitSliceU (f := O) (p := p) (hOC.differentiableAt one_ne_zero)
    have hTru := seedMaster_orbitSliceU (f := radialSliceDeriv T) (p := p) hTrD
    have htu := seedMaster_orbitSliceU (f := t) (p := p) htD
    have hB₁u : HasDerivAt (fun s => B₁ (s,r)) (angularSliceDeriv B₁ p) u :=
      (E.highPolar_B₁_derivatives a hp' hr).2.differentiableAt.hasDerivAt
    have hResult := (((polarHasDerivAt_mulVec hOu hTru).add
      (polarHasDerivAt_mulVec hB₁u htu)).congr_of_eventuallyEq (hHrNear.comp_tendsto hPathU)).deriv
    change angularSliceDeriv (radialSliceDeriv H) p =
      (angularSliceDeriv O p *ᵥ Tr+O p *ᵥ angularSliceDeriv (radialSliceDeriv T) p)+
        (angularSliceDeriv B₁ p *ᵥ t p+B₁ p *ᵥ tu) at hResult
    rw [← radial_angular_comm (hH.contDiffAt hNear),← radial_angular_comm hTC'] at hResult
    simpa only [add_assoc] using hResult
  · have hOr := seedMaster_orbitSliceR (f := O) (p := p) (hOC.differentiableAt one_ne_zero)
    have hTrr := seedMaster_orbitSliceR (f := radialSliceDeriv T) (p := p) hTrD
    have htr' := seedMaster_orbitSliceR (f := t) (p := p) htD
    have hB₁r : HasDerivAt (fun s => B₁ (u,s)) (radialSliceDeriv B₁ p) r :=
      (E.highPolar_B₁_derivatives a hp' hr).1.differentiableAt.hasDerivAt
    have hResult := (((polarHasDerivAt_mulVec hOr hTrr).add
      (polarHasDerivAt_mulVec hB₁r htr')).congr_of_eventuallyEq (hHrNear.comp_tendsto hPathR)).deriv
    change radialSliceDeriv (radialSliceDeriv H) p =
      (radialSliceDeriv O p *ᵥ Tr+O p *ᵥ Trr)+(radialSliceDeriv B₁ p *ᵥ t p+B₁ p *ᵥ tr) at hResult
    simpa only [add_assoc] using hResult
  · have htrNear : (fun q => radialSliceDeriv t q) =ᶠ[𝓝 p]
        fun q => J q *ᵥ t q+P q *ᵥ radialSliceDeriv T q :=
      (hNear.and hMNear).mono fun q hq => (hAt q hq.1 hq.2).2.2.2.1
    have hJC := seedMaster_orbit_connection_contDiffAt E hp' hr
    have hJu := seedMaster_orbitSliceU (f := J) (p := p) (hJC.differentiableAt one_ne_zero)
    have htu := seedMaster_orbitSliceU (f := t) (p := p) htD
    have hPu := seedMaster_orbitSliceU (f := P) (p := p) (hPC.differentiableAt one_ne_zero)
    have hTru := seedMaster_orbitSliceU (f := radialSliceDeriv T) (p := p) hTrD
    have hResult := (((polarHasDerivAt_mulVec hJu htu).add
      (polarHasDerivAt_mulVec hPu hTru)).congr_of_eventuallyEq (htrNear.comp_tendsto hPathU)).deriv
    change angularSliceDeriv (radialSliceDeriv t) p =
      (angularSliceDeriv J p *ᵥ t p+J p *ᵥ tu)+
        (angularSliceDeriv P p *ᵥ Tr+P p *ᵥ angularSliceDeriv (radialSliceDeriv T) p) at hResult
    rw [← radial_angular_comm htC',← radial_angular_comm hTC'] at hResult
    simpa only [add_assoc] using hResult

end QG.Scalar.Laboratory
