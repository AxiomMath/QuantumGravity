import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixed
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddWave
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint

/-! The degree-one axial projection of the signed mixed equation. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi polarGauge)
open QG.Scalar.Laboratory QG.Scalar.Barriers
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedSphere_project_odd_mixed from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOdd
open private pderiv_degree_zero from QG.Scalar.Measurements.Area.Focusing.FischerDecomposition

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The scalar index names the degree-one sky function used as an axial test. -/
theorem stationLaunchDipole_tensor (i : Fin 3) (n : Space3) :
    oddHarmonic (modes.Y 1 i) n = 0 := by
  let P := normalizedHarmonicPolynomial 1 i
  have hh : cartesianHessian (modes.Y 1 i) n = 0 := by
    ext j k
    have hd : (MvPolynomial.pderiv j P.val.val).IsHomogeneous 0 := by
      simpa using P.val.property.pderiv (i := j)
    change partialD (partialD (polynomialFunction P.val.val) j) k n = 0
    simp only [partialD_polynomialFunction, pderiv_degree_zero hd k, polynomialFunction_zero,
      Pi.zero_apply]
  have hZero : sphereHess (modes.Y 1 i) n = 0 := by
    change TTproject n (cartesianHessian (modes.Y 1 i) n) = 0
    simp [hh, TTproject]
  simp [oddHarmonic, hZero]

/-- The actual signed Bondi move has zero radial derivative of its dipole charge. -/
theorem stationLaunchDipole_mixed
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ i : Fin 3,
        let U := seedMasterReadOddShift D modes (scalarDipoleMode i) v.1
        HasDerivAt (fun r => seedMasterOddQ D U (p.1,r)) 0 p.2 := by
  intro D J R A hR hA ξ v hGauge hBondi p hp i U
  let H := modes
  let j := scalarDipoleMode i
  have hAngular : angular j = 2 := by norm_num [j, scalarDipoleMode, angular]
  let ℓ (n : Space3) := seedRicciLapse D v.1 (p,n)
  let ℓ₁ (n : Space3) := flatRicciCutDerivative (seedRicciLapse D v.1) (p,n)
  let B₁ (n : Space3) := seedSphereBlockJet D v.1 (p,n)
  let ψ (n : Space3) := seedSphereScalar D v.2 (p,n)
  let flux := seedSphereMixedFluxAt D v.1 p
  let σ := c.gamma * radialSliceDeriv D.φ p
  have hr : p.2 ≠ 0 := (D.chart.2.2.2 p hp).2.1.ne'
  have hk : D.k p ≠ 0 := (D.chart.2.2.2 p hp).1.ne'
  have hPatch := D.chart.1.mem_nhds hp
  have hReg := P.seedSphere_signed_regular hχ hz hR hA hGauge
  have hUnit (n : Angle) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hMetric (q : QuotientPoint) (hq : q ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :
      ContDiffAt ℝ 2 v.1 (radialMap D.q q n) ∧ (v.1 (radialMap D.q q n)).IsSymm :=
    ⟨(hReg q hq n hn 2).1, (hReg q hq n hn 2).2.2⟩
  have hFields (q : QuotientPoint) (hq : q ∈ D.patch) (n : Space3) (hn : ‖n‖ = 1) :=
    seedSphere_fields_contDiffAt D v.1 (p := (q,n)) hq (hMetric q hq n hn).1
      (P.seedSphere_V_contDiffAt hχ hz q hq 2)
  have hAlong : ∀ᶠ s in 𝓝 p.2, (p.1,s) ∈ D.patch :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hPatch
  have hK : DifferentiableAt ℝ (fun s => D.k (p.1,s)) p.2 :=
    (((D.chart.2.2.1 1).2.1.contDiffAt hPatch).comp p.2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt_one
  have hShift : ∀ᶠ s in 𝓝 p.2, ∀ n : Angle, ∀ i,
      ContDiffAt ℝ 2 (seedSphereShift D v.1 i) ((p.1,s),n.val) :=
    hAlong.mono fun s hs n => (hFields (p.1,s) hs n.val (hUnit n)).2.2
  have hL (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 2 (seedRicciLapse D v.1) (p,n) :=
    (hFields p hp n hn).1
  have hB (n : Space3) (hn : ‖n‖ = 1) (i l : Axis) :
      ContDiffAt ℝ 2 (fun q => seedSphereBlock D v.1 q i l) (p,n) :=
    seedSphere_block_contDiffAt D v.1 (p := (p,n)) hp (hMetric p hp n hn).1 i l
  have hLine (n : Space3) : ContDiffAt ℝ 1 (fun w : Space3 => (p,w)) n :=
    contDiffAt_const.prodMk contDiffAt_id
  have hAt (n : Space3) (hn : ‖n‖ = 1) : ContDiffAt ℝ 1 ℓ n ∧ ContDiffAt ℝ 1 ℓ₁ n ∧
      ContDiffAt ℝ 1 ψ n ∧ ∀ i l : Axis, ContDiffAt ℝ 1 (fun w => B₁ w i l) n := by
    refine ⟨((hL n hn).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp n (hLine n), ?_, ?_, fun i l => ?_⟩
    · exact (((hL n hn).fderiv_right (m := 1) (by decide)).clm_apply
        (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n (hLine n)
    · exact (seedSphere_scalar_contDiffAt D v.2 (p := (p,n)) hp (hReg p hp n hn 1).2.1).comp n (hLine n)
    · exact (((hB n hn i l).fderiv_right (m := 1) (by decide)).clm_apply
        (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).comp n (hLine n)
  let W : Set Space3 := {n | ContDiffAt ℝ 1 ℓ n ∧ ContDiffAt ℝ 1 ℓ₁ n ∧ ContDiffAt ℝ 1 ψ n ∧
    ∀ i l : Axis, ContDiffAt ℝ 1 (fun w => B₁ w i l) n}
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun n hn =>
    (hn.1.eventually (by decide)).and ((hn.2.1.eventually (by decide)).and
      ((hn.2.2.1.eventually (by decide)).and
        (eventually_all.mpr fun i => eventually_all.mpr fun l => (hn.2.2.2 i l).eventually (by decide))))
  have hSphere : sphere (0 : Space3) 1 ⊆ W := fun n hn => hAt n (mem_sphere_zero_iff_norm.mp hn)
  have hℓ : ContDiffOn ℝ 1 ℓ W := fun _ hn => hn.1.contDiffWithinAt
  have hℓ₁ : ContDiffOn ℝ 1 ℓ₁ W := fun _ hn => hn.2.1.contDiffWithinAt
  have hψ : ContDiffOn ℝ 1 ψ W := fun _ hn => hn.2.2.1.contDiffWithinAt
  have hB₁ (i l : Axis) : ContDiffOn ℝ 1 (fun n => B₁ n i l) W :=
    fun _ hn => (hn.2.2.2 i l).contDiffWithinAt
  have hScreen (n : Angle) : (B₁ n.val)ᵀ = B₁ n.val ∧ TTproject n.val (B₁ n.val) = B₁ n.val :=
    seedSphere_blockJet_screen D v.1 hBondi hMetric hp (hUnit n)
  have hMixed (n : Angle) (i : Axis) :
      flux i n.val + (2 / p.2) * flatFaceSpherePartial ℓ i n.val -
        flatFaceSpherePartial ℓ₁ i n.val + flatFaceSphereTensorDiv B₁ i n.val =
        σ * flatFaceSpherePartial ψ i n.val :=
    P.signedGreen_seedSphere_mixed_at hχ hz hR hA hGauge hBondi hp n.val (hUnit n) i
  have hRow := seedSphere_project_odd_mixed (r := p.2) (σ := σ) (Q := flux) hW hSphere H j
    hℓ hℓ₁ hψ hB₁ hScreen hMixed
  have hZero (n : Angle) : oddHarmonic (H.atMode j) n.val = 0 :=
    stationLaunchDipole_tensor i n.val
  simp only [hZero, dot3, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
    integral_zero, zero_div] at hRow
  have hQ := seedSphere_oddMixedFlux_hasDerivAt_at D H j v.1 hr
    (by rw [hAngular]; norm_num) hk hK hShift
  have hU : (fun r => (∫ n : Angle, seedSphereOddShiftRead D H j v.1 ((p.1,r),n.val) ∂solid) /
      (r^2 * angular j)) = fun r => U (p.1,r) := rfl
  rw [hU, hRow, mul_zero] at hQ
  exact hQ

end QG.Scalar.Measurements.Stations
