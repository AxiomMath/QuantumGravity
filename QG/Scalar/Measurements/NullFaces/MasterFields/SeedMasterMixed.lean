import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixed
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOdd

/-! The projected mixed constraints on the quotient chart. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Bondi polarGauge)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedSphere_project_mixed from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixed
open private seedSphere_project_odd_mixed from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOdd
open private seedMasterEven_angular_ge seedMasterEven_shear_integral
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.seedMasterMixed_constraints
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex), 0 < angular j →
        let L := seedMasterReadLapse D H j v.1
        let Ψ := seedMasterReadScalar D H j v.2
        let X := seedMasterReadShear D H j v.1
        let U := seedMasterReadShift D H j v.1
        let Xodd (q : QuotientPoint) := seedProjectedOddShear D H j v.1 q / q.2^2
        let Uodd := seedMasterReadOddShift D H j v.1
        (radialSliceDeriv (fun q => q.2^4 * radialSliceDeriv U q / D.k q) p =
          p.2^2 * radialSliceDeriv L p - 2 * p.2 * L p +
          (angular j - 2) * p.2^2 * radialSliceDeriv X p +
          c.gamma * p.2^2 * radialSliceDeriv D.φ p * Ψ p) ∧
        (angular j - 2 ≠ 0 →
          radialSliceDeriv (fun q => q.2^4 * radialSliceDeriv Uodd q / D.k q) p =
            (angular j - 2) * p.2^2 * radialSliceDeriv Xodd p) := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j hAngular L Ψ X U Xodd Uodd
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
  have hBreg (n : Angle) (i l : Axis) : ContDiffAt ℝ 1 (fun q => seedSphereBlock D v.1 q i l) (p,n.val) :=
    (hB n.val (hUnit n) i l).of_le (by decide)
  constructor
  · have hReadL : radialSliceDeriv L p = readScalar H j ℓ₁ :=
      (seedSphere_readScalar_hasDerivAt_at H j
        (fun n => (hL n.val (hUnit n)).of_le (by decide))).deriv
    let C (q : QuotientPoint) := ∫ n : Angle, dot3 (seedSphereBlock D v.1 (q,n.val))
      (sphereHess (H.atMode j) n.val) ∂solid
    have hC (q : QuotientPoint) : C q = (angular j * (angular j - 2)) * X q :=
      seedMasterEven_shear_integral D H j v.1 q
    have hReadB : (∫ n : Angle, dot3 (B₁ n.val) (sphereHess (H.atMode j) n.val) ∂solid) =
        (angular j * (angular j - 2)) * radialSliceDeriv X p := by
      have h := (seedSphere_evenBlockRead_hasDerivAt D H j v.1 hBreg).deriv
      change deriv (fun s => C (p.1,s)) p.2 = _ at h
      rw [← h, show (fun s => C (p.1,s)) = _ from funext fun s => hC (p.1,s), deriv_const_mul_field]
      rfl
    have hRow := seedSphere_project_mixed (r := p.2) (σ := σ) hW hSphere H j
      hℓ hℓ₁ hψ hB₁ (fun n => (hScreen n).2) hMixed
    have hQ := seedSphere_mixedFlux_hasDerivAt_at D H j v.1 hr hAngular.ne' hk hK hShift
    calc
      _ = p.2^2 / angular j * (∫ n : Angle, ∑ i : Axis,
          flux i n.val * sphereGradient (H.atMode j) n.val i ∂solid) := hQ.deriv
      _ = _ := by
        rw [hRow, ← hReadL, hReadB]
        change p.2^2 / angular j * (σ * (angular j * Ψ p) - (2 / p.2) * (angular j * L p) +
          angular j * radialSliceDeriv L p + _) = _
        dsimp only [σ]
        field_simp [hr, hAngular.ne']
        ring
  · intro hAngular₂
    have hReadB : (∫ n : Angle, dot3 (B₁ n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) =
        (2 * angular j * (angular j - 2)) * radialSliceDeriv Xodd p := by
      rw [← (seedSphere_oddBlockJet_hasDerivAt_at D H j v.1 hr hAngular.ne' hAngular₂ hBreg).deriv,
        deriv_const_mul_field]
      rfl
    have hRow := seedSphere_project_odd_mixed (r := p.2) (σ := σ) hW hSphere H j
      hℓ hℓ₁ hψ hB₁ hScreen hMixed
    have hQ := seedSphere_oddMixedFlux_hasDerivAt_at D H j v.1 hr hAngular.ne' hk hK hShift
    calc
      _ = p.2^2 / angular j * (∫ n : Angle, ∑ i : Axis,
          flux i n.val * oddCurl (H.atMode j) n.val i ∂solid) := hQ.deriv
      _ = _ := by
        rw [hRow, hReadB]
        field_simp [hAngular.ne']

/-- The longitudinal mixed constraint on every point of the original signed chart. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterMixed
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex), 0 < angular j →
        let ℓ := seedMasterReadLapse D H j v.1
        let ψ := seedMasterReadScalar D H j v.2
        let X := seedMasterReadShear D H j v.1
        let U := seedMasterReadShift D H j v.1
        radialSliceDeriv (fun q => q.2^4 * radialSliceDeriv U q / D.k q) p =
          p.2^2 * radialSliceDeriv ℓ p - 2 * p.2 * ℓ p +
          (angular j - 2) * p.2^2 * radialSliceDeriv X p +
          c.gamma * p.2^2 * radialSliceDeriv D.φ p * ψ p := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j h
  exact (P.seedMasterMixed_constraints hχ hz hR hA hGauge hBondi hp H j h).1

/-- The odd mixed constraint on every point of the original signed chart. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterOddMixed
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex), j.type = .odd →
        let X (q : QuotientPoint) := seedProjectedOddShear D H j v.1 q / q.2^2
        let U := seedMasterReadOddShift D H j v.1
        radialSliceDeriv (fun q => q.2^4 * radialSliceDeriv U q / D.k q) p =
          (angular j - 2) * p.2^2 * radialSliceDeriv X p := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j hj
  have ha := seedMasterEven_angular_ge (j.high (by simp [hj]))
  exact (P.seedMasterMixed_constraints hχ hz hR hA hGauge hBondi hp H j (by linarith)).2 (by linarith)

end QG.Scalar.Laboratory
