import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveHigh

/-! The normalized high tensor–scalar pair on the original signed patch. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

open private seedMaster_orbitSliceR seedMaster_orbitSliceU
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOrbitJetsRadial
open private seedMaster_angular_differentiable from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarJets
open private seedMasterReduced_radial_congr from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedCalculus

set_option maxHeartbeats 1500000

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The normalized signed move has the affine read and solves the coupled master system. -/
theorem SeedDiamondRawInputs.seedMaster_coupledPair
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics)
        {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
        let j := seedMasterHighPair hl m
        let T := fun q i => V.wave positive H (j i) q
        let a := (l:ℝ)*(l+1)
        (∀ i r, r ∈ Ioc 0 D.rim → V.read H (j i) (D.affine r) = T (0,r) i) ∧
        ∀ p ∈ D.patch, ContDiffAt ℝ 2 T p ∧
          (2:ℝ) • (radialSliceDeriv (angularSliceDeriv T) p +
            seedMasterPolarConnection P a p *ᵥ radialSliceDeriv T p) =
          radialSliceDeriv (fun q => monopoleD P q • radialSliceDeriv T q) p +
            seedMasterPolarPotential P a p *ᵥ T p := by
  intro D J R A hR hA V positive H l hl m j T a
  refine ⟨(P.seedMaster_waveHigh hχ hz hR hA V positive H hl m).1, ?_⟩
  let v := movePoints D.g D.field (A-R) V.ξ
  let s := seedMasterReadShear D H (j 0) v.1
  let ψ := seedMasterReadScalar D H (j 0) v.2
  let U := seedMasterReadShift D H (j 0) v.1
  let ℓ := seedMasterReadLapse D H (j 0) v.1
  let w := seedMasterReadClock D H (j 0) v.1
  let X := seedMasterReducedH c a s ψ
  let n := seedMasterReducedMomentum P a s ψ U ℓ w
  let R₀ := seedMasterReducedR U ℓ
  let raw := seedMasterTransform P a X n
  let k := (Real.sqrt c.hbar)⁻¹
  have hEven : (j 0).type ≠ .odd := by
    change Species.polar ≠ Species.odd
    decide
  have hHigh : 2 ≤ (j 0).degree := hl
  obtain ⟨hSystem, -, -⟩ :=
    P.signedGreen_seedMasterHigh hχ hz hR hA V H (j 0) hEven hHigh
  have hl₀ : l ≠ 0 := by omega
  have hLow : ¬ l ≤ 1 := by omega
  have hWave : T = fun q => k • raw q := by
    funext q i
    calc
      T q i = raw q i / Real.sqrt c.hbar := by
        fin_cases i <;>
          simp [T, SeedMasterMove.wave, j, seedMasterHighPair, hLow, hl₀] <;> rfl
      _ = (k • raw q) i := div_eq_inv_mul _ _
  intro p hp
  have hPolar : seedMasterPolarAt P a X n R₀ p := (hSystem p hp).2
  have hRaw : ContDiffAt ℝ 2 raw p := hPolar.2.1
  let flux (q : QuotientPoint) := monopoleD P q • radialSliceDeriv raw q
  have hEq :
      (2 : ℝ) • (radialSliceDeriv (angularSliceDeriv raw) p +
        seedMasterPolarConnection P a p *ᵥ radialSliceDeriv raw p) =
      radialSliceDeriv flux p + seedMasterPolarPotential P a p *ᵥ raw p := hPolar.2.2.2.2
  rw [hWave]
  refine ⟨hRaw.const_smul k, ?_⟩
  have hRad (q : QuotientPoint) (hq : ContDiffAt ℝ 2 raw q) :
      radialSliceDeriv (fun z => k • raw z) q = k • radialSliceDeriv raw q :=
    (HasDerivAt.const_smul k (seedMaster_orbitSliceR (hq.differentiableAt two_ne_zero))).deriv
  have hAng (q : QuotientPoint) (hq : ContDiffAt ℝ 2 raw q) :
      angularSliceDeriv (fun z => k • raw z) q = k • angularSliceDeriv raw q :=
    (HasDerivAt.const_smul k (seedMaster_orbitSliceU (hq.differentiableAt two_ne_zero))).deriv
  have hNear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 raw q := hRaw.eventually (by norm_num)
  have hMixed : radialSliceDeriv (angularSliceDeriv (fun q => k • raw q)) p =
      k • radialSliceDeriv (angularSliceDeriv raw) p := by
    rw [seedMasterReduced_radial_congr (hNear.mono hAng)]
    exact (HasDerivAt.const_smul k
      (seedMaster_orbitSliceR (seedMaster_angular_differentiable hRaw))).deriv
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1, hp.2.1⟩
  have hr : 0 < p.2 := hp.2.2
  have hSpeed : DifferentiableAt ℝ (monopoleD P) p := by
    have hV : ContDiffAt ℝ ∞ P.fields.V p :=
      P.fields.smooth.2.1.contDiffAt ((P.open_u.prod P.open_s).mem_nhds hp')
    have hSpeed₁ : ContDiffAt ℝ 1 (monopoleD P) p :=
      (hV.of_le (by simp)).div contDiffAt_snd hr.ne'
    exact hSpeed₁.differentiableAt_one
  have hFluxDiff : DifferentiableAt ℝ flux p :=
    hSpeed.smul (radialSliceDeriv_contDiffAt (m := 1) hRaw).differentiableAt_one
  have hFlux :
      radialSliceDeriv (fun q => monopoleD P q • radialSliceDeriv (fun z => k • raw z) q) p =
      k • radialSliceDeriv flux p := by
    have hFluxNear :
        (fun q => monopoleD P q • radialSliceDeriv (fun z => k • raw z) q) =ᶠ[𝓝 p]
          fun q => k • flux q := by
      filter_upwards [hNear] with q hq
      rw [hRad q hq]
      exact smul_comm (monopoleD P q) k (radialSliceDeriv raw q)
    rw [seedMasterReduced_radial_congr hFluxNear]
    exact (HasDerivAt.const_smul k (seedMaster_orbitSliceR hFluxDiff)).deriv
  simp only [hMixed, hFlux, hRad p hRaw, Matrix.mulVec_smul, ← smul_add,
    smul_comm (2 : ℝ) k, hEq]

end QG.Scalar.Laboratory
