import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWave
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentPolar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterHigh

/-! The high even wave pair for the chosen signed move and affine read. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The high tensor and scalar indices, in the order of the polar master column. -/
def seedMasterHighPair {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)) : Fin 2 → ModeIndex :=
  ![⟨.polar,l,m,fun _ => hl⟩,⟨.scalar,l,m,fun h => (h rfl).elim⟩]

/-- The same high even master solves both marked components. The vertex
factors, traces and residuals refer to the original signed move. -/
theorem SeedDiamondRawInputs.seedMaster_waveHigh
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (positive : Bool) (H : Harmonics)
        {l : ℕ} (hl : 2 ≤ l) (m : Fin (2*l+1)),
        let j := seedMasterHighPair hl m
        let Y (i : Fin 2) := V.wave positive H (j i)
        let a := (l:ℝ)*(l+1)
        (∀ i r, r ∈ Ioc 0 D.rim → V.read H (j i) (D.affine r) = Y i (0,r)) ∧
        (∀ i, ∃ Y₀ : QuotientPoint → ℝ,
          (∀ u ∈ P.U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
          ∀ p ∈ D.patch, Y i p = p.2*Y₀ p) ∧
        ∀ p ∈ D.patch, (∀ i, ContDiffAt ℝ 2 (Y i) p) ∧
          ∀ (d : QuotientPoint → ℝ), d =ᶠ[𝓝 p] monopoleD P →
          ∀ M ≥ (1:ℝ),
            (∀ i j, |seedMasterPolarConnection P a p i j| ≤ M ∧
              |(seedMasterPolarPotential P a p + (a*P.fields.k p/p.2^2) • (1:Block2)) i j| ≤ M) →
            ∑ i, (seedMasterResidual d P.fields.k a (Y i) p)^2 ≤
              32*M^2*∑ i, ((Y i p)^2+(radialSliceDeriv (Y i) p)^2) := by
  intro D J R A hR hA V positive H l hl m j Y a
  let v := movePoints D.g D.field (A-R) V.ξ
  let s := seedMasterReadShear D H (j 0) v.1
  let ψ := seedMasterReadScalar D H (j 0) v.2
  let U := seedMasterReadShift D H (j 0) v.1
  let ℓ := seedMasterReadLapse D H (j 0) v.1
  let w := seedMasterReadClock D H (j 0) v.1
  let X := seedMasterReducedH c a s ψ
  let n := seedMasterReducedMomentum P a s ψ U ℓ w
  let R₀ := seedMasterReducedR U ℓ
  let T := seedMasterTransform P a X n
  have hEven (i : Fin 2) : (j i).type ≠ .odd := by
    fin_cases i
    · change Species.polar ≠ Species.odd
      decide
    · change Species.scalar ≠ Species.odd
      decide
  have hHigh (i : Fin 2) : 2 ≤ (j i).degree := by
    fin_cases i <;> exact hl
  obtain ⟨hSystem,hVertex,hRead⟩ :=
    P.signedGreen_seedMasterHigh hχ hz hR hA V H (j 0) (hEven 0) (hHigh 0)
  have hl₀ : l ≠ 0 := by omega
  have hLow : ¬ l ≤ 1 := by omega
  have hWave : Y = fun i p => T p i / Real.sqrt c.hbar := by
    funext i p
    fin_cases i <;>
      simp [Y, SeedMasterMove.wave, j, seedMasterHighPair, hLow, hl₀] <;> rfl
  rw [hWave]
  refine ⟨?_,?_,?_⟩
  · intro i r hr
    fin_cases i
    · exact hRead r hr
    · exact (P.signedGreen_seedMasterHigh hχ hz hR hA V H (j 1) (hEven 1) (hHigh 1)).2.2 r hr
  · obtain ⟨t₀,T₀,hReg,hFactor⟩ := hVertex
    intro i
    refine ⟨fun p => p.2 * T₀ p i / Real.sqrt c.hbar,?_ ,?_⟩
    · intro u hu
      exact (contDiffAt_snd.mul ((contDiffAt_pi.mp (hReg u hu).2) i)).div_const _
    · intro p hp
      change T p i / Real.sqrt c.hbar = _
      have hEq : T p = p.2^2 • T₀ p := (hFactor p hp).2
      simp only [hEq,Pi.smul_apply,smul_eq_mul]
      ring
  · intro p hp
    have hPolar : seedMasterPolarAt P a X n R₀ p := (hSystem p hp).2
    refine ⟨fun i => ((contDiffAt_pi.mp hPolar.2.1) i).div_const _,?_⟩
    intro d hd M hM hBound
    have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
    exact (seedMasterCurrentPolar_residual P a X n R₀ d hp' hp.2.2 hPolar hd M hM hBound).2

end QG.Scalar.Laboratory
