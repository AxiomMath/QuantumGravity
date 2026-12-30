import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTrace
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterFaceRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddField
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarVertex
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterPolarTransport
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSignedReduced

/-! High even and odd masters on the full signed patch with the original affine clock. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- Every high even mode of the chosen signed move solves the two-component
master equation and both orbit equations. The vertex constants and the
marked affine profile refer to this same move. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterHigh
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex),
        j.type ≠ .odd → 2 ≤ j.degree →
        let v := movePoints D.g D.field (A-R) V.ξ
        let a := angular j
        let s := seedMasterReadShear D H j v.1
        let ψ := seedMasterReadScalar D H j v.2
        let U := seedMasterReadShift D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let w := seedMasterReadClock D H j v.1
        let Hraw := seedMasterReducedH c a s ψ
        let n := seedMasterReducedMomentum P a s ψ U ℓ w
        let R₀ := seedMasterReducedR U ℓ
        let t := seedMasterOrbit P a n
        let T := seedMasterTransform P a Hraw n
        (∀ p ∈ D.patch, seedMasterPolarDefect P a Hraw n R₀ p = 0 ∧
          seedMasterPolarAt P a Hraw n R₀ p) ∧
        (∃ t₀ T₀ : QuotientPoint → Duo,
          (∀ u ∈ P.U, ContDiffAt ℝ 1 t₀ (u,0) ∧ ContDiffAt ℝ 1 T₀ (u,0)) ∧
          ∀ q ∈ D.patch, t q = q.2^2 • t₀ q ∧ T q = q.2^2 • T₀ q) ∧
        ∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) =
          T (0,r) (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar := by
  intro D J R A hR hA V H j hj hdeg v a s ψ U ℓ w Hraw n R₀ t T
  have ha : 2 < a := lt_of_lt_of_le (by norm_num : (2 : ℝ) < 6) (seedMasterEven_angular_ge hdeg)
  obtain ⟨hVertex,hLim⟩ := P.seedMaster_polarVertex hχ hz (v := v)
    V.metricSmooth V.scalarSmooth V.axis V.metric V.scalar H j hdeg
  refine ⟨?_,hVertex,?_⟩
  · intro p hp
    have hS₀ : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
    have hSub : Icc 0 p.2 ⊆ P.S := P.convex_s.ordConnected.out hS₀ hp.2.1
    have hPatch (r : ℝ) (hr : r ∈ Ioc 0 p.2) : (p.1,r) ∈ D.patch :=
      ⟨hp.1,hSub (Ioc_subset_Icc_self hr),hr.1⟩
    exact P.seedMaster_polarCut hχ hz ha.le Hraw n R₀
      (fun q hq => P.signedGreen_seedMasterReduced hχ hz hR hA V.gauge V.bondi hq H j (by omega))
      hPatch (fun r hr => isUnit_iff_ne_zero.mpr
        (P.seedMaster_det_pos hχ hz ha (hPatch r hr)).ne') (hLim p.1 hp.1) p.2 ⟨hp.2.2,le_rfl⟩
  · intro r hr
    exact P.signedGreen_seedMasterFaceRead hχ hz hR hA V.gauge V.bondi H j hj hdeg
      (seedTraceRawEven P V.K V.E H) (fun _ ht => P.traceRawEven_smoothAt V.metricSmooth V.onCut H j ht)
      (fun _ ht => P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j ht) hr

/-- For the same chosen move the odd wave gives the canonical affine
read of the original, unmoved signed metric. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterOddTrace
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex),
        j.type = .odd →
        let v := movePoints D.g D.field (A-R) V.ξ
        let Z := seedMasterOddField D H j v.1
        let d (p : QuotientPoint) := D.V p / p.2
        ContDiffOn ℝ 2 Z D.patch ∧
        (∀ p ∈ D.patch, 2 * radialSliceDeriv (angularSliceDeriv Z) p =
            radialSliceDeriv (fun q => d q * radialSliceDeriv Z q) p -
            (angular j * D.k p - 3 * (D.k p - d p)) * Z p / p.2^2) ∧
        (∃ F : QuotientPoint → ℝ, (∀ u ∈ P.U, ContDiffAt ℝ 1 F (u,0)) ∧
          ∀ p ∈ D.patch, Z p = p.2^3 * F p) ∧
        ∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = Z (0,r) := by
  intro D J R A hR hA V H j hj v Z d
  obtain ⟨hs,hw,hv,hread⟩ := P.signedGreen_seedMasterOddField hχ hz hR hA
    V.gauge V.bondi V.metricSmooth V.metric H j hj
  refine ⟨hs,fun p hp => (hw p hp).2,hv,?_⟩
  intro r hr
  change seedPhysicalAffineRead D H (A-R) v (seedTraceRawEven P V.K V.E H) j (D.affine r) = _
  rw [seedPhysicalAffineRead_eval D H (A-R) v _ j hr,ite_eq_left hj]
  exact (hread r hr).symm

end QG.Scalar.Laboratory
