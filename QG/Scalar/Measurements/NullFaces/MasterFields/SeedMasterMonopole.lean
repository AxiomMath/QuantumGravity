import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowFace
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopoleVertex
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRadialZero
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTrace

/-! The actual scalar monopole, its lapse reconstruction and its marked affine restriction. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Strict)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG monopoleD monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- Degree zero of the chosen signed move on the open low-mode chart.
The common smooth vertex extension fixes the scalar integration constant. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterMonopole
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true → ∀ L : SeedMasterLowChart P,
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.degree = 0 →
        let v := movePoints D.g D.field (A-R) V.ξ
        let ψ := seedMasterReadScalar D H j v.2
        let w := seedMasterReadClock D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let Z (q : QuotientPoint) := q.2 * ψ q
        let n := seedMasterMonopoleMomentum P ψ ℓ w
        let g := monopoleG P
        let t (q : QuotientPoint) := n q / (g q)^2
        let T (q : QuotientPoint) := Z q - g q * t q
        (∀ p ∈ L.positive, seedMasterMonopoleDefect P Z n ℓ p = 0 ∧
          ContDiffAt ℝ 2 t p ∧ ContDiffAt ℝ 2 T p ∧
          radialSliceDeriv t p = -2 * radialSliceDeriv T p / g p ∧
          ℓ p = angularSliceDeriv t p + monopoleS P p * t p +
            monopoleD P p * radialSliceDeriv T p / g p + seedMonopoleC₁ P p * T p / (g p)^2 ∧
          2 * radialSliceDeriv (angularSliceDeriv T) p =
            radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv T q) p +
              seedMonopolePotential P p * T p) ∧
        (∃ a Y : QuotientPoint → ℝ, ContDiffOn ℝ ∞ a (L.U ×ˢ L.I) ∧
          ContDiffOn ℝ ∞ Y (L.U ×ˢ L.I) ∧ ∀ q ∈ L.positive, t q = a q ∧ T q = q.2^2 * Y q) ∧
        ∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = T (0,r) / Real.sqrt c.hbar := by
  intro D hStrict L J R A hR hA V H j hj v ψ w ℓ Z n g t T
  obtain ⟨hVertex,hLim⟩ := P.signedGreen_seedMasterMonopoleVertex hχ hz hR hA V H j hj
    L.open_u L.open_i L.convex_i L.zero_i L.sub (fun q hq => (L.point q hq).2.2.1)
  have hOrbit {q : QuotientPoint} (hp : q ∈ D.patch) (hg : g q ≠ 0) :=
    P.seedMaster_monopoleOrbit hχ hz Z n ℓ (fun _ hq =>
      P.signedGreen_seedMasterMonopoleReduced hχ hz hR hA V.gauge V.bondi hq H j hj) hp hg
  refine ⟨?_,hVertex,?_⟩
  · intro p hp
    have hz₀ := seedMaster_cut_zero (R := p.2)
      (f := fun s => seedMasterMonopoleDefect P Z n ℓ (p.1,s))
      (fun _ hr => (hOrbit (L.patch hχ hz (L.radial hp hr))
        (L.g_ne (L.radial hp hr))).2.2.2.1) (hLim p.1 hp.1) p.2 ⟨hp.2.2,le_rfl⟩
    obtain ⟨ht,hT,htr,_,hW⟩ := hOrbit (L.patch hχ hz hp) (L.g_ne hp)
    exact ⟨hz₀,ht,hT,htr,hW hz₀⟩
  · intro r hr
    have hRead := P.signedGreen_seedMasterLowFaceRead hχ hz hStrict hR hA V.gauge V.bondi H j
      (by omega) (seedTraceRawEven P V.K V.E H)
      (fun _ ht => P.traceRawEven_smoothAt V.metricSmooth V.onCut H j ht)
      (fun _ ht => P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j ht) hr
    have hAng : angular j = 0 := by simp [angular,hj]
    dsimp only at hRead
    rw [ite_eq_left hj,hAng] at hRead
    refine hRead.trans ?_
    have hN : seedMasterReducedMomentum P 0 (seedMasterReadShear D H j v.1) ψ
        (seedMasterReadShift D H j v.1) ℓ w (0,r) 1 = n (0,r) := by
      simp [seedMasterReducedMomentum,seedMasterReducedP₀,seedMasterReducedH,
        n,seedMasterMonopoleMomentum]
    have hg : g (0,r) ≠ 0 := L.g_ne (L.marked hr)
    change (Z (0,r) - seedMasterReducedMomentum P 0 _ ψ _ ℓ w (0,r) 1 / g (0,r)) / _ = _
    rw [hN]
    dsimp only [T,t]
    congr 2
    field_simp [hg]

end QG.Scalar.Laboratory
