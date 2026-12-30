import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAngular
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScalar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddRead

/-! The harmonic evolution equations on all leaves of the signed chart
(`sp:III:char-shapeev`). -/

noncomputable section

open Matrix QG.ScalarModel QG.Scalar.Barriers
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex movePoints angular
  sphereHess oddHarmonic crossMatrix)
open QG.Canonical.Null (Bondi polarGauge)
open scoped ContDiff Matrix

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private project_mul_crossMatrix trace_mul_crossMatrix_eq_zero
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_test (H : Harmonics) (j : ModeIndex) {n : Space3} (hn : ‖n‖ = 1) :
    let T := sphereHess (H.atMode j) n
    let X := oddHarmonic (H.atMode j) n
    (Tᵀ = T ∧ TTproject n T = T) ∧ (Xᵀ = X ∧ TTproject n X = X) := by
  intro T X
  let A := cartesianHessian (H.atMode j) n
  have hA : Aᵀ = A := cartesianHessian_symm (H.smooth j.degree j.component 2) n
  have ht : Tᵀ = T := ttproject_transpose n hn A hA
  have hL : Project n * T = T := project_mul_ttproject n hn A
  have hR : T * Project n = T := ttproject_mul_project n hn A
  have htr : T.trace = 0 := ttproject_trace n hn A
  let E := -crossMatrix n * T
  have hE : Eᵀ = E := by
    dsimp only [E]
    rw [neg_mul,transpose_neg,show (crossMatrix n * T)ᵀ = _ from
      crossMatrix_ttproject_symm n hn A hA]
    rfl
  have hEL : Project n * E = E := by
    dsimp only [E]
    rw [← Matrix.mul_assoc,mul_neg,project_mul_crossMatrix n hn]
  have hER : E * Project n = E := by
    dsimp only [E]
    rw [Matrix.mul_assoc,hR]
  have hEt : E.trace = 0 := by
    dsimp only [E]
    rw [neg_mul,trace_neg,trace_mul_comm,trace_mul_crossMatrix_eq_zero n T ht,neg_zero]
  have hX : X = E + E := by
    change E + Eᵀ = _
    rw [hE]
  rw [hX]
  exact ⟨⟨ht,by simp [TTproject,hL,hR,htr]⟩,
    ⟨by rw [transpose_add,hE],by simp [TTproject,mul_add,add_mul,hEL,hER,hEt]⟩⟩

/-- The scalar row at every degree, the higher even row and the odd row
for the same moved signed field at every point of the areal chart. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterShape
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex),
        let ψ := seedMasterReadScalar D H j v.2
        let w := seedMasterReadClock D H j v.1
        let U := seedMasterReadShift D H j v.1
        let X := seedMasterReadShear D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let Y (q : QuotientPoint) := seedProjectedOddShear D H j v.1 q / q.2^2
        let W := seedMasterReadOddShift D H j v.1
        2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * ψ q)) p =
          radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv ψ q) p -
          angular j * D.k p * ψ p +
          radialSliceDeriv (fun q => q.2 * w q * radialSliceDeriv D.φ q) p +
          angular j * p.2^2 * U p * radialSliceDeriv D.φ p ∧
        (2 ≤ j.degree →
          2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * X q)) p =
            radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv X q) p +
            D.k p * ℓ p - radialSliceDeriv (fun q => q.2^2 * U q) p) ∧
        (j.type = .odd →
          2 * p.2 * radialSliceDeriv (angularSliceDeriv (fun q => q.2 * Y q)) p =
            radialSliceDeriv (fun q => q.2 * D.V q * radialSliceDeriv Y q) p -
            radialSliceDeriv (fun q => q.2^2 * W q) p) := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j ψ w U X ℓ Y W
  refine ⟨P.signedGreen_seedMasterRead hχ hz hR hA hGauge hBondi hp
    (P.signedGreen_seedMasterScalar hχ hz hR hA hGauge hBondi hp) H j, ?_, ?_⟩
  · intro hj
    apply P.signedGreen_seedMasterEven hχ hz hR hA hGauge hBondi hp H j hj
    intro n hn
    obtain ⟨hT,htt⟩ := (seedMaster_test H j hn).1
    exact P.signedGreen_seedMasterAngular hχ hz hR hA hGauge hBondi hp hn _ hT htt
  · intro hj
    apply P.signedGreen_seedMasterOdd hχ hz hR hA hGauge hBondi hp H j hj
    intro n hn
    obtain ⟨hT,htt⟩ := (seedMaster_test H j hn).2
    exact P.signedGreen_seedMasterAngular hχ hz hR hA hGauge hBondi hp hn _ hT htt

end QG.Scalar.Laboratory
