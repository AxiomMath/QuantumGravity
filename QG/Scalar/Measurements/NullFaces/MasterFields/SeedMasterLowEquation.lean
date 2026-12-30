import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWaveLow

/-! The signed scalar equations of the physical monopole and dipole. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.ScalarModel.Null Set
open QG.Canonical.Null (Strict)
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterCurrentScalar_residual_div
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentScalar
open private seedMasterCurrentPolar_components
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentPolar

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

/-- The two physical low modes satisfy their scalar equations in the units of the marked read. -/
theorem SeedDiamondRawInputs.seedMaster_lowEquation
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true → ∀ L : SeedMasterLowChart P,
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.degree < 2 →
        let Y := V.wave true H j
        let Z := fun p => if j.degree = 0 then seedMonopolePotential P p
          else seedMasterPolarPotential P 2 p 1 1
        ∀ p ∈ L.positive, ContDiffAt ℝ 2 Y p ∧
          2 * radialSliceDeriv (angularSliceDeriv Y) p =
            radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv Y q) p + Z p * Y p := by
  intro D hS L J R A hR hA V H j hj Y Z
  have hScalar : j.type = .scalar := by
    by_contra h
    exact (Nat.not_le_of_lt hj) (j.high h)
  let v := movePoints D.g D.field (A-R) V.ξ
  let ψ := seedMasterReadScalar D H j v.2
  let ℓ := seedMasterReadLapse D H j v.1
  let w := seedMasterReadClock D H j v.1
  by_cases hj₀ : j.degree = 0
  · let g := monopoleG P
    let m := seedMasterMonopoleMomentum P ψ ℓ w
    let T (q : QuotientPoint) := q.2 * ψ q - g q * (m q / (g q)^2)
    have hYE : Y = fun q => T q / Real.sqrt c.hbar := by
      simp [Y, SeedMasterMove.wave, hScalar, hj₀, T, g, m, ψ, ℓ, w, v, D]
    rw [hYE]
    obtain ⟨hWave, _, _⟩ := P.signedGreen_seedMasterMonopole hχ hz hS L hR hA V H j hj₀
    intro p hp
    have h := hWave p hp
    refine ⟨h.2.2.1.div_const _, ?_⟩
    have hEquation : 2 * radialSliceDeriv (angularSliceDeriv T) p =
        radialSliceDeriv (fun q => monopoleD P q * radialSliceDeriv T q) p +
          seedMonopolePotential P p * T p := h.2.2.2.2.2
    have hRes : seedMasterResidual (monopoleD P) P.fields.k 0 T p =
        seedMonopolePotential P p * T p := by
      rw [seedMasterResidual, hEquation]
      simp only [zero_mul, zero_div, add_zero]
      ring
    have hScaled := seedMasterCurrentScalar_residual_div (monopoleD P) P.fields.k T
      0 (Real.sqrt c.hbar) p
    rw [hRes, mul_div_assoc] at hScaled
    simp only [seedMasterResidual, zero_mul, zero_div, add_zero] at hScaled
    simp only [Z, ite_eq_left hj₀]
    linear_combination hScaled
  · have hj₁ : j.degree = 1 := by omega
    have ha : angular j = 2 := by norm_num [angular, hj₁]
    let s := seedMasterReadShear D H j v.1
    let U := seedMasterReadShift D H j v.1
    let X := seedMasterReducedH c 2 s ψ
    let m := seedMasterReducedMomentum P 2 s ψ U ℓ w
    let R₀ := seedMasterReducedR U ℓ
    let T := seedMasterTransform P 2 X m
    let Y₁ (q : QuotientPoint) := T q 1 / Real.sqrt c.hbar
    have hYE : Y = Y₁ := by
      simp [Y, Y₁, SeedMasterMove.wave, hScalar, hj₀, ha, T, X, m, s, U, ψ, ℓ, w, v, D]
    rw [hYE]
    obtain ⟨hWave, ⟨_, _, F, _, _, _, hFactor⟩, _⟩ :=
      P.signedGreen_seedMasterDipole hχ hz hS L hR hA V H j hj₁
    intro p hp
    have h := hWave p hp
    have hpChart := L.sub ⟨hp.1, hp.2.1⟩
    obtain ⟨hC, hEntry⟩ := seedMasterCurrentPolar_components P 2 12 X m R₀
      (monopoleD P) hpChart hp.2.2 h.2.2 Filter.EventuallyEq.rfl
    have hZero : seedMasterTransform P 2 X m p 0 = 0 := by
      change T p 0 = 0
      rw [show T p = ![0,p.2^4 * F p] from (hFactor p hp).2]
      rfl
    have hRes : seedMasterResidual (monopoleD P) P.fields.k 12 Y₁ p =
        (seedMasterPolarPotential P 2 p 1 1 + 12 * P.fields.k p / p.2^2) * Y₁ p := by
      rw [hEntry 1, h.2.1]
      simp [Y₁, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hZero]
      ring
    refine ⟨hC 1, ?_⟩
    simp only [Z, ite_eq_right hj₀]
    rw [seedMasterResidual] at hRes
    linear_combination hRes

end QG.Scalar.Laboratory
