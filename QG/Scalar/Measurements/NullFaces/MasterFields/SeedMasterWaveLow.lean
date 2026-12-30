import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWave
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentPolar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterCurrentScalar

/-! Marked reads, axis factors and current bounds for the two curved low modes. -/

noncomputable section

open Filter Matrix QG.ScalarModel QG.ScalarModel.Null Set
open QG.Canonical.Null (Strict)
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b B : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterWaveLow_axisFactor {P : SeedDiamondRawInputs e z τ b}
    (L : SeedMasterLowChart P) {F : QuotientPoint → ℝ}
    (hF : ContDiffOn ℝ ∞ F (L.U ×ˢ L.I)) (m : ℕ) (u : ℝ) (hu : u ∈ L.U) :
    ContDiffAt ℝ 1 (fun q : QuotientPoint => q.2^m * F q / Real.sqrt c.hbar) (u,0) := by
  have hNear := (L.open_u.prod L.open_i).mem_nhds (show (u,0) ∈ L.U ×ˢ L.I from ⟨hu,L.zero_i⟩)
  have hF₁ := (contDiffOn_infty.mp hF 1).contDiffAt hNear
  exact ((contDiffAt_snd.pow m).mul hF₁).div_const _

/-- The two curved low orders of the common signed wave have their literal
marked reads, continuous current factors, and uniform scalar residual bounds. -/
theorem SeedDiamondRawInputs.seedMaster_waveLow
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D B true → ∀ L : SeedMasterLowChart P,
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics) (j : ModeIndex), j.degree < 2 →
        let Y := V.wave true H j
        let n := (order true j : ℝ)
        (∀ r ∈ Ioc 0 D.rim, V.read H j (D.affine r) = Y (0,r)) ∧
        (∃ Y₀ : QuotientPoint → ℝ, (∀ u ∈ L.U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
          ∀ p ∈ L.positive, Y p = p.2 * Y₀ p) ∧
        ∀ p ∈ L.positive, ContDiffAt ℝ 2 Y p ∧
          ∀ (d : QuotientPoint → ℝ), d =ᶠ[𝓝 p] monopoleD P → ∀ M ≥ (1 : ℝ),
            |seedMonopolePotential P p + 2*P.fields.k p/p.2^2| ≤ M →
            |seedMasterPolarPotential P 2 p 1 1 + 12*P.fields.k p/p.2^2| ≤ M →
            (seedMasterResidual d P.fields.k (n*(n+1)) Y p)^2 ≤
              32*M^2*((Y p)^2+(radialSliceDeriv Y p)^2) := by
  intro D hS L J R A hR hA V H j hj Y n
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
    let T (q : QuotientPoint) := q.2*ψ q-g q*(m q/(g q)^2)
    have hYE : Y = fun q => T q / Real.sqrt c.hbar := by
      simp [Y, SeedMasterMove.wave, hScalar, hj₀, T, g, m, ψ, ℓ, w, v, D]
    have hWeight : n*(n+1) = 2 := by norm_num [n, order, hj₀]
    rw [hYE, hWeight]
    obtain ⟨hWave,⟨_,F,_,hF,hFactor⟩,hRead⟩ :=
      P.signedGreen_seedMasterMonopole hχ hz hS L hR hA V H j hj₀
    refine ⟨hRead, ⟨fun q => q.2^1 * F q / Real.sqrt c.hbar,
      seedMasterWaveLow_axisFactor L hF 1,?_⟩,?_⟩
    · intro p hp
      have hT : T p = p.2^2 * F p := (hFactor p hp).2
      change T p / Real.sqrt c.hbar = p.2 * (p.2^1 * F p / Real.sqrt c.hbar)
      rw [hT, pow_one]
      ring
    · intro p hp
      have hT : ContDiffAt ℝ 2 T p := (hWave p hp).2.2.1
      refine ⟨hT.div_const _,?_⟩
      intro d hd M _ hZ _
      exact (seedMasterCurrentScalar_monopole_residual P d T hd hT (hWave p hp).2.2.2.2.2 M hZ).2
  · have hj₁ : j.degree = 1 := by omega
    have ha : angular j = 2 := by norm_num [angular, hj₁]
    let s := seedMasterReadShear D H j v.1
    let U := seedMasterReadShift D H j v.1
    let X := seedMasterReducedH c 2 s ψ
    let m := seedMasterReducedMomentum P 2 s ψ U ℓ w
    let R₀ := seedMasterReducedR U ℓ
    let T := seedMasterTransform P 2 X m
    have hYE : Y = fun q => T q 1 / Real.sqrt c.hbar := by
      simp [Y, SeedMasterMove.wave, hScalar, hj₀, ha, T, X, m, s, U, ψ, ℓ, w, v, D]
    have hWeight : n*(n+1) = 12 := by norm_num [n, order, hj₁]
    rw [hYE, hWeight]
    obtain ⟨hWave,⟨_,_,F,_,_,hF,hFactor⟩,hRead⟩ :=
      P.signedGreen_seedMasterDipole hχ hz hS L hR hA V H j hj₁
    have hFactorT (p : QuotientPoint) (hp : p ∈ L.positive) : T p = ![0,p.2^4 * F p] :=
      (hFactor p hp).2
    refine ⟨hRead, ⟨fun q => q.2^3 * F q / Real.sqrt c.hbar,
      seedMasterWaveLow_axisFactor L hF 3,?_⟩,?_⟩
    · intro p hp
      change T p 1 / Real.sqrt c.hbar = p.2 * (p.2^3 * F p / Real.sqrt c.hbar)
      rw [hFactorT p hp]
      change p.2^4 * F p / Real.sqrt c.hbar = _
      ring
    · intro p hp
      have hW : seedMasterPolarAt P 2 X m R₀ p := (hWave p hp).2.2
      have hT : ContDiffAt ℝ 2 T p := hW.2.1
      refine ⟨((contDiffAt_pi.mp hT) (1 : Fin 2)).div_const _,?_⟩
      intro d hd M hM _ hZ
      have hpChart := L.sub ⟨hp.1,hp.2.1⟩
      have hZero : T p 0 = 0 := by rw [hFactorT p hp]; rfl
      exact (seedMasterCurrentPolar_dipole_residual P X m R₀ d hpChart hp.2.2 hW hd
        (hWave p hp).2.1 hZero M hM hZ).2

end QG.Scalar.Laboratory
