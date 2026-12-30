import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

/-! Regular vertex factors of the original reduced fields and momenta. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv radialSliceDeriv_contDiffAt
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMasterAxis_duo_contDiffAt {p : QuotientPoint} {F G : QuotientPoint → ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hG : ContDiffAt ℝ 1 G p) :
    ContDiffAt ℝ 1 (fun q => (![F q,G q] : Duo)) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hF
  · exact hG

/-- The metric and scalar axis factors give the vertex orders of the reduced
shape and momentum, and the regular extension of the orbit source. -/
theorem SeedDiamondRawInputs.seedMaster_axisMomentum
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) (d : QuotientPoint → ℝ)
    (hd : ∀ u ∈ P.U, ContDiffAt ℝ 2 d (u,0) ∧ d (u,0) = 1) :
    let D := P.realize hχ hz
    (∀ p ∈ D.patch, D.V p = p.2 * d p) →
    ∀ (s ψ U ℓ w : QuotientPoint → ℝ) (X f W L C : QuotientPoint → ℝ),
      (∀ u ∈ P.U, ContDiffAt ℝ 2 X (u,0) ∧ ContDiffAt ℝ 2 f (u,0) ∧
        ContDiffAt ℝ 2 W (u,0) ∧ ContDiffAt ℝ 2 L (u,0) ∧ ContDiffAt ℝ 2 C (u,0)) →
      (∀ q ∈ D.patch, s q = q.2^2 * X q ∧ ψ q = q.2 * f q ∧
        U q = q.2 * W q ∧ ℓ q = q.2^2 * L q ∧ w q = q.2^3 * C q - D.V q * ℓ q) →
      ∃ H₀ n₀ Rext : QuotientPoint → Duo,
        (∀ u ∈ P.U, ContDiffAt ℝ 1 H₀ (u,0) ∧ ContDiffAt ℝ 1 n₀ (u,0) ∧ ContDiffAt ℝ 1 Rext (u,0)) ∧
        ∀ p ∈ D.patch,
          seedMasterReducedH c a s ψ p = p.2^2 • H₀ p ∧
          seedMasterReducedMomentum P a s ψ U ℓ w p = p.2^3 • n₀ p ∧
          seedMasterReducedR U ℓ p = Rext p := by
  intro D hV s ψ U ℓ w X f W L C h₀ he
  let A := polarA c a
  let shape (q : QuotientPoint) := A * (q.2 * X q)
  let H₀ (q : QuotientPoint) : Duo := ![shape q,f q]
  let Uext (q : QuotientPoint) := q.2 * W q
  let Lext (q : QuotientPoint) := q.2^2 * L q
  let Rext := seedMasterReducedR Uext Lext
  let Q₀ (q : QuotientPoint) := q.2 * (radialSliceDeriv Uext q / P.fields.k q)
  let P₀ (q : QuotientPoint) :=
    2 * angularSliceDeriv P.fields.φ q - d q * radialSliceDeriv P.fields.φ q
  let n₀ (q : QuotientPoint) : Duo :=
    ![a / c.gamma * (Q₀ q + q.2 * L q) + A * shape q,
      P₀ q * f q - (2 / c.gamma) * (C q + a * W q - 2 * d q * L q)]
  refine ⟨H₀,n₀,Rext,?_,?_⟩
  · intro u hu
    have hp : (u,(0 : ℝ)) ∈ P.U ×ˢ P.S := ⟨hu,P.arc ⟨le_rfl,P.rim_pos.le⟩⟩
    have hOpen := P.open_u.prod P.open_s
    have hN := hOpen.mem_nhds hp
    obtain ⟨hX,hf,hW,hL,hC⟩ := h₀ u hu
    have hr : ContDiffAt ℝ 1 (Prod.snd : QuotientPoint → ℝ) (u,0) := contDiffAt_snd
    have hX₁ : ContDiffAt ℝ 1 X (u,0) := hX.of_le (by decide)
    have hW₁ : ContDiffAt ℝ 1 W (u,0) := hW.of_le (by decide)
    have hL₁ : ContDiffAt ℝ 1 L (u,0) := hL.of_le (by decide)
    have hC₁ : ContDiffAt ℝ 1 C (u,0) := hC.of_le (by decide)
    have hf₁ : ContDiffAt ℝ 1 f (u,0) := hf.of_le (by decide)
    have hd₁ : ContDiffAt ℝ 1 d (u,0) := (hd u hu).1.of_le (by decide)
    have hShape : ContDiffAt ℝ 1 shape (u,0) := contDiffAt_const.mul (hr.mul hX₁)
    have hUext : ContDiffAt ℝ 2 Uext (u,0) := contDiffAt_snd.mul hW
    have hQ₀ : ContDiffAt ℝ 1 Q₀ (u,0) :=
      hr.mul ((radialSliceDeriv_contDiffAt (m := 1) hUext).div
        ((contDiffOn_infty.mp P.fields.smooth.1 1).contDiffAt hN) (P.fields.k_pos _ hp).ne')
    obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
    have hP₀ : ContDiffAt ℝ 1 P₀ (u,0) :=
      (contDiffAt_const.mul ((contDiffOn_infty.mp hφu 1).contDiffAt hN)).sub
        (hd₁.mul ((contDiffOn_infty.mp hφr 1).contDiffAt hN))
    refine ⟨seedMasterAxis_duo_contDiffAt hShape hf₁, ?_, ?_⟩
    · unfold n₀
      apply seedMasterAxis_duo_contDiffAt <;> fun_prop
    · exact seedMasterAxis_duo_contDiffAt (hr.mul hW₁).neg ((hr.pow 2).mul hL₁)
  · intro p hp
    obtain ⟨hs,hψ,hU,hℓ,hw⟩ := he p hp
    have hVp : P.fields.V p = p.2 * d p := hV p hp
    have hw' : w p = p.2^3 * C p - P.fields.V p * ℓ p := hw
    have hNear : ∀ᶠ t in 𝓝 p.2, (p.1,t) ∈ D.patch :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (D.chart.1.mem_nhds hp)
    have hGerm : (fun t => U (p.1,t)) =ᶠ[𝓝 p.2] fun t => Uext (p.1,t) :=
      hNear.mono fun t ht => (he (p.1,t) ht).2.2.1
    have hDeriv : radialSliceDeriv U p = radialSliceDeriv Uext p := hGerm.deriv_eq
    have hQ : seedMasterReducedQ P U p = p.2^3 * Q₀ p := by
      unfold seedMasterReducedQ Q₀
      rw [hDeriv]
      simp only [div_eq_mul_inv]
      ring
    have hP₀ : seedMasterReducedP₀ P p = p.2 * P₀ p := by
      unfold seedMasterReducedP₀ monopoleG P₀
      rw [hVp]
      ring
    have hH : seedMasterReducedH c a s ψ p = p.2^2 • H₀ p := by
      funext i
      fin_cases i <;> simp [seedMasterReducedH,H₀,shape,A,hs,hψ] <;> ring
    refine ⟨hH, ?_, ?_⟩
    · funext i
      fin_cases i <;>
        simp [seedMasterReducedMomentum,n₀,H₀,A,hH,hQ,hP₀,hw',hVp,hℓ,hU] <;> ring
    · unfold Rext seedMasterReducedR
      rw [hU,hℓ]

end QG.Scalar.Laboratory
