import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterShape
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterRegular
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixed
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterClock
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReduced

/-! The first-order system of the actual even reads, including angular degree one. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (polarGauge Bondi)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private radialSliceDeriv radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMasterReducedP₀ from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReducedConstraints

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.seedMaster_reducedRegular
    (P : SeedDiamondRawInputs e z τ b) (a : ℝ) {p : QuotientPoint} (hp : p ∈ P.U ×ˢ P.S)
    {s ψ U ℓ w : QuotientPoint → ℝ}
    (hs : ContDiffAt ℝ 2 s p) (hψ : ContDiffAt ℝ 2 ψ p) (hU : ContDiffAt ℝ 3 U p)
    (hℓ : ContDiffAt ℝ 2 ℓ p) (hw : ContDiffAt ℝ 2 w p) :
    ContDiffAt ℝ 2 (seedMasterReducedH c a s ψ) p ∧
    ContDiffAt ℝ 2 (seedMasterReducedMomentum P a s ψ U ℓ w) p ∧
    ContDiffAt ℝ 2 (seedMasterReducedR U ℓ) p := by
  have hOpen := P.open_u.prod P.open_s
  have hNear := hOpen.mem_nhds hp
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
  have hG : ContDiffAt ℝ 2 (monopoleG P) p :=
    contDiffAt_snd.mul ((contDiffOn_infty.mp hφu 2).contDiffAt hNear)
  have hV : ContDiffAt ℝ 2 P.fields.V p :=
    (contDiffOn_infty.mp P.fields.smooth.2.1 2).contDiffAt hNear
  have hP₀ : ContDiffAt ℝ 2 (seedMasterReducedP₀ P) p :=
    (contDiffAt_const.mul hG).sub (hV.mul ((contDiffOn_infty.mp hφr 2).contDiffAt hNear))
  have hQ : ContDiffAt ℝ 2 (seedMasterReducedQ P U) p :=
    ((contDiffAt_snd.pow 4).mul (radialSliceDeriv_contDiffAt (m := 2) hU)).div
      ((contDiffOn_infty.mp P.fields.smooth.1 2).contDiffAt hNear) (P.fields.k_pos p hp).ne'
  have hX : ContDiffAt ℝ 2 (fun q => polarA c a * (q.2 * s q)) p :=
    contDiffAt_const.mul (contDiffAt_snd.mul hs)
  have hZ : ContDiffAt ℝ 2 (fun q => q.2 * ψ q) p := contDiffAt_snd.mul hψ
  have hU₂ : ContDiffAt ℝ 2 U p := hU.of_le (by decide)
  refine ⟨contDiffAt_pi.mpr ?_,contDiffAt_pi.mpr ?_,contDiffAt_pi.mpr ?_⟩
  · intro i
    fin_cases i
    · exact hX
    · exact hZ
  · intro i
    fin_cases i
    · exact (contDiffAt_const.mul (hQ.add ((contDiffAt_snd.pow 2).mul hℓ))).add
        ((contDiffAt_const.mul contDiffAt_snd).mul hX)
    · exact (hP₀.mul hZ).sub (contDiffAt_const.mul
        ((hw.add ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).mul hU₂)).sub (hV.mul hℓ)))
  · intro i
    fin_cases i
    · exact hU₂.neg
    · exact hℓ

/-- Every positive angular degree of one signed Green displacement solves
the reduced first-order equations, at every point of the open chart. -/
theorem SeedDiamondRawInputs.signedGreen_seedMasterReduced
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {p : QuotientPoint}, p ∈ D.patch → ∀ (H : Harmonics) (j : ModeIndex), 0 < j.degree →
        let a := angular j
        let s := seedMasterReadShear D H j v.1
        let ψ := seedMasterReadScalar D H j v.2
        let U := seedMasterReadShift D H j v.1
        let ℓ := seedMasterReadLapse D H j v.1
        let w := seedMasterReadClock D H j v.1
        let Hraw := seedMasterReducedH c a s ψ
        let n := seedMasterReducedMomentum P a s ψ U ℓ w
        let R₀ := seedMasterReducedR U ℓ
        ContDiffAt ℝ 2 Hraw p ∧ ContDiffAt ℝ 2 n p ∧ ContDiffAt ℝ 2 R₀ p ∧
        seedMasterReducedAt P a Hraw n R₀ p := by
  intro D J R A hR hA ξ v hGauge hBondi p hp H j hj a s ψ U ℓ w Hraw n R₀
  have ha : 2 ≤ a := by
    have h : (1 : ℝ) ≤ j.degree := by exact_mod_cast (show 1 ≤ j.degree from hj)
    dsimp [a,angular]
    nlinarith
  obtain ⟨hs,hψ,hU,hℓ,hw,_⟩ := P.signedGreen_seedMasterRegular hχ hz hR hA hGauge hp H j
  have h₂₃ : (2 : ℕ∞ω) ≤ 3 := by decide
  obtain ⟨hH,hn,hR₀⟩ := P.seedMaster_reducedRegular a ⟨hp.1,hp.2.1⟩
    (hs.of_le h₂₃) (hψ.of_le h₂₃) hU (hℓ.of_le h₂₃) (hw.of_le h₂₃)
  obtain ⟨hScalar,hEven,_⟩ := P.signedGreen_seedMasterShape hχ hz hR hA hGauge hBondi hp H j
  have hClock := P.signedGreen_seedMasterClock hχ hz hR hA hGauge hBondi hp H j
  refine ⟨hH,hn,hR₀,P.seedMaster_reduced hχ hz hp ha (hs.of_le h₂₃) (hψ.of_le h₂₃)
    (hU.of_le h₂₃) (hℓ.of_le h₂₃) (hw.of_le h₂₃) ⟨?_,hScalar⟩
    ⟨P.signedGreen_seedMasterLapse hχ hz hR hA hGauge hBondi hp H j,
      P.signedGreen_seedMasterMixed hχ hz hR hA hGauge hBondi hp H j
        (lt_of_lt_of_le zero_lt_two ha),?_⟩⟩
  · intro ha'
    apply hEven
    by_contra! h
    have he : j.degree = 1 := by omega
    norm_num [a,angular,he] at ha'
  · rw [mul_assoc (P.fields.k p) a (a - 2)]
    exact hClock

end QG.Scalar.Laboratory
