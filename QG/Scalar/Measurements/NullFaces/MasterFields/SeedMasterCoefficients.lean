import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
import QG.Scalar.Measurements.NullFaces.Charts.FacePolarBackSubstitution

/-! Regularity and inverse identities for the literal signed seed coefficients. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarColumns polarEntries from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private facePolarO_data from QG.Scalar.Measurements.NullFaces.Charts.FacePolarBackSubstitution

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedMasterP (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (q : QuotientPoint) : Block2 :=
  facePolarP (seedHighPolarM E a q) (seedHighPolarB E a q)

def seedMasterO (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (q : QuotientPoint) : Block2 :=
  facePolarO (seedHighPolarM E a q) (seedHighPolarB E a q)

private theorem seedMaster_block_contDiffAt {F : QuotientPoint → Block2}
    {p : QuotientPoint} {m : ℕ∞ω}
    (hF : ∀ i j, ContDiffAt ℝ m (fun q => F q i j) p) : ContDiffAt ℝ m F p := by
  let A : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact A.contDiff.contDiffAt.comp p (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hF i))

/-- The original momentum matrix and gauge columns are smooth on the
signed chart, including across radius zero. -/
theorem SeedDiamondRawInputs.seedMaster_momentumColumns_contDiffAt
    (E : SeedDiamondRawInputs e z τ b) (a : ℝ) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (m : ℕ) :
    ContDiffAt ℝ m (seedHighPolarM E a) p ∧ ContDiffAt ℝ m (seedHighPolarB E a) p := by
  have hO := E.open_u.prod E.open_s
  have hNear := hO.mem_nhds hp
  have hm : (m : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hO E.fields.smooth.2.2
  have hF := (hφr.contDiffAt hNear).of_le hm
  have hK := (E.fields.smooth.1.contDiffAt hNear).of_le hm
  have hV := (E.fields.smooth.2.1.contDiffAt hNear).of_le hm
  have hG : ContDiffAt ℝ m (monopoleG E) p :=
    contDiffAt_snd.mul ((hφu.contDiffAt hNear).of_le hm)
  have hX : ContDiffAt ℝ m (seedHighPolarX E a) p := contDiffAt_const.mul contDiffAt_snd
  have hY : ContDiffAt ℝ m (seedHighPolarY E a) p :=
    ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).mul hF).div_const 2
  have hW : ContDiffAt ℝ m (seedHighPolarW E a) p :=
    (contDiffAt_const.mul (((contDiffAt_const.mul contDiffAt_snd).mul hK).sub
      (contDiffAt_const.mul hV))).add
      (((contDiffAt_const.mul hV).mul (contDiffAt_snd.pow 2)).mul (hF.pow 2))
  constructor
  · apply seedMaster_block_contDiffAt
    intro i j
    fin_cases i <;> fin_cases j
    · exact (hX.pow 2).add (hY.pow 2)
    · exact hW
    · exact (((contDiffAt_const.mul hY).mul hG).sub hW)
    · exact hG.pow 2
  · apply seedMaster_block_contDiffAt
    intro i j
    fin_cases i <;> fin_cases j
    · exact hX
    · exact contDiffAt_const
    · exact hY
    · exact hG

private theorem seedMaster_matrixInverse_contDiffAt {F : QuotientPoint → Block2}
    {p : QuotientPoint} {m : ℕ∞ω} (hF : ContDiffAt ℝ m F p) (hDet : IsUnit (F p).det) :
    ContDiffAt ℝ m (fun q => (F q)⁻¹) p := by
  obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hDet
  have hInv := contDiffAt_ringInverse (𝕜 := ℝ) (n := m) u
  rw [hu] at hInv
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hInv.fun_comp p hF

/-- The inverse and both principal coefficients are smooth wherever
the original momentum matrix is invertible. -/
theorem SeedDiamondRawInputs.seedMaster_inverse_contDiffAt
    (E : SeedDiamondRawInputs e z τ b) (a : ℝ) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hM : IsUnit (seedHighPolarM E a p).det) (m : ℕ) :
    ContDiffAt ℝ m (fun q => (seedHighPolarM E a q)⁻¹) p ∧
    ContDiffAt ℝ m (seedMasterP E a) p ∧ ContDiffAt ℝ m (seedMasterO E a) p := by
  obtain ⟨hMs,hBs⟩ := E.seedMaster_momentumColumns_contDiffAt a hp m
  let tr : Block2 ≃L[ℝ] Block2 := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hMt : ContDiffAt ℝ m (fun q => (seedHighPolarM E a q)ᵀ) p :=
    tr.contDiff.contDiffAt.comp p hMs
  have hBt : ContDiffAt ℝ m (fun q => (seedHighPolarB E a q)ᵀ) p :=
    tr.contDiff.contDiffAt.comp p hBs
  have hMtDet : IsUnit (seedHighPolarM E a p)ᵀ.det := by simpa using hM
  have hIt := seedMaster_matrixInverse_contDiffAt hMt hMtDet
  have hP : ContDiffAt ℝ m (seedMasterP E a) p := by
    change ContDiffAt ℝ m
      (fun q => -((2 : ℕ) • (seedHighPolarM E a q)ᵀ⁻¹ * (seedHighPolarB E a q)ᵀ)) p
    simp_rw [two_nsmul]
    exact ((hIt.add hIt).mul hBt).neg
  exact ⟨seedMaster_matrixInverse_contDiffAt hMs hM,hP,contDiffAt_const.add (hBs.mul hP)⟩

/-- The Gram identity of the literal momentum matrix supplies the two
back-substitution identities and orthogonality of the principal coefficient. -/
theorem SeedDiamondRawInputs.seedMaster_O_data
    (E : SeedDiamondRawInputs e z τ b) (a : ℝ) (p : QuotientPoint)
    (hM : IsUnit (seedHighPolarM E a p).det) :
    let M := seedHighPolarM E a p
    let B := seedHighPolarB E a p
    let P := seedMasterP E a p
    let O := seedMasterO E a p
    Mᵀ*P = -(2 • Bᵀ) ∧ M*P = 2 • (Bᵀ*O) ∧ Oᵀ*O = 1 := by
  intro M B P O
  apply facePolarO_data M B hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M,B,seedHighPolarM,seedHighPolarB,polarEntries,polarColumns,
      Matrix.mul_apply,Fin.sum_univ_two]
  all_goals ring

end QG.Scalar.Laboratory
