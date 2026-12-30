import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledRotationCoefficients
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterConnection

/-! Exact comparison of the normalized and original polar rotations. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarX seedHighPolarY seedHighPolarW
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedMaster_polar_det from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterDet

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

private theorem seedMaster_scaled_denominator {a : ℝ} (ha : 2 < a) :
    1 - 2*a⁻¹ = (a-2)/a := by
  have ha₀ : a ≠ 0 := by linarith
  field_simp [ha₀]

private theorem seedMaster_scaled_B_relation (E : SeedDiamondRawInputs e z τ b)
    {a : ℝ} (ha : 2 < a) (p : QuotientPoint) :
    polarA c a * seedMasterScaledB E (a⁻¹,p) = a := by
  have ha₀ : 0 < a := by linarith
  have ha₂ : 0 < a-2 := sub_pos.mpr ha
  have hγ := QG.Geometry.gamma_pos c
  unfold polarA seedMasterScaledB
  change Real.sqrt (a*(a-2)/c.gamma) * Real.sqrt (c.gamma/(1-2*a⁻¹)) = a
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg ha₀.le ha₂.le) hγ.le),
    seedMaster_scaled_denominator ha]
  have h : a*(a-2)/c.gamma * (c.gamma/((a-2)/a)) = a^2 := by
    field_simp [hγ.ne',ha₀.ne',ha₂.ne']
  rw [h,Real.sqrt_sq ha₀.le]

/-- The literal gauge columns and momentum read in the two diagonal
scales A r and A of the normalized system. -/
theorem SeedDiamondRawInputs.seedMaster_scaledReads (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hV : E.fields.V p = p.2 * D p) :
    let A := polarA c a
    let q := (a⁻¹,p)
    seedHighPolarX E a p = A*p.2 ∧
      seedHighPolarY E a p = (A*p.2) * seedMasterScaledTheta E q ∧
      monopoleG E p = A * seedMasterScaledZ E q ∧
      seedHighPolarW E a p = (A^2*p.2) * seedMasterScaledW E D q := by
  intro A q
  have ha₀ : 0 < a := by linarith
  have ha₂ : 0 < a-2 := sub_pos.mpr ha
  have hγ := QG.Geometry.gamma_pos c
  have hB : A * seedMasterScaledB E q = a := seedMaster_scaled_B_relation E ha p
  have hA₂ : A^2 = a*(a-2)/c.gamma :=
    Real.sq_sqrt (div_nonneg (mul_nonneg ha₀.le ha₂.le) hγ.le)
  refine ⟨rfl,?_,?_,?_⟩
  · calc
      _ = (A*seedMasterScaledB E q)*p.2^2*radialSliceDeriv E.fields.φ p/2 := by rw [hB]; rfl
      _ = _ := by
        change _ = (A*p.2)*(seedMasterScaledB E q*p.2*radialSliceDeriv E.fields.φ p/2)
        ring
  · have h : a⁻¹*(A*seedMasterScaledB E q) = 1 := by rw [hB,inv_mul_cancel₀ ha₀.ne']
    rw [← one_mul (monopoleG E p),← h]
    change a⁻¹*(A*seedMasterScaledB E q)*(p.2*angularSliceDeriv E.fields.φ p) =
      A*(a⁻¹*(seedMasterScaledB E q*p.2*angularSliceDeriv E.fields.φ p))
    ring
  · unfold seedHighPolarW seedMasterScaledW
    rw [hV,hA₂]
    dsimp only [q,Prod.fst,Prod.snd]
    rw [seedMaster_scaled_denominator ha]
    field_simp [hγ.ne',ha₀.ne',ha₂.ne']
    ring

private theorem seedMaster_scaled_rotationReads (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hV : E.fields.V p = p.2 * D p) :
    let scale := (polarA c a)^2*p.2
    seedHighPolarX E a p * monopoleG E p = scale * seedMasterScaledZ E (a⁻¹,p) ∧
      seedHighPolarW E a p - seedHighPolarY E a p * monopoleG E p =
        scale * seedMasterScaledPivot E D (a⁻¹,p) := by
  intro scale
  obtain ⟨hX,hY,hg,hW⟩ := E.seedMaster_scaledReads D ha hV
  constructor
  · rw [hX,hg]
    dsimp only [scale]
    ring
  · rw [hW,hY,hg]
    dsimp only [seedMasterScaledPivot,scale]
    ring

/-- The normalized determinant removes the square of the product of
the two diagonal gauge scales. -/
theorem SeedDiamondRawInputs.seedMaster_scaledDet_eq (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hV : E.fields.V p = p.2 * D p) :
    (seedHighPolarM E a p).det = ((polarA c a)^2*p.2)^2 * seedMasterScaledDet E D (a⁻¹,p) := by
  obtain ⟨hs,hd⟩ := seedMaster_scaled_rotationReads E D ha hV
  rw [seedHighPolarM,seedMaster_polar_det,← mul_pow,hs,hd,seedMasterScaledDet]
  ring

/-- The coefficient left after taking one inverse angular factor out
of the difference between the principal rotation and the identity. -/
def seedMasterScaledO₁ (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : Block2 :=
  let ζ := seedMasterScaledZFactor E a
  let d := seedMasterScaledPivot E D a
  (seedMasterScaledDet E D a)⁻¹ • !![-2*a.1*ζ^2,-2*ζ*d;2*ζ*d,-2*a.1*ζ^2]

/-- At every invertible physical point the smooth scaled coefficient
reconstructs the actual rotation exactly. -/
theorem SeedDiamondRawInputs.seedMaster_scaledO_eq (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hV : E.fields.V p = p.2 * D p) (hM : IsUnit (seedHighPolarM E a p).det) :
    seedMasterO E a p = 1 + a⁻¹ • seedMasterScaledO₁ E D (a⁻¹,p) := by
  let scale := (polarA c a)^2*p.2
  let ζ := seedMasterScaledZFactor E (a⁻¹,p)
  let Z := seedMasterScaledZ E (a⁻¹,p)
  let d := seedMasterScaledPivot E D (a⁻¹,p)
  let δ := seedMasterScaledDet E D (a⁻¹,p)
  have hNon : scale^2*δ ≠ 0 := E.seedMaster_scaledDet_eq D ha hV ▸ (isUnit_iff_ne_zero.mp hM)
  have hScaleSq := left_ne_zero_of_mul hNon
  have hScaleNZ : scale ≠ 0 := by
    intro hz
    simp [hz] at hScaleSq
  have hδ : d^2 + (a⁻¹*ζ)^2 ≠ 0 := right_ne_zero_of_mul hNon
  have hδdef : δ = d^2 + Z^2 := rfl
  have hZdef : Z = a⁻¹ * ζ := rfl
  have hScale : (scale*Z)^2 + (scale*d)^2 = scale^2*δ := by
    change (scale*Z)^2 + (scale*d)^2 = scale^2*(d^2 + Z^2)
    ring
  obtain ⟨hs,hd⟩ := seedMaster_scaled_rotationReads E D ha hV
  have h := E.seedMaster_O_formula a p hM
  dsimp only at h
  change seedHighPolarX E a p * monopoleG E p = scale*Z at hs
  change seedHighPolarW E a p - seedHighPolarY E a p * monopoleG E p = scale*d at hd
  rw [hs,hd,hScale] at h
  rw [h]
  change (scale^2*δ)⁻¹ •
    (!![(scale*d)^2-(scale*Z)^2,-2*(scale*Z)*(scale*d);
        2*(scale*Z)*(scale*d),(scale*d)^2-(scale*Z)^2] : Block2) =
    1 + a⁻¹ • (δ⁻¹ • (!![-2*a⁻¹*ζ^2,-2*ζ*d;2*ζ*d,-2*a⁻¹*ζ^2] : Block2))
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul]
    norm_num
    rw [hδdef,hZdef]
    generalize a⁻¹ = q at hδ ⊢
    simp only [mul_pow] at hδ ⊢
    field_simp [hScaleNZ,hδ]
  all_goals ring

end QG.Scalar.Laboratory
