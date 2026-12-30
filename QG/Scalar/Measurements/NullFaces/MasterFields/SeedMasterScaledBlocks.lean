import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledBlocksC

/-! Exact scaling of the original polar potential on the positive patch. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedHighPolarM seedHighPolarB₁ from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private seedHighPolarK from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMaster_scaled_polarA_pos from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledBlocksEntries

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_scaled_inverse_middle (Δ M : Block2)
    (hΔ : IsUnit Δ.det) (hM : IsUnit (Δ*M*Δ).det) :
    Δ*(Δ*M*Δ)⁻¹*Δ = M⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  calc
    _ = Δ*(Δ*M*Δ)⁻¹*((Δ*M*Δ)*Δ⁻¹) := by
      rw [Matrix.mul_assoc (Δ*M) Δ Δ⁻¹,Matrix.mul_nonsing_inv Δ hΔ,mul_one]
      noncomm_ring
    _ = Δ*(((Δ*M*Δ)⁻¹*(Δ*M*Δ))*Δ⁻¹) := by noncomm_ring
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hM,one_mul,Matrix.mul_nonsing_inv _ hΔ]

/-- The normalized momentum has the literal scaled determinant also
at q = 0 and the vertex, where the diagonal comparison cannot be inverted. -/
theorem SeedDiamondRawInputs.seedMaster_scaledM_det (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) (p : ℝ × QuotientPoint) :
    (seedMasterScaledM E D p).det = seedMasterScaledDet E D p := by
  simp [seedMasterScaledM,seedMasterScaledDet,seedMasterScaledPivot,Matrix.det_fin_two]
  ring

/-- Multiplication of the literal potential by q r² gives the
normalized blocks in the original field coordinates. -/
theorem SeedDiamondRawInputs.seedMaster_scaledBlocks
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (D : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hp : p ∈ (E.realize hχ hz).patch) (hV : E.fields.V p = p.2 * D p) :
    let q := a⁻¹
    let r := p.2
    let M := seedMasterScaledM E D (q,p)
    let B₁ := seedMasterScaledB₁ E (q,p)
    let K := seedMasterScaledK E D (q,p)
    let C := seedMasterScaledC E D (q,p)
    (q*r^2) • seedMasterPolarPotential E a p =
      (seedMasterO E a p)ᵀ * (K + (2 : ℝ) • (B₁*M⁻¹*C)) := by
  intro q r M B₁ K C
  let Δ := seedMasterScaledDelta c a p
  let N := seedHighPolarM E a p
  have hp' : p ∈ E.U ×ˢ E.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < r := hp.2.2
  have hA := seedMaster_scaled_polarA_pos (c := c) ha
  have hΔ : IsUnit Δ.det := by
    have h : IsUnit ((polarA c a*r)*polarA c a) :=
      (mul_ne_zero (mul_ne_zero hA.ne' hr.ne') hA.ne').isUnit
    simpa [Δ,seedMasterScaledDelta,Fin.prod_univ_two] using h
  have hM : N = Δ*M*Δ := (E.seedMaster_scaledMomentumColumns D ha hV).1
  have hN : IsUnit N.det := (E.seedMaster_det_pos hχ hz ha hp).ne'.isUnit
  have hInv : Δ*N⁻¹*Δ = M⁻¹ := by
    rw [hM] at hN ⊢
    exact seedMaster_scaled_inverse_middle Δ M hΔ hN
  have hB₁ : r • seedHighPolarB₁ E a p = B₁*Δ := E.seedMaster_scaledB₁_eq ha hp' hr
  have hK : (q*r^2) • seedHighPolarK E a p = K := E.seedMaster_scaledK_eq hχ hz D ha hp' hr hV
  have hC : (q*r) • seedHighPolarC₁ E a p = Δ*C := E.seedMaster_scaledC_eq D ha hp' hr hV
  have hProd : (q*r^2) • (seedHighPolarB₁ E a p*(N⁻¹*seedHighPolarC₁ E a p)) = B₁*M⁻¹*C := by
    calc
      _ = (r • seedHighPolarB₁ E a p)*(N⁻¹*((q*r) • seedHighPolarC₁ E a p)) := by
        simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
        congr 1
        ring
      _ = B₁*(Δ*N⁻¹*Δ)*C := by
        rw [hB₁,hC]
        noncomm_ring
      _ = _ := by rw [hInv]
  change (q*r^2) • ((seedMasterO E a p)ᵀ *
    (seedHighPolarK E a p + (2 : ℝ) • (seedHighPolarB₁ E a p*(N⁻¹*seedHighPolarC₁ E a p)))) = _
  rw [← mul_smul_comm,smul_add,hK,smul_comm (q*r^2) (2 : ℝ),hProd]

end QG.Scalar.Laboratory
