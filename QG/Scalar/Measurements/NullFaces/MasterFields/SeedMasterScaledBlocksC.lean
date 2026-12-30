import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledBlocksEntries

/-! Entrywise normalization of the literal mixed polar coefficient C₁. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD monopoleG monopoleS from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarB₁ seedHighPolarX seedHighPolarY
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarD₁ seedHighPolarS from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarConstraintJets
open private seedHighPolarBu seedHighPolarBu_eq from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarMixedGauge
open private seedMaster_scaledB_eq_div seedMaster_scaledGammaA seedMaster_scaled_polarA_pos
  seedMaster_scaledG_u from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledBlocksEntries

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedMasterScaledC (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : Block2 :=
  let q := a.1
  let p := a.2
  let r := p.2
  let b := seedMasterScaledB E a
  let θ := seedMasterScaledTheta E a
  let z := seedMasterScaledZ E a
  let w := seedMasterScaledW E D a
  let F := radialSliceDeriv E.fields.φ
  let G := angularSliceDeriv E.fields.φ
  let k := E.fields.k p
  let d := D p
  !![-k+q*d,
    (1-2*q)*w*θ - q*r^2*(b*angularSliceDeriv F p) +
      q*d*(2*θ+r^2*(b*radialSliceDeriv F p/2)) -
      k*θ + (1-c.gamma*r^2*(F p)^2/4)*z;
    -q*k*d,
    (1-2*q)*θ*z^2 - 2*q^2*r^2*(b*angularSliceDeriv G p) +
      q*d*(k*θ+z+q*r^2*(b*radialSliceDeriv G p)) -
      2*q*k*d*θ + (k-q*c.gamma*r^2*G p*F p+2*q*r*(angularSliceDeriv E.fields.k p/k))*z]

/-- The normalized mixed block, obtained from the four terms in the
original C₁ with the same diagonal scales as the other blocks. -/
theorem SeedDiamondRawInputs.seedMaster_scaledC_eq (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hp : p ∈ E.U ×ˢ E.S) (hr : 0 < p.2) (hV : E.fields.V p = p.2 * D p) :
    (a⁻¹*p.2) • seedHighPolarC₁ E a p = seedMasterScaledDelta c a p * seedMasterScaledC E D (a⁻¹,p) := by
  let q := a⁻¹
  let r := p.2
  let A := polarA c a
  let b := seedMasterScaledB E (q,p)
  let θ := seedMasterScaledTheta E (q,p)
  let F := radialSliceDeriv E.fields.φ
  let G := angularSliceDeriv E.fields.φ
  let k := E.fields.k p
  let d := D p
  let Δ := seedMasterScaledDelta c a p
  let M := seedMasterScaledM E D (q,p)
  let B := seedMasterScaledColumns E (q,p)
  let B₁ := seedMasterScaledB₁ E (q,p)
  let D₁ := seedHighPolarD₁ E p
  let G₁ := (D₁*seedHighPolarB E a p - seedHighPolarS E a p)ᵀ
  let D₁bar : Block2 := !![0,0;0,(1-2*q)*θ]
  let Ubar : Block2 := !![0,0;q*r^2*b*angularSliceDeriv F p/2,q^2*r^2*b*angularSliceDeriv G p]
  let G₁bar : Block2 := !![k/2,(c.gamma*r^2*(F p)^2/4-1)/2;
    q*k*d,q*c.gamma*r^2*G p*F p/2-k/2-q*r*(angularSliceDeriv E.fields.k p/k)]
  have ha₀ : a ≠ 0 := by linarith
  have hA : polarA c a ≠ 0 := (seedMaster_scaled_polarA_pos (c := c) ha).ne'
  have hk : E.fields.k p ≠ 0 := (E.fields.k_pos p hp).ne'
  have hb : b = a/A := seedMaster_scaledB_eq_div E ha p
  have hSpeed : monopoleD E p = d := by rw [monopoleD,hV,mul_div_cancel_left₀ _ hr.ne']
  have hΔT : Δᵀ = Δ := diagonal_transpose _
  obtain ⟨hM,hB⟩ := E.seedMaster_scaledMomentumColumns D ha hV
  change seedHighPolarM E a p = Δ*M*Δ at hM
  change seedHighPolarB E a p = B*Δ at hB
  have hB₁ : r • seedHighPolarB₁ E a p = B₁*Δ := E.seedMaster_scaledB₁_eq ha hp hr
  have hDiag : (q*r) • (Δ*D₁) = D₁bar := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Δ,seedMasterScaledDelta,D₁,D₁bar,seedHighPolarD₁]
    · simp [Δ,seedMasterScaledDelta,D₁,D₁bar,seedHighPolarD₁]
    · simp [Δ,seedMasterScaledDelta,D₁,D₁bar,seedHighPolarD₁]
    · simp [Δ,seedMasterScaledDelta,D₁,D₁bar,seedHighPolarD₁,smul_eq_mul]
      change q*r*(A*(c.gamma*F p/2)) = (1-2*q)*θ
      calc
        _ = (q*c.gamma*A)*(r*F p/2) := by ring
        _ = _ := by
          rw [show q*c.gamma*A = (1-2*q)*b from seedMaster_scaledGammaA E ha p]
          change _ = (1-2*q)*(b*r*F p/2)
          ring
  have hU : (q*r) • seedHighPolarBu E a p = Ubar*Δ := by
    rw [seedHighPolarBu_eq E a hp,seedMaster_scaledG_u E hp]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [Δ,seedMasterScaledDelta,Ubar,hb,q,r,A,F,G,smul_eq_mul]
    all_goals field_simp [ha₀,hA]
  have hRawG₁ : G₁ = !![a*k/(2*r),a*(c.gamma*r^2*(F p)^2/4-1)/2;
      k*d/r^2,c.gamma*r*G p*F p/2-angularSliceDeriv E.fields.k p/k-a*k/(2*r)] := by
    dsimp only [G₁,D₁]
    unfold seedHighPolarD₁ seedHighPolarS
    rw [hSpeed]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp only [seedHighPolarB,polarColumns,seedHighPolarX,seedHighPolarY,monopoleG,monopoleS,
        Matrix.sub_apply,Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one,r,k,F,G]
      norm_num
    all_goals field_simp [hr.ne',hk]
    all_goals ring
  have hG : (q*r) • (G₁*Δ) = Δ*G₁bar := by
    rw [hRawG₁]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp only [Δ,seedMasterScaledDelta,G₁bar,Matrix.smul_apply,Matrix.diagonal_mul,
        Matrix.mul_diagonal,Matrix.of_apply,
        smul_eq_mul,q,r,k,F,G]
      norm_num
    all_goals field_simp [ha₀,hr.ne',hk]
    all_goals ring
  have hMD : (q*r) • (seedHighPolarM E a p*D₁) = Δ*(M*D₁bar) := by
    rw [hM,← hDiag]
    simp only [mul_assoc,mul_smul_comm]
  have hUt : (q*r) • (seedHighPolarBu E a p)ᵀ = Δ*Ubarᵀ := by
    rw [← transpose_smul,hU,transpose_mul,hΔT]
  have hBt : r • (seedHighPolarB₁ E a p)ᵀ = Δ*B₁ᵀ := by
    rw [← transpose_smul,hB₁,transpose_mul,hΔT]
  have hDB : (q*r) • (d • (seedHighPolarB₁ E a p)ᵀ) = Δ*((q*d) • B₁ᵀ) := by
    rw [mul_smul_comm,← hBt,smul_smul,smul_smul]
    congr 1
    ring
  have hGB : (q*r) • (G₁*(seedHighPolarB E a p)ᵀ) = Δ*(G₁bar*Bᵀ) := by
    rw [hB,transpose_mul,hΔT,← mul_assoc,← smul_mul_assoc,hG,mul_assoc]
  have hC : M*D₁bar-Ubarᵀ-Ubarᵀ+(q*d) • B₁ᵀ-G₁bar*Bᵀ-G₁bar*Bᵀ = seedMasterScaledC E D (q,p) := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp only [M,D₁bar,Ubar,B₁,B,G₁bar,seedMasterScaledM,seedMasterScaledB₁,
        seedMasterScaledColumns,seedMasterScaledC,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
        Matrix.transpose_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one,smul_eq_mul]
      norm_num [θ,r,b,F,G,k,d]
    all_goals ring
  change (q*r) •
      (seedHighPolarM E a p*D₁-(seedHighPolarBu E a p)ᵀ-(seedHighPolarBu E a p)ᵀ+
        monopoleD E p • (seedHighPolarB₁ E a p)ᵀ-G₁*(seedHighPolarB E a p)ᵀ-G₁*(seedHighPolarB E a p)ᵀ)
    = Δ*seedMasterScaledC E D (q,p)
  rw [hSpeed,← hC]
  simp only [smul_add,smul_sub,hMD,hUt,hDB,hGB]
  noncomm_ring

end QG.Scalar.Laboratory
