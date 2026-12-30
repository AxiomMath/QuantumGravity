import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledAlgebra
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledBlocks

/-! Joint division of the actual signed polar coefficient after the centrifugal shift. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedMasterScaledNumerator from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledNumerator
open private seedMaster_scaled_cancellation seedMaster_scaled_columns
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledAlgebra

set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def seedMasterScaledPhysical (P : SeedDiamondRawInputs e z τ b)
    (D f : QuotientPoint → ℝ) (x : ℝ × QuotientPoint) : Block2 :=
  let q := x.1
  let p := x.2
  let r := p.2
  let k := P.fields.k p
  let d := D p
  let F := radialSliceDeriv P.fields.φ
  let G := angularSliceDeriv P.fields.φ
  let β := seedMasterScaledB P x
  let t := β * F p / 2
  let u := β * G p
  let θ := r*t
  let Z := q*r*u
  let h := (3*f p+c.gamma*d*(F p)^2/4)/(1-2*q)
  let L := β * radialSliceDeriv F p / 2
  let N := β * radialSliceDeriv G p
  let v := -f p+c.gamma*(2*G p-d*F p)*(r*radialSliceDeriv F p+F p)/2
  let w := ((1-2*q)*h-2*f p)*θ-β*angularSliceDeriv F p+d*L-c.gamma*(F p)^2/4*r*u
  let m := (1-2*q)*θ*Z*u-2*q*r*(β*angularSliceDeriv G p)+d*(k*t+q*u+q*r*N) -
    2*k*d*t+(k-q*c.gamma*r^2*G p*F p+2*q*r*(angularSliceDeriv P.fields.k p/k))*u
  seedMasterScaledNumerator q r k d t u h (f p) L N w m v

private theorem seedMaster_scaled_rotation_clear (P : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) (x : ℝ × QuotientPoint)
    (hδ : seedMasterScaledDet P D x ≠ 0) :
    let δ := seedMasterScaledDet P D x
    let Z := seedMasterScaledZ P x
    let d := seedMasterScaledPivot P D x
    δ • (1 + x.1 • seedMasterScaledO₁ P D x) =
      !![δ-2*Z^2,-2*Z*d;2*Z*d,δ-2*Z^2] := by
  intro δ Z d
  rw [smul_add,smul_comm δ x.1,seedMasterScaledO₁,smul_inv_smul₀ hδ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul,Z,seedMasterScaledZ,d] <;> ring

private theorem SeedDiamondRawInputs.seedMaster_scaledPhysical_eq
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (D f : QuotientPoint → ℝ) {a : ℝ} (ha : 2 < a) {p : QuotientPoint}
    (hp : p ∈ (P.realize hχ hz).patch) (hV : P.fields.V p = p.2 * D p)
    (hD : P.fields.k p - D p = p.2^2*f p) (hDet : seedMasterScaledDet P D (a⁻¹,p) ≠ 0) :
    seedMasterPolarPotential P a p + (a*P.fields.k p/p.2^2) • (1:Block2) =
      (seedMasterScaledDet P D (a⁻¹,p))⁻¹ •
        ((seedMasterO P a p)ᵀ * seedMasterScaledPhysical P D f (a⁻¹,p)) := by
  let q := a⁻¹
  let r := p.2
  let k := P.fields.k p
  let d := D p
  let F := radialSliceDeriv P.fields.φ
  let G := angularSliceDeriv P.fields.φ
  let β := seedMasterScaledB P (q,p)
  let t := β * F p / 2
  let u := β * G p
  let θ := r*t
  let Z := q*r*u
  let h := (3*f p+c.gamma*d*(F p)^2/4)/(1-2*q)
  let L := β * radialSliceDeriv F p / 2
  let N := β * radialSliceDeriv G p
  let v := -f p+c.gamma*(2*G p-d*F p)*(r*radialSliceDeriv F p+F p)/2
  let w := ((1-2*q)*h-2*f p)*θ-β*angularSliceDeriv F p+d*L-c.gamma*(F p)^2/4*r*u
  let m := (1-2*q)*θ*Z*u-2*q*r*(β*angularSliceDeriv G p)+d*(k*t+q*u+q*r*N) -
    2*k*d*t+(k-q*c.gamma*r^2*G p*F p+2*q*r*(angularSliceDeriv P.fields.k p/k))*u
  let W := k+q*r^2*h
  let δ := (W-θ*Z)^2+Z^2
  have ht : seedMasterScaledTheta P (q,p) = θ := by
    change β*r*F p/2 = r*(β*F p/2)
    ring
  have hZ : seedMasterScaledZ P (q,p) = Z := by
    change q*(β*r*G p) = q*r*(β*G p)
    ring
  have hW : seedMasterScaledW P D (q,p) = W := by
    change k + q*(3*(k-d)+c.gamma*d*r^2*(F p)^2/4)/(1-2*q) = W
    rw [show k-d = r^2*f p from hD]
    dsimp only [W,h]
    ring
  have hd : seedMasterScaledPivot P D (q,p) = W-θ*Z := by
    rw [seedMasterScaledPivot,hW,ht,hZ]
  have hδ : seedMasterScaledDet P D (q,p) = δ := by
    rw [seedMasterScaledDet,hd,hZ]
  have hM := (P.seedMaster_det_pos hχ hz ha hp).ne'.isUnit
  have hO := seedMaster_scaled_rotation_clear P D (q,p) hDet
  dsimp only at hO
  rw [← P.seedMaster_scaledO_eq D ha hV hM,hδ,hZ,hd] at hO
  have hOrth := (P.seedMaster_O_data a p hM).2.2
  have hδ₀ : δ ≠ 0 := hδ ▸ hDet
  rw [hδ]
  refine seedMaster_scaled_cancellation a r k d t u h (f p) L N w m v
    (seedMasterO P a p) (seedMasterPolarPotential P a p) (by linarith) hp.2.2.ne'
    hD hOrth hδ₀ hO ?_
  obtain ⟨h₁,h₂⟩ := seedMaster_scaled_columns q r k d t u h (f p) L N
    (angularSliceDeriv F p) (angularSliceDeriv G p) (F p) (G p) c.gamma β
    (angularSliceDeriv P.fields.k p / k) hD
  have hK : -k-q*(k-d)+q*r^2*(c.gamma*(2*G p-d*F p)*(r*radialSliceDeriv F p+F p)/2) =
      -k+q*r^2*v := by
    rw [show k-d = r^2*f p from hD]
    dsimp only [v]
    ring
  have hEq := P.seedMaster_scaledBlocks hχ hz D ha hp hV
  dsimp only [seedMasterScaledK,seedMasterScaledB₁,seedMasterScaledM,seedMasterScaledC] at hEq
  rw [ht,hZ,hW,hK,h₁,h₂] at hEq
  exact hEq

end QG.Scalar.Laboratory
