import QG.Scalar.Laboratory.Controls.LabCutoffLowWait
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostCore
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! The part changed by a signed wait is confined to the addressed
energy and number bands, including for an unbounded incoming packet. -/

noncomputable section

open Set MeasureTheory NormedSpace ContinuousLinearMap

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition Spectral
open QG.Scalar.Laboratory.LabTriangle.PositionPacket
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {j N : ℕ} {ε : ℝ}

local instance waitIncrementAlgebra (H : Hilbert) : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

theorem finiteCount_moved {v : x.H.E} (hv : finiteCount x N v)
    (B : Triangle) (L : ℝ) (X : Forty) :
    finiteCount x N (moved x B L X v) := by
  let a : Four := (0, (L * c.length) • X 0)
  let u := x.F.boost (B.pose X) v
  have hu : finiteCount x N u := Scattering.finiteCount_boost (B.pose X) hv
  apply (Scattering.finiteCount_iff N _).mpr
  intro n hn
  filter_upwards [fock_charge_bounded_wave x.F (charBB c.hbar a) u n,
    (Scattering.finiteCount_iff N u).mp hu n hn] with k he hk
  change x.F.wave n (x.F.charge.bounded (character c.hbar a) u) k = (0 : Spins n → ℂ)
  change x.F.wave n u k = (0 : Spins n → ℂ) at hk
  rw [he, hk, smul_zero]

private theorem waitIncrement_fixed (U : Canonical.Timing.StockBand A j ε)
    (X : Forty) (a : ℝ) (v : x.H.E) (P : Op x.H)
    (h : ∀ u, P (moved x U.B (physicalS j) X (U.d u)) = moved x U.B (physicalS j) X (U.d u)) :
    P (Canonical.Timing.lowWait U X a v - v) = Canonical.Timing.lowWait U X a v - v := by
  let V := moved x U.B (physicalS j) X
  let K := V * U.d * V.adjoint
  let z : ℂ := -Complex.I * (a / physicalS j * U.B.ζ (gram X) : ℝ)
  have hs : SemiconjBy (1 - P) (z • K) (0 : Op x.H) := by
    change (1 - P) * (z • K) = 0 * (1 - P)
    rw [zero_mul, mul_smul_comm, sub_mul, one_mul]
    have hp : P * K = K := ContinuousLinearMap.ext fun u => h (V.adjoint u)
    rw [hp, sub_self, smul_zero]
  have he := hs.exp_right.eq
  rw [exp_zero, one_mul, sub_mul, one_mul] at he
  have hv := DFunLike.congr_fun he v
  change exp (z • K) v - P (exp (z • K) v) = v - P v at hv
  change P (exp (z • K) v - v) = exp (z • K) v - v
  rw [map_sub]
  calc
    _ = exp (z • K) v - v - ((exp (z • K) v - P (exp (z • K) v)) - (v - P v)) := by abel
    _ = _ := by rw [hv, sub_self, sub_zero]

theorem lowWait_increment_cuts (U : Canonical.Timing.StockBand A j ε) {D : ℝ}
    (hD : ∀ v, x.F.energy.P (Iic D) (U.d v) = U.d v)
    (hN : ∀ v, finiteCount x N (U.d v)) (X : Forty) (a : ℝ) (v : x.H.E) :
    let u := Canonical.Timing.lowWait U X a v - v
    x.F.energy.P (Iic D) u = u ∧ finiteCount x N u := by
  refine ⟨waitIncrement_fixed U X a v _ ?_,
    waitIncrement_fixed U X a v _ fun u => finiteCount_moved (hN u) _ _ _⟩
  intro u
  have h := DFunLike.congr_fun (energyCutoff_commute_moved x D U.B (physicalS j) X).eq (U.d u)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hD] at h
  exact h

end QG.Scalar.Measurements.Laboratory
