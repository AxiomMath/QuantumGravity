import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneCost
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDiagonal

/-! Position of the low leg in (anchor-cubic). Only the term
with two open anchor slots requires an overlap bound. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

local notation "H" => fun j (x : E) => orbitAnchorMass j (frameRep x)
local notation "U" => fun j (x : E) => orbitThirdMass j (frameRep x)

private def threeCosts (j : ℕ) (x y z : E) : ℝ :=
  H j x * H j y * U j z + H j y * H j z * U j x + H j z * H j x * U j y

private theorem three_costs_bound (j : ℕ) (v : Fin 3 → E) :
    orbitPlaneCost j v ≤ 6 * threeCosts j (v 0) (v 1) (v 2) := by
  let d (i k : Fin 3) := if k = i then U j (v k) else H j (v k)
  have hd (i k) : 0 ≤ d i k := ite_nonneg (orbit_third_mass_nonneg _ _) (orbit_anchor_mass_nonneg _ _)
  have he (σ : Equiv.Perm (Fin 3)) :
      H j (v (σ 0)) * H j (v (σ 1)) * U j (v (σ 2)) ≤ threeCosts j (v 0) (v 1) (v 2) := by
    calc
      _ = ∏ k, d (σ 2) k := by
        rw [← Equiv.prod_comp σ,Fin.prod_univ_three]
        norm_num [d]
      _ ≤ ∑ i : Fin 3, ∏ k, d i k :=
        Finset.single_le_sum (f := fun i => ∏ k, d i k)
          (fun i _ => Finset.prod_nonneg fun k _ => hd i k) (Finset.mem_univ _)
      _ = _ := by
        rw [Fin.sum_univ_three]
        simp only [Fin.prod_univ_three]
        norm_num [d,threeCosts]
        ring
  refine (Finset.sum_le_sum (s := Finset.univ) fun σ _ => he σ).trans_eq ?_
  simp [Fintype.card_perm,Nat.factorial]

theorem orbit_cost_same (j : ℕ) (x : E) :
    orbitPlaneCost j (fun _ => x) = 6 * H j x ^ 2 * U j x := by
  simp only [orbitPlaneCost,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num [Nat.factorial]
  ring

theorem orbit_cost_single (j : ℕ) (x v : E) (i : Fin 3) :
    orbitPlaneCost j (orbitSlot x i v) ≤
      6 * (2 * H j v * H j x * U j x + H j x ^ 2 * U j v) := by
  refine (three_costs_bound j _).trans_eq ?_
  fin_cases i <;> norm_num [threeCosts,orbitSlot,Function.update] <;> ring

theorem orbit_cost_double (j : ℕ) (x v w : E) (i k : Fin 3) (hne : k ≠ i) :
    orbitPlaneCost j (Function.update (orbitSlot x i v) k w) ≤
      6 * (H j v * H j w * U j x + H j x * H j w * U j v + H j v * H j x * U j w) := by
  refine (three_costs_bound j _).trans_eq ?_
  fin_cases i <;> fin_cases k <;> first
    | exact (hne rfl).elim
    | norm_num [threeCosts,orbitSlot,Function.update]; ring

end QG.Scalar.Dynamics.Einstein
