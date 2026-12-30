import QG.Scalar.Measurements.Stations.Pulses.StationMomentCCR
import QG.Scalar.Measurements.Stations.Pulses.StationPortAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NoncommRing

/-! Commutators of uncentred quadratics on the algebraic joint number core. -/

noncomputable section
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H K : Hilbert}

def stationMomentRaw (R : ι × Bool → Module.End ℂ H.E)
    (M : Matrix (ι × Bool) (ι × Bool) ℝ) : Module.End ℂ H.E :=
  ∑ i, ∑ j, (M i j : ℂ) • (R i * R j)

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem stationMomentBracket_mul_left {A : Type} [Ring A] (a b c : A) :
    ⁅a*b,c⁆ = a * ⁅b,c⁆ + ⁅a,c⁆ * b := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem stationMomentBracket_mul_right {A : Type} [Ring A] (a b c : A) :
    ⁅a,b*c⁆ = ⁅a,b⁆ * c + b * ⁅a,c⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem stationMomentBracket_contract_left {A : Type} [AddCommMonoid A] [Module ℂ A]
    (C D : Matrix (ι × Bool) (ι × Bool) ℝ) (F : (ι × Bool) → (ι × Bool) → A) :
    (∑ i, ∑ j, (D i j : ℂ) • ∑ k, (C k i : ℂ) • F k j) =
      ∑ k, ∑ j, ((C * D) k j : ℂ) • F k j := by
  simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  calc
    _ = ∑ i, ∑ k, ∑ j, ((C k i : ℂ) * (D i j : ℂ)) • F k j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [mul_comm (D i _ : ℂ)]
    _ = ∑ k, ∑ i, ∑ j, ((C k i : ℂ) * (D i j : ℂ)) • F k j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem stationMomentBracket_contract_right {A : Type} [AddCommMonoid A] [Module ℂ A]
    (C D : Matrix (ι × Bool) (ι × Bool) ℝ) (F : (ι × Bool) → (ι × Bool) → A) :
    (∑ i, ∑ j, (D i j : ℂ) • ∑ k, (C k j : ℂ) • F i k) =
      ∑ i, ∑ k, ((D * Cᵀ) i k : ℂ) • F i k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem stationMomentBracket_algebra {A : Type} [Ring A] [Algebra ℂ A]
    (R : ι × Bool → A)
    (hR : ∀ i j, ⁅R i,R j⁆ = (2*Complex.I*(symplecticMatrix ι i j : ℂ)) • (1 : A))
    (M N : Matrix (ι × Bool) (ι × Bool) ℝ) (hM : Mᵀ = M) :
    let Q := fun (P : Matrix (ι × Bool) (ι × Bool) ℝ) => ∑ i, ∑ j, (P i j : ℂ) • (R i * R j)
    let J := symplecticMatrix ι
    (∀ j, ⁅Q M,R j⁆ = (4*Complex.I) • (∑ i, ((M*J) i j : ℂ) • R i)) ∧
    ⁅Q M,Q N⁆ = (4*Complex.I) • Q (M*J*N - N*J*M) := by
  let Q := fun (P : Matrix (ι × Bool) (ι × Bool) ℝ) => ∑ i, ∑ j, (P i j : ℂ) • (R i * R j)
  let J := symplecticMatrix ι
  change (∀ j, ⁅Q M,R j⁆ = (4*Complex.I) • (∑ i, ((M*J) i j : ℂ) • R i)) ∧
    ⁅Q M,Q N⁆ = (4*Complex.I) • Q (M*J*N - N*J*M)
  have hfirst (j : ι × Bool) : ⁅Q M,R j⁆ = (4*Complex.I) • (∑ i, ((M*J) i j : ℂ) • R i) := by
    have hcontract :
        (∑ i, ∑ k, (M i k : ℂ) • ((2*Complex.I*(J k j : ℂ)) • R i)) =
          (2*Complex.I) • (∑ i, ((M*J) i j : ℂ) • R i) := by
      simp only [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
        Finset.smul_sum, smul_smul, mul_left_comm (M _ _ : ℂ)]
    have hswap :
        (∑ i, ∑ k, (M i k : ℂ) • ((2*Complex.I*(J i j : ℂ)) • R k)) =
          ∑ i, ∑ k, (M i k : ℂ) • ((2*Complex.I*(J k j : ℂ)) • R i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      exact congrArg (fun m : ℝ => (m : ℂ) • ((2*Complex.I*(J k j : ℂ)) • R i))
        (congrFun (congrFun hM i) k)
    simp only [Q, sum_lie, smul_lie, stationMomentBracket_mul_left, hR,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul, smul_add,
      Finset.sum_add_distrib]
    change (∑ i, ∑ k, (M i k : ℂ) • ((2*Complex.I*(J k j : ℂ)) • R i)) +
      (∑ i, ∑ k, (M i k : ℂ) • ((2*Complex.I*(J i j : ℂ)) • R k)) = _
    rw [hswap, hcontract, ← add_smul]
    congr 1
    ring
  refine ⟨hfirst, ?_⟩
  let C := M * J
  have hterm (i j : ι × Bool) :
      ⁅Q M,R i * R j⁆ = (4*Complex.I) •
        ((∑ k, (C k i : ℂ) • (R k * R j)) + ∑ k, (C k j : ℂ) • (R i * R k)) := by
    rw [stationMomentBracket_mul_right, hfirst i, hfirst j, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, ← smul_add]
    simp only [C, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hfull :
      ⁅Q M,Q N⁆ = (4*Complex.I) •
        ((∑ i, ∑ j, (N i j : ℂ) • ∑ k, (C k i : ℂ) • (R k * R j)) +
          ∑ i, ∑ j, (N i j : ℂ) • ∑ k, (C k j : ℂ) • (R i * R k)) := by
    rw [show Q N = ∑ i, ∑ j, (N i j : ℂ) • (R i * R j) from rfl]
    simp only [lie_sum, lie_smul, hterm, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
      smul_comm (N _ _ : ℂ) (4*Complex.I)]
  have hright : N * Cᵀ = -(N*J*M) := by
    change N * (M * J)ᵀ = _
    rw [Matrix.transpose_mul, show Jᵀ = -J from station_symplectic_transpose ι,
      hM, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [hfull, stationMomentBracket_contract_left, stationMomentBracket_contract_right, hright]
  simp only [Q, C, Matrix.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib,
    Matrix.neg_apply, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib]
  simp only [sub_eq_add_neg]

theorem stationMomentBracket {V : (ι → ℕ) → K.E → H.E} {R : ι × Bool → Module.End ℂ H.E}
    (h : StationMomentLadder V R)
    (hR : ∀ i u, u ∈ stationMomentCore V → R i u ∈ stationMomentCore V)
    (M N : Matrix (ι × Bool) (ι × Bool) ℝ) (hM : Mᵀ = M) (hN : Nᵀ = N)
    (v : H.E) (hv : v ∈ stationMomentCore V) :
    let Q := stationMomentRaw R
    let J := symplecticMatrix ι
    (∀ j, Q M (R j v) - R j (Q M v) =
      (4*Complex.I) • (∑ i, ((M*J) i j : ℂ) • R i v)) ∧
    Q M (Q N v) - Q N (Q M v) = (4*Complex.I) • Q (M*J*N - N*J*M) v := by
  let W := stationMomentCore V
  let T (i : ι × Bool) : Module.End ℂ W := (R i).restrict (hR i)
  have hT (i j : ι × Bool) :
      ⁅T i,T j⁆ = (2*Complex.I*(symplecticMatrix ι i j : ℂ)) • (1 : Module.End ℂ W) := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    simpa only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul, T, LinearMap.coe_restrict_apply]
      using stationMomentCCR h i j (w : H.E) w.property
  let U := fun (P : Matrix (ι × Bool) (ι × Bool) ℝ) =>
    ∑ i, ∑ j, (P i j : ℂ) • (T i * T j)
  have hU (P : Matrix (ι × Bool) (ι × Bool) ℝ) (w : W) :
      (U P w : H.E) = stationMomentRaw R P w := by
    simp only [U, stationMomentRaw, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Submodule.coe_sum, Submodule.coe_smul, T, LinearMap.coe_restrict_apply]
  let heval (P : Module.End ℂ W) := (P (⟨v,hv⟩ : W) : H.E)
  have hb := stationMomentBracket_algebra T hT M Nᵀ hM
  change (∀ j, ⁅U M,T j⁆ = _) ∧
    ⁅U M,U Nᵀ⁆ = (4*Complex.I) •
      U (M * symplecticMatrix ι * Nᵀ - Nᵀ * symplecticMatrix ι * M) at hb
  rw [hN] at hb
  dsimp only
  refine ⟨fun j => ?_, ?_⟩
  · simpa only [heval, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum, hU,
      T, LinearMap.coe_restrict_apply] using congrArg heval (hb.1 j)
  · simpa only [heval, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Submodule.coe_sub, Submodule.coe_smul, hU] using congrArg heval hb.2

end QG.Scalar.Measurements.Stations
