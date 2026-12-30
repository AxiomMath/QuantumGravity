import QG.Scalar.Scattering.Collision.Generators.OrdinaryArityReserve
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCountSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.NatAntidiagonal

/-! The actual higher ordinary lift on bounded lab-energy bands. -/

noncomputable section
open Set
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel

/-- Retain the ordinary part at the requested degrees of the full prescription. -/
def higherOrdinaryBlock (A : CollisionData) (c : Constants) (S : Set ℕ) : BlockLaw :=
  fun r s => if 5 ≤ r+s ∧ r+s ∈ S then ordinaryBlock A c else 0

/-- The full reserve at one degree, with an exponential weight allowed in the degree. -/
def ordinaryDegreeBudget (U t : ℝ) (S : Set ℕ) (d : ℕ) : ℝ :=
  if 5 ≤ d ∧ d ∈ S then
    Real.exp (-(d : ℝ)^3) * U^((d : ℝ)-2-1/4) * Real.exp (t*d)
  else 0

theorem ordinaryDegreeBudget_nonneg {U : ℝ} (hU : 0 ≤ U) (t : ℝ) (S : Set ℕ) (d : ℕ) :
    0 ≤ ordinaryDegreeBudget U t S d := by
  unfold ordinaryDegreeBudget
  split <;> positivity

theorem summable_ordinaryDegreeBudget {U : ℝ} (hU : 0 ≤ U) (t : ℝ) (S : Set ℕ) :
    Summable (ordinaryDegreeBudget U t S) := by
  let W := max 1 U
  let A := Real.log W + t + 1
  have hW₁ : 1 ≤ W := le_max_left _ _
  have hW : 0 < W := zero_lt_one.trans_le hW₁
  refine (Real.summable_exp_neg_nat.mul_left (Real.exp (A^2))).of_nonneg_of_le
    (ordinaryDegreeBudget_nonneg hU t S) (fun d => ?_)
  unfold ordinaryDegreeBudget
  split
  next hd =>
    have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd.1
    have he : 0 ≤ (d : ℝ)-2-1/4 := by linarith
    have hpow : U^((d : ℝ)-2-1/4) ≤ Real.exp (Real.log W * d) := by
      calc
        _ ≤ W^((d : ℝ)-2-1/4) := Real.rpow_le_rpow hU (le_max_right _ _) he
        _ ≤ W^(d : ℝ) := Real.rpow_le_rpow_of_exponent_le hW₁ (by linarith)
        _ = _ := Real.rpow_def_of_pos hW _
    calc
      _ ≤ Real.exp (-(d : ℝ)^3) * Real.exp (Real.log W * d) * Real.exp (t*d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _))
          (Real.exp_nonneg _)
      _ ≤ _ := by
        simp only [← Real.exp_add]
        apply Real.exp_monotone
        have hcube : (d : ℝ)^2 ≤ (d : ℝ)^3 := by
          nlinarith only [mul_nonneg (show 0 ≤ (d : ℝ)-1 by linarith) (sq_nonneg (d : ℝ))]
        have hsq := sq_nonneg (A-(d : ℝ))
        dsimp [A] at *
        nlinarith only [hcube, hsq, sq_nonneg (A : ℝ), sq_nonneg (d : ℝ)]
  next => positivity

private theorem arity_fibre_tsum_eq (F : ℕ → ℝ) (d : ℕ) :
    (∑' j : Finset.HasAntidiagonal.antidiagonal d,
      F (j.val.1+j.val.2) / ((j.val.1+j.val.2 : ℕ)+1 : ℝ)) = F d := by
  have hj (j : Finset.HasAntidiagonal.antidiagonal d) : j.val.1+j.val.2 = d :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp j.property
  simp only [hj, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe, Finset.Nat.card_antidiagonal, Nat.cast_add, Nat.cast_one]
  field_simp

theorem arity_tsum_of_degree (F : ℕ → ℝ) (hF : ∀ d, 0 ≤ F d) (hFs : Summable F) :
    let C : ℕ × ℕ → ℝ := fun j => F (j.1+j.2) / ((j.1+j.2 : ℕ)+1 : ℝ)
    Summable C ∧ (∑' j, C j) = ∑' d, F d := by
  intro C
  let e := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ))
  have hnon (j : ℕ × ℕ) : 0 ≤ C j := div_nonneg (hF _) (by positivity)
  have hfibre (d : ℕ) : (∑' j : Finset.HasAntidiagonal.antidiagonal d, C (e ⟨d,j⟩)) = F d :=
    arity_fibre_tsum_eq F d
  have hfin (d : ℕ) : Summable (fun j : Finset.HasAntidiagonal.antidiagonal d => C (e ⟨d,j⟩)) :=
    (hasSum_fintype _).summable
  have hs : Summable (C ∘ e) :=
    (summable_sigma_of_nonneg (fun j => hnon (e j))).mpr ⟨hfin, by simpa only [hfibre] using hFs⟩
  refine ⟨e.summable_iff.mp hs, ?_⟩
  rw [← e.tsum_eq C]
  change (∑' j, (C ∘ e) j) = _
  rw [hs.tsum_sigma' hfin]
  exact tsum_congr hfibre

private theorem lifted_higherOrdinaryBlock_le {c : Constants} {x : Realized c}
    (p : Packets x) (A : CollisionData) (S : Set ℕ) (D : ℝ) (u v : x.H.E)
    (hD : 0 ≤ D) (r s n : ℕ)
    (hentry : ∀ a b n : ℕ, 5 ≤ 2+a+(2+b) →
      ‖lifted p (fun _ _ => ordinaryBlock A c) (2+a) (2+b) n u v‖ ≤
        ordinaryArityBudget (c.vertex*D) (2+a+(2+b)) *
          ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ *
          ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖) :
    ‖lifted p (higherOrdinaryBlock A c S) r s n u v‖ ≤
      (ordinaryDegreeBudget (c.vertex*D) 0 S (r+s) / ((r+s : ℕ)+1 : ℝ)) *
        ‖x.F.number.P {((r+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((s+n : ℕ) : ℝ)} v‖ := by
  have hz : 0 ≤ ordinaryDegreeBudget (c.vertex*D) 0 S (r+s) :=
    ordinaryDegreeBudget_nonneg (mul_nonneg (vertex_pos c).le hD) _ _ _
  by_cases ha : 2 ≤ r ∧ 2 ≤ s
  · by_cases hd : 5 ≤ r+s ∧ r+s ∈ S
    · have hr : 2+(r-2) = r := by omega
      have hs : 2+(s-2) = s := by omega
      have hb := hentry (r-2) (s-2) n (by rw [hr, hs]; exact hd.1)
      rw [hr, hs] at hb
      have hm : higherOrdinaryBlock A c S r s = ordinaryBlock A c := by
        simp only [higherOrdinaryBlock, ite_eq_left hd]
      have heq : lifted p (higherOrdinaryBlock A c S) r s n u v =
          lifted p (fun _ _ => ordinaryBlock A c) r s n u v := by
        simp only [lifted, hm]
      rw [heq]
      refine hb.trans_eq ?_
      simp only [ordinaryArityBudget, ordinaryDegreeBudget, ite_eq_left hd, zero_mul,
        Real.exp_zero, mul_one, Nat.cast_add]
      ring
    · rw [lifted_zero_block p _ _ _ _ u v (by simp [higherOrdinaryBlock, hd]), norm_zero]
      positivity
  · rw [lifted, ite_eq_right ha, norm_zero]
    positivity

/-- On a bounded-energy band the sum of norms over the full occupation
cutoff is bounded by the sum of the selected degree reserves. -/
theorem exists_ordinary_band_sum (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x) (S : Set ℕ) (N : ℕ)
          (D : ℝ) (u v : x.H.E), 0 ≤ D → boundedEnergy x D u → boundedEnergy x D v →
        let L := higherOrdinaryBlock A c S
        let reserve := (∑' d, ordinaryDegreeBudget (c.vertex*D) 0 S d) * ‖u‖ * ‖v‖
        (∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
          ∑ n ∈ Finset.range (min a b+1), ‖lifted p L (a-n) (b-n) n u v‖) ≤ reserve ∧
        ‖liftElement p L N u v‖ ≤ reserve := by
  obtain ⟨R, hAnti, hPos, hCap, hA⟩ := exists_ordinary_arity_reserve cap hcap
  refine ⟨R, hAnti, hPos, hCap, fun A hAR {c} {x} p S N D u v hD hu hv => ?_⟩
  let F := ordinaryDegreeBudget (c.vertex*D) 0 S
  have hU : 0 ≤ c.vertex*D := mul_nonneg (vertex_pos c).le hD
  let C (j : ℕ × ℕ) : ℝ := F (j.1+j.2) / ((j.1+j.2 : ℕ)+1 : ℝ)
  have hC (j : ℕ × ℕ) : 0 ≤ C j := div_nonneg (ordinaryDegreeBudget_nonneg hU _ _ _) (by positivity)
  obtain ⟨hCs, heq⟩ := arity_tsum_of_degree F (ordinaryDegreeBudget_nonneg hU 0 S)
    (summable_ordinaryDegreeBudget hU 0 S)
  let L := higherOrdinaryBlock A c S
  have hb := lifted_higherOrdinaryBlock_le p A S D u v hD
    (hentry := fun a b n hd => hA A hAR p a b n hd D u v hD hu hv)
  have hsum := sum_norm_lifted_le_of_arity_bound p L N u v C hC hCs hb
  have hnorm := norm_liftElement_le_of_arity_bound p L N u v C hC hCs hb
  change (∑' j, C j) = ∑' d, F d at heq
  rw [heq] at hsum hnorm
  exact ⟨hsum, hnorm⟩

end QG.Scalar.Scattering
