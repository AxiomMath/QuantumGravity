import QG.Scalar.Scattering.Radial.RadialCountJump
import QG.Scalar.Scattering.Collision.Generators.FullCollisionData

/-! The ordinary part of a changing occupation entry has an exponential
tail. At large endpoints the degree cost is evaluated at the Planck mass,
even though both test vectors have the full lab-energy cutoff. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private lifted_higherOrdinaryBlock_le from QG.Scalar.Scattering.Collision.Generators.OrdinaryBandSum

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- The ordinary costs actually needed on a pair of test vectors. -/
def RadialOrdinaryBound (p : Packets x) (A : CollisionData) (D : ℝ) (v w : x.H.E) : Prop :=
  ∀ (S : Set ℕ) (N : ℕ), ‖liftElement p (higherOrdinaryBlock A c S) N v w‖ ≤
    (∑' d, ordinaryDegreeBudget (c.vertex*D) 0 S d) * ‖v‖ * ‖w‖

/-- Reserve for distinct frozen-count slices at all sufficiently high
energies. No change to the selected collision is made at an endpoint. -/
def UpperFrozenReserve (p : Packets x) (A : CollisionData) : Prop :=
  ∀ u : ℝ, 1 ≤ u → 4 / (c.vertex * c.mass) ≤ u → ∀ (i j : ℕ), i ≠ j →
    ∀ v w, boundedEnergy x (c.mass*u) v → boundedEnergy x (c.mass*u) w →
      (upperFrozenSpectral x u).P {i} v = v → (upperFrozenSpectral x u).P {j} w = w →
      RadialOrdinaryBound p A c.mass v w

/-- A single further ceiling on the ordinary degrees pays the frozen
entries on every realization, after any choice of smooth adjustment. -/
theorem exists_upperFrozenReserve (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x), UpperFrozenReserve p A := by
  obtain ⟨R,hanti,hpos,hR,h⟩ := exists_upperFrozenOrdinary_arity_reserve cap hcap
  refine ⟨R,hanti,hpos,hR,?_⟩
  intro A hA c x p u hu hc i j hij v w hv hw hi hj S N
  let F := ordinaryDegreeBudget (c.vertex*c.mass) 0 S
  have hU := mul_nonneg (vertex_pos c).le (planck_pos c).le
  let C (j : ℕ × ℕ) : ℝ := F (j.1+j.2) / ((j.1+j.2 : ℕ)+1 : ℝ)
  have hC (j : ℕ × ℕ) : 0 ≤ C j :=
    div_nonneg (ordinaryDegreeBudget_nonneg hU _ _ _) (by positivity)
  obtain ⟨hCs,heq⟩ := arity_tsum_of_degree F (ordinaryDegreeBudget_nonneg hU 0 S)
    (summable_ordinaryDegreeBudget hU 0 S)
  change (∑' j, C j) = ∑' d, F d at heq
  change _ ≤ (∑' d, F d) * ‖v‖ * ‖w‖
  rw [← heq]
  apply norm_liftElement_le_of_arity_bound p _ _ v w C hC hCs
  intro r s n
  apply lifted_higherOrdinaryBlock_le p A S c.mass v w (planck_pos c).le r s n
  intro a b k hd
  rw [upperFrozenOrdinary_lifted p A hu hc hv hw hi hj hij]
  exact h A hA p a b k hd u v w hu hv hw

private theorem degree_tail_le {U : ℝ} (hU : 0 ≤ U) (δ : ℝ) :
    (∑' d, ordinaryDegreeBudget U 0 {k | δ ≤ (k : ℝ)} d) ≤
      (∑' d, ordinaryDegreeBudget U 1 univ d) * Real.exp (-δ) := by
  let S : Set ℕ := {k | δ ≤ (k : ℝ)}
  rw [← tsum_mul_right]
  refine (summable_ordinaryDegreeBudget hU 0 S).tsum_le_tsum (fun d => ?_)
    ((summable_ordinaryDegreeBudget hU 1 univ).mul_right _)
  by_cases h : 5 ≤ d ∧ d ∈ S
  · have hd : δ ≤ (d : ℝ) := h.2
    have hp : 5 ≤ d ∧ d ∈ {k : ℕ | δ ≤ (k : ℝ)} := h
    rw [ordinaryDegreeBudget, ite_eq_left hp]
    simp only [ordinaryDegreeBudget, mem_univ, and_true, h.1, ite_true,
      zero_mul, one_mul, Real.exp_zero, mul_assoc, ← Real.exp_add]
    gcongr
    exact Real.one_le_exp (by linarith)
  · have he : ordinaryDegreeBudget U 0 S d = 0 := ite_eq_right h
    rw [he]
    exact mul_nonneg (ordinaryDegreeBudget_nonneg hU _ _ _) (Real.exp_nonneg _)

theorem RadialJump.ordinary {δ D : ℝ} {v w : collisionCoreSubmodule x}
    (h : RadialJump p δ v w) (hD : 0 ≤ D) (hB : RadialOrdinaryBound p A D v w) :
    ‖collisionCoreElement p (higherOrdinaryBlock A c univ) v w‖ ≤
      (∑' d, ordinaryDegreeBudget (c.vertex*D) 1 univ d) * Real.exp (-δ) * ‖v‖ * ‖w‖ := by
  let S : Set ℕ := {k | δ ≤ (k : ℝ)}
  have he (r s n : ℕ) :
      lifted p (higherOrdinaryBlock A c univ) r s n v w =
        lifted p (higherOrdinaryBlock A c S) r s n v w := by
    by_cases hd : r+s ∈ S
    · simp only [lifted, higherOrdinaryBlock, mem_univ, hd]
    · have hlt : ((r+s : ℕ) : ℝ) < δ := lt_of_not_ge hd
      rw [h _ r s n hlt, h _ r s n hlt]
  simp only [collisionCoreElement, liftElement, he]
  exact (hB S _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (degree_tail_le (mul_nonneg (vertex_pos c).le hD) δ)
      (norm_nonneg _)) (norm_nonneg _))

theorem RadialJump.base_zero {δ : ℝ} {v w : collisionCoreSubmodule x}
    (h : RadialJump p δ v w) (A : CollisionData) (hd : 5 < δ) :
    collisionCoreElement p (adjustedPairAndMarksBlock A c) v w = 0 := by
  unfold collisionCoreElement liftElement
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun n _ => ?_
  generalize a-n = r
  generalize b-n = s
  by_cases hrs : r+s ≤ 5
  · exact h _ r s n (lt_of_le_of_lt (by exact_mod_cast hrs) hd)
  · have h₂₂ : (r,s) ≠ (2,2) := by rintro he; cases he; omega
    have h₂₃ : (r,s) ≠ (2,3) := by rintro he; cases he; omega
    have h₃₂ : (r,s) ≠ (3,2) := by rintro he; cases he; omega
    exact lifted_zero_block p _ _ _ _ _ _ (by simp [adjustedPairAndMarksBlock, pairOnlyBlock,
      originalMarkBlock, addedMarkBlock, h₂₂, h₂₃, h₃₂])

end QG.Scalar.Scattering
