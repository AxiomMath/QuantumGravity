import QG.Scalar.Scattering.Collision.Generators.Arity
import QG.Scalar.Scattering.PhaseSpace.SpectatorWeights
import QG.Scalar.Scattering.Collision.Generators.OrdinaryRestCoordinates
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz

/-! The invariant submass budget in the actual ordered pair removal array. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- The dimensionless squared invariant mass of the two selected slots. -/
def pairSubmass (c : Constants) {n : ℕ} (p : Shell n) (a : Fin 2 ↪ Fin n) : ℝ :=
  c.G * invariantMass (nullVec (p (a 0)) + nullVec (p (a 1))) ^ 2 / c.hbar

theorem pairSubmass_nonneg (c : Constants) {n : ℕ} (p : Shell n) (a : Fin 2 ↪ Fin n) :
    0 ≤ pairSubmass c p a := by
  unfold pairSubmass
  exact div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le

open private outgoing_pair_value from QG.Scalar.Scattering.Collision.Generators.Arity in
/-- The factor two counts the two orders of each pair, including in the
zero-mass and empty-array cases. -/
theorem sum_pairSubmass (c : Constants) {n : ℕ} (p : Shell n) :
    (∑ a : Fin 2 ↪ Fin n, pairSubmass c p a) =
      2 * (c.G * invariantMass (total p) ^ 2 / c.hbar) := by
  unfold pairSubmass
  rw [sum_ordered_pairs (fun i j => c.G * invariantMass (nullVec (p i) + nullVec (p j)) ^ 2 / c.hbar)]
  have hab (j i : Fin n) (hi : i ∈ Finset.univ.erase j) :
      invariantMass (nullVec (p i) + nullVec (p j)) ^ 2 =
        |squareMass (signedLegs p p) {(Sum.inr j : PairIndex n n), Sum.inr i}| := by
    rw [add_comm, null_pair_mass_sq, outgoing_pair_value p p j i (Finset.mem_erase.mp hi).1.symm]
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  rw [show (∑ j : Fin n, ∑ i ∈ Finset.univ.erase j,
      invariantMass (nullVec (p i) + nullVec (p j)) ^ 2) =
      ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j,
        |squareMass (signedLegs p p) {(Sum.inr j : PairIndex n n), Sum.inr i}| from
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => hab j i hi,
    outgoing_pair_sum p p rfl]
  ring

/-- Each ordered slot has a distinct reverse, with the same invariant.
Thus the upper bound is the physical total parameter, with no factor two. -/
theorem pairSubmass_le_total (c : Constants) {n : ℕ} (p : Shell n) (a : Fin 2 ↪ Fin n) :
    pairSubmass c p a ≤ c.G * invariantMass (total p) ^ 2 / c.hbar := by
  let b : Fin 2 ↪ Fin n := (Equiv.swap 0 1).toEmbedding.trans a
  have hb : b ≠ a := by
    intro h
    have hslot : a 1 = a 0 := by
      simpa [b, Function.Embedding.trans_apply] using congrArg (fun k : Fin 2 ↪ Fin n => k 0) h
    exact (by decide : (1 : Fin 2) ≠ 0) (a.injective hslot)
  have heq : pairSubmass c p b = pairSubmass c p a := by
    simp [pairSubmass, b, Function.Embedding.trans_apply, add_comm]
  have hle : (∑ k ∈ ({a, b} : Finset (Fin 2 ↪ Fin n)), pairSubmass c p k) ≤
      ∑ k : Fin 2 ↪ Fin n, pairSubmass c p k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => pairSubmass_nonneg c p k
  rw [Finset.sum_pair hb.symm, heq, sum_pairSubmass] at hle
  linarith

/-- Price per-pair costs by the invariant total,
using exactly the half-weight of the ordered pair lift. The bound is
uniform in occupation, in the boost, and at zero submass. -/
theorem half_sum_pairSubmass_pow_le (c : Constants) {n : ℕ} (p : Shell n)
    {κ : ℝ} (hκ : 0 ≤ κ) (w : (Fin 2 ↪ Fin n) → ℝ)
    (hw : ∀ a, w a ≤ (pairSubmass c p a) ^ (1+κ)) :
    (∑ a, w a) / 2 ≤ (c.G * invariantMass (total p) ^ 2 / c.hbar) ^ (1+κ) := by
  let t := c.G * invariantMass (total p) ^ 2 / c.hbar
  have ht : 0 ≤ t := div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  have hpoint (a : Fin 2 ↪ Fin n) : w a ≤ pairSubmass c p a * t ^ κ := by
    refine (hw a).trans ?_
    rw [Real.rpow_add' (pairSubmass_nonneg c p a) (by positivity : (1 : ℝ)+κ ≠ 0), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pairSubmass_nonneg c p a) (pairSubmass_le_total c p a) hκ)
      (pairSubmass_nonneg c p a)
  calc
    _ ≤ (∑ a, pairSubmass c p a * t ^ κ) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpoint a) (by norm_num)
    _ = t ^ (1+κ) := by
      rw [← Finset.sum_mul, sum_pairSubmass, Real.rpow_add' ht (by positivity : (1 : ℝ)+κ ≠ 0),
        Real.rpow_one]
      dsimp only [t]
      ring

/-- The weighted trial norm at positive submasses prices the whole
pair-removal array, even when the profile value at zero is arbitrary. -/
theorem half_sum_pairSubmass_profile_le (c : Constants) {n : ℕ} (p : Shell n)
    (β γ : ℝ → ℝ) {D T : ℝ} (hD : 0 ≤ D)
    (hT : c.G * invariantMass (total p) ^ 2 / c.hbar ≤ T)
    (hβ : ∀ s ∈ Set.Ioc (0 : ℝ) T, |β s - γ s| ≤ D * s ^ (3/2 : ℝ)) :
    (∑ a : Fin 2 ↪ Fin n, pairSubmass c p a * |β (pairSubmass c p a) - γ (pairSubmass c p a)|) / 2 ≤
      D * (c.G * invariantMass (total p) ^ 2 / c.hbar) ^ (5/2 : ℝ) := by
  let s := pairSubmass c p
  have hpoint (a : Fin 2 ↪ Fin n) : s a * |β (s a) - γ (s a)| ≤ D * s a ^ (1+3/2 : ℝ) := by
    have hs : 0 ≤ s a := pairSubmass_nonneg c p a
    rcases hs.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul, Real.zero_rpow (by norm_num : (1+3/2 : ℝ) ≠ 0), mul_zero]
    · have h := hβ (s a) ⟨hpos, (pairSubmass_le_total c p a).trans hT⟩
      rw [Real.rpow_add hpos, Real.rpow_one]
      exact (mul_le_mul_of_nonneg_left h hs).trans_eq (by ring)
  calc
    _ ≤ (∑ a, D * s a ^ (1+3/2 : ℝ)) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpoint a) (by norm_num)
    _ = D * ((∑ a, s a ^ (1+3/2 : ℝ)) / 2) := by rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ D * (c.G * invariantMass (total p) ^ 2 / c.hbar) ^ (5/2 : ℝ) := by
      rw [show (5/2 : ℝ) = 1+3/2 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (half_sum_pairSubmass_pow_le c p (by norm_num) _ fun _ => le_rfl) hD

/-- On a fixed unit rest shape, every active pair parameter is the
full invariant parameter times a squared unit-shape mass independent
of the boost and total scale. -/
theorem pairSubmass_restShellAt (c : Constants) {n : ℕ} (q : RestShapes n)
    (a : Fin 2 ↪ Fin (2+n)) {P : Four} (hP : P ∈ futureCone) :
    pairSubmass c (restShellAt (P,q)) a =
      (c.G * invariantMass P ^ 2 / c.hbar) *
        invariantMass (nullVec (q.val (a 0)) + nullVec (q.val (a 1))) ^ 2 := by
  let m := invariantMass P
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  unfold pairSubmass restShellAt
  change c.G * invariantMass (nullVec (Canonical.LogMass.shellAt q.val m P (a 0)) +
    nullVec (Canonical.LogMass.shellAt q.val m P (a 1))) ^ 2 / c.hbar = _
  rw [nullVec_shellAt q.val hm P hP, nullVec_shellAt q.val hm P hP]
  change c.G * invariantMass ((pairBoost P hP).L (m • nullVec (q.val (a 0))) +
    (pairBoost P hP).L (m • nullVec (q.val (a 1)))) ^ 2 / c.hbar = _
  rw [← map_add, lorentz_invariantMass, ← smul_add, invariantMass_smul _ hm]
  dsimp only [m]
  ring

end QG.Scalar.Scattering
