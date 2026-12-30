import QG.Scalar.Scattering.Radial.RadialCollisionJump
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenSupport
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenSum

/-! From a small active mass or a marked entry to a uniform relative
bound. The square root of the occupation pays exactly the quadratic
growth of the two marked terms above the plateau. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private jumpCost jumpCost_nonneg radialEntries_of_slices
  from QG.Scalar.Scattering.Radial.RadialCollisionJump
open private adjustedPairBlock_liftIntegrable originalMarkBlock_liftIntegrable
  from QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem marked_allowance {u : ℝ} (hu : 1 ≤ u) (i : ℕ) :
    let N := i + ⌈(1+u)^66⌉₊
    u^2 * Real.sqrt ((N:ℝ)+1) ≤ (N:ℝ)+1 := by
  intro N
  have ht : 1 ≤ 1+u := by linarith
  have hp : 0 ≤ u := zero_le_one.trans hu
  have h : u^4 ≤ (N:ℝ)+1 := calc
    _ ≤ (1+u)^4 := pow_le_pow_left₀ hp (le_add_of_nonneg_left zero_le_one) _
    _ ≤ (1+u)^66 := pow_le_pow_right₀ ht (by decide)
    _ ≤ (⌈(1+u)^66⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ (N:ℝ) := by exact_mod_cast Nat.le_add_left _ i
    _ ≤ _ := le_add_of_nonneg_right zero_le_one
  have h' : u^2 ≤ Real.sqrt ((N:ℝ)+1) := by
    apply (Real.le_sqrt (sq_nonneg _) (by positivity)).mpr
    rwa [← pow_mul, show 2*2 = (4:ℕ) by decide]
  exact (mul_le_mul_of_nonneg_right h' (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- The full collision has one off-diagonal constant over the entire
upper tail, even before compression by the upper frame and delay. -/
theorem radialEntries_frozen (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : UpperFrozenReserve p A) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ u : ℝ in atTop,
      RadialEntries x (upperFrozenSpectral x u) ⌈(1+u)^66⌉₊ (c.mass*u) C := by
  obtain ⟨Q,hQ,hpair⟩ := exists_upperFrozenPair_core_bound p A
  obtain ⟨L,hL,hmarks⟩ := exists_radialMarks_core_bound p A h.ratio_eq h.mark_radius
  let B := Q + L*c.mass^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hm := planck_pos c
  refine ⟨jumpCost c B c.mass, jumpCost_nonneg c hB hm.le, ?_⟩
  filter_upwards [hpair,eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (4 / (c.vertex * c.mass))] with u hpair' hu hc
  let K := ⌈(1+u)^66⌉₊
  refine radialEntries_of_slices h g _ K hB hm.le
    (fun _ _ hv => upperFrozenSpectral_Iic_apply_of_finiteCount u hv)
    (fun i _ hv => ⟨upperFrozenSpectral_boundedEnergy u {i} hv,
      upperFrozenSpectral_singleton_finiteCount hu hv i⟩) ?_
  intro i j hij v w hv hw hn hi hj
  refine ⟨radialJump_frozen p hv hw hi hj hij, hr u hu hc i j hij v w hv hw hi hj, ?_⟩
  have ha := adjustedPairBlock_liftIntegrable p A
  have hb := collisionLiftIntegrable_add (originalMarkBlock_liftIntegrable p A h.ratio_eq)
    (addedMarkBlock_lift_integrable p A h.mark_radius)
  rw [adjustedPairAndMarksBlock, add_assoc, collisionCoreElement_add_blocks ha hb,
    upperFrozenPair_core p A true hu v w hv hw hi hj hij]
  have h₁ := hpair' true (i+K) v w hv hw hn
  have h₂ := hmarks (c.mass*u) (mul_nonneg hm.le (zero_le_one.trans hu)) (i+K) v w hv hw hn
  have hcost : L * (c.mass*u)^2 * Real.sqrt (((i+K:ℕ):ℝ)+1) ≤
      L * c.mass^2 * (((i+K:ℕ):ℝ)+1) := by
    rw [mul_pow, ← mul_assoc L, mul_assoc (L*c.mass^2)]
    exact mul_le_mul_of_nonneg_left (marked_allowance hu i) (by positivity)
  refine (norm_add_le _ _).trans ?_
  dsimp only [B]
  rw [add_mul, add_mul, add_mul]
  exact add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (norm_nonneg _)) (norm_nonneg _)))

end QG.Scalar.Scattering
