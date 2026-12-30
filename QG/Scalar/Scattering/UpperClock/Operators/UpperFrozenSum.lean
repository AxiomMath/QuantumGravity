import QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCountSum
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenPair

/-! Upper-cell core bounds for the marked terms and frozen pair term. -/

noncomputable section
open Filter
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private originalMarkBlock_liftIntegrable from QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

variable {c : Constants} {x : Realized c}

private theorem radialMarked_core_bound (p : Packets x) (M : BlockLaw)
    (hsym : SymmetricBlocks M)
    (hzero : ∀ r s, (r,s) ≠ (2,3) → (r,s) ≠ (3,2) → M r s = 0)
    {D B : ℝ} (hB : 0 ≤ B)
    (hfixed : ∀ (n : ℕ) (u v : x.H.E), boundedEnergy x D u → boundedEnergy x D v →
      ‖lifted p M 2 3 n u v‖ ≤ B * Real.sqrt ((n+1 : ℕ) : ℝ) *
        ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((3+n : ℕ) : ℝ)} v‖)
    (N : ℕ) (u v : collisionCoreSubmodule x)
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (huN : finiteCount x N u) :
    ‖collisionCoreElement p M u v‖ ≤
      (2 * B) * Real.sqrt ((N : ℝ)+1) * ‖u‖ * ‖v‖ := by
  let L := max N v.property.choose
  have huL : finiteCount x L u := (finiteCount_iff L (u : x.H.E)).mpr fun n hn =>
    (finiteCount_iff N (u : x.H.E)).mp huN n ((le_max_left _ _).trans_lt hn)
  have hvL : finiteCount x L v := (finiteCount_iff L (v : x.H.E)).mpr fun n hn =>
    (finiteCount_iff v.property.choose (v : x.H.E)).mp v.property.choose_spec.choose_spec.2 n
      ((le_max_right _ _).trans_lt hn)
  let W := B * Real.sqrt ((N : ℝ)+1)
  have hW : 0 ≤ W := mul_nonneg hB (Real.sqrt_nonneg _)
  let C : ℕ × ℕ → ℝ := fun d => (if d = (2,3) then W else 0) + (if d = (3,2) then W else 0)
  have hC (d : ℕ × ℕ) : 0 ≤ C d := by
    dsimp only [C]
    exact add_nonneg (by split <;> simp_all) (by split <;> simp_all)
  have hsum : HasSum C (W + W) :=
    (hasSum_ite_eq (2,3) W).add (hasSum_ite_eq (3,2) W)
  have hEntry (r s n : ℕ) : ‖lifted p M r s n u v‖ ≤
      C (r,s) * ‖x.F.number.P {((r+n : ℕ) : ℝ)} (u : x.H.E)‖ *
        ‖x.F.number.P {((s+n : ℕ) : ℝ)} (v : x.H.E)‖ := by
    by_cases hN : r+n ≤ N
    · have hprice (hr : 1 ≤ r) : B * Real.sqrt ((n+1 : ℕ) : ℝ) ≤ W := by
        have hn : n+1 ≤ N+1 := by omega
        have hn' : (((n+1 : ℕ) : ℝ)) ≤ (N : ℝ)+1 := by exact_mod_cast hn
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn') hB
      by_cases h23 : (r,s) = (2,3)
      · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h23
        have h := hfixed n u v hu hv
        refine h.trans ?_
        rw [show C (2,3) = W by simp [C]]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hprice (by decide)) (norm_nonneg _)) (norm_nonneg _)
      by_cases h32 : (r,s) = (3,2)
      · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h32
        rw [lifted_adjoint p hsym 2 3 n (v : x.H.E) (u : x.H.E), Complex.norm_conj]
        refine (hfixed n v u hv hu).trans ?_
        rw [show C (3,2) = W by simp [C]]
        rw [mul_right_comm (B * Real.sqrt ((n+1 : ℕ) : ℝ))]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hprice (by decide)) (norm_nonneg _)) (norm_nonneg _)
      rw [lifted_zero_block p M _ _ _ _ _ (hzero r s h23 h32), norm_zero]
      exact mul_nonneg (mul_nonneg (hC _) (norm_nonneg _)) (norm_nonneg _)
    · rw [lifted_zero_wave p M (u : x.H.E) (v : x.H.E)
        (.inl ((finiteCount_iff N (u : x.H.E)).mp huN _ (lt_of_not_ge hN))), norm_zero]
      exact mul_nonneg (mul_nonneg (hC _) (norm_nonneg _)) (norm_nonneg _)
  rw [collisionCoreElement_eq p M u v huL hvL]
  have h := norm_liftElement_le_of_arity_bound p M L (u : x.H.E) (v : x.H.E) C hC hsum.summable hEntry
  rw [hsum.tsum_eq] at h
  change _ ≤ (2 * B) * Real.sqrt ((N : ℝ)+1) * ‖(u : x.H.E)‖ * ‖(v : x.H.E)‖
  exact h.trans_eq (by dsimp only [W]; ring)

/-- The two marked terms retain the square root of the occupation cutoff. -/
theorem exists_radialMarks_core_bound (p : Packets x) (A : CollisionData)
    (hr : A.ratio = ratio) (hs : A.Rs ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℝ, 0 ≤ D → ∀ (N : ℕ) (v w : collisionCoreSubmodule x),
      boundedEnergy x D v → boundedEnergy x D w → finiteCount x N v →
      ‖collisionCoreElement p (originalMarkBlock A c + addedMarkBlock A c) v w‖ ≤
        C * D^2 * Real.sqrt ((N : ℝ)+1) * ‖v‖ * ‖w‖ := by
  obtain ⟨K, hK, hOriginal⟩ := exists_originalMark_fixed_spectator_bound p A hr
  obtain ⟨J, hJ, hAdded⟩ := exists_addedMark_fixed_spectator_bound p A hs
  refine ⟨2 * (K+J), by positivity, ?_⟩
  intro D hD N v w hv hw hvN
  have ho := radialMarked_core_bound p (originalMarkBlock A c) (symmetric_originalMarkBlock A c)
    (fun r s h23 h32 => by simp [originalMarkBlock, h23, h32]) (B := K * D^2) (by positivity)
    (fun n u z hu hz => hOriginal _ (originalMarkBlock_two_three A c) n u z D hD hu hz)
    N v w hv hw hvN
  have ha := radialMarked_core_bound p (addedMarkBlock A c) (symmetric_addedMarkBlock A c)
    (addedMarkBlock_eq_zero A c) (B := J * D^2) (by positivity)
    (fun n u z hu hz => (hAdded _ (addedMarkBlock_two_three A c) n u z D hD hu hz).2)
    N v w hv hw hvN
  rw [collisionCoreElement_add_blocks (originalMarkBlock_liftIntegrable p A hr)
    (addedMarkBlock_lift_integrable p A hs)]
  calc
    _ ≤ ‖collisionCoreElement p (originalMarkBlock A c) v w‖ +
          ‖collisionCoreElement p (addedMarkBlock A c) v w‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add ho ha).trans_eq (by ring)

/-- The frozen pair term has a uniform core bound at all sufficiently large
upper-cell endpoints, for either prescription. -/
theorem exists_upperFrozenPair_core_bound (p : Packets x) (A : CollisionData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u : ℝ in atTop, ∀ full : Bool,
      CollisionLiftBoundAt p (pairOnlyBlock (upperFrozenPairKernel A c full u)) (c.mass*u) C := by
  obtain ⟨C, hC, hFixed⟩ := exists_upperFrozenPair_fixed_spectator_bound p A
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hFixed] with u hu hfixed
  intro full
  have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hE : 0 < c.mass*u := mul_pos hc (zero_lt_one.trans_le hu)
  have hmax : max (c.mass*u) 0 = c.mass*u := max_eq_left hE.le
  have hcancel : (C / (c.mass*u)) * max (c.mass*u) 0 = C := by
    rw [hmax, div_mul_cancel₀ _ hE.ne']
  have h := pairOnlyBlock_count_bound_at p (upperFrozenPairKernel A c full u) (c.mass*u)
    (K := C / (c.mass*u)) (div_nonneg hC hE.le)
  rw [hcancel] at h
  exact h (by simpa only [hmax, hcancel, div_mul_cancel₀ _ hE.ne'] using hfixed full)

end QG.Scalar.Scattering
