import QG.Scalar.Scattering.Radial.CollisionSupportTransfer
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenProjection
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenMass
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenPair
import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenOrdinary
import QG.Scalar.Scattering.Collision.Generators.AdjustedCollisionBlocks

/-! A jump between distinct frozen counts has a tiny active leg.
The mass truncations below give equalities of the actual conserving forms,
including spectator integration and the Cartesian change of variables. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private spectator_of_wave_support from QG.Scalar.Scattering.Radial.CollisionSupportTransfer

variable {c : Constants} {x : Realized c} {p : Packets x}
variable {u : ℝ} {i j : ℕ} {v w : x.H.E}

/-- A change of size δ can only arise from a block of degree at least δ. -/
def RadialJump (p : Packets x) (δ : ℝ) (v w : x.H.E) : Prop :=
  ∀ (M : BlockLaw) (r s n : ℕ), ((r+s : ℕ) : ℝ) < δ → lifted p M r s n v w = 0

private theorem jump_le {r s : ℕ} (h : |(i : ℤ) - j| ≤ (r : ℤ) + s) :
    |(i : ℝ) - j| ≤ ((r+s : ℕ) : ℝ) := by
  rw [Nat.cast_add]
  exact_mod_cast h

/-- At bounded endpoints we use the ordinary number events. -/
theorem radialJump_number (p : Packets x) (v w : x.H.E) (i j : ℕ) :
    RadialJump p |(i : ℝ)-j| (x.F.number.P {(i : ℝ)} v) (x.F.number.P {(j : ℝ)} w) := by
  intro M r s n hd
  have hz (k a : ℕ) (y : x.H.E) (ha : a ≠ k) :
      x.F.wave a (x.F.number.P {(k : ℝ)} y) =ᵐ[volume] 0 := by
    filter_upwards [x.F.count _ (measurableSet_singleton (k : ℝ)) a y] with z he
    simpa only [mem_singleton_iff, Nat.cast_inj, ha, ite_false, Pi.zero_apply] using he
  by_cases hi : r+n = i
  · by_cases hj : s+n = j
    · exact (hd.not_ge (jump_le (by rw [abs_le]; omega))).elim
    · exact lifted_zero_wave p M _ _ (.inr (hz j _ w hj))
  · exact lifted_zero_wave p M _ _ (.inl (hz i _ v hi))

private def frozenSlice (c : Constants) (u : ℝ) (i n : ℕ) : Set (Shell n) :=
  {k | upperFrozenCount c u (c.hbar • k) = i ∧ (total (c.hbar • k)).1 ≤ c.mass*u}

private theorem frozenSlice_support (hv : boundedEnergy x (c.mass*u) v)
    (hi : (upperFrozenSpectral x u).P {i} v = v) :
    CollisionWaveSupported x (frozenSlice c u i) v := by
  intro n
  filter_upwards [upperFrozenSpectral_wave x u {i} n v,
    (boundedEnergy_iff _ _).mp hv n] with k he hg hne
  rw [hi] at he
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hne (he.trans (ite_eq_right (show upperFrozenCount c u (c.hbar • k) ∉ {i} from h)))
  · rw [← freeTotal_eq_total c]
    exact le_of_not_gt fun h => hne (hg h)

private theorem physical_append {r n : ℕ} (a : Shell r) (k : Shell n) :
    c.hbar • Fin.append (c.hbar⁻¹ • a) k = Fin.append a (c.hbar • k) := by
  funext l
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l
  · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
  · simp only [Pi.smul_apply, Fin.append_right]

/-- Count change, conservation and the active energy cap hold together at
every contribution where the two spectator waves are nonzero. -/
private theorem lifted_frozen_congr (p : Packets x) (M N : BlockLaw) (r s n : ℕ)
    (hv : boundedEnergy x (c.mass*u) v) (hw : boundedEnergy x (c.mass*u) w)
    (hi : (upperFrozenSpectral x u).P {i} v = v)
    (hj : (upperFrozenSpectral x u).P {j} w = w) (hne : i ≠ j)
    (h : 2 ≤ r → 2 ≤ s → |(i : ℝ)-j| ≤ ((r+s : ℕ) : ℝ) →
      ∀ a : Shell r, ∀ b : Shell s, total a = total b → (total a).1 ≤ c.mass*u →
        ((∃ l, ‖a l‖ / c.mass ≤ (1+u)^(-64 : ℤ)) ∨
         (∃ l, ‖b l‖ / c.mass ≤ (1+u)^(-64 : ℤ))) →
        M r s a b = N r s a b) :
    lifted p M r s n v w = lifted p N r s n v w := by
  by_cases hrs : 2 ≤ r ∧ 2 ≤ s
  · have hμ := p.coarea r s hrs.1 hrs.2
    obtain ⟨hL,hR⟩ := ae_shell_projections hμ (local_marginals hμ)
    simp only [lifted, ite_eq_left hrs]
    apply congrArg (_ * ·)
    refine Finset.sum_congr rfl fun β _ => ?_
    apply integral_congr_ae
    filter_upwards [spectator_of_wave_support (frozenSlice_support hv hi) r n β,
      spectator_of_wave_support (frozenSlice_support hw hj) s n β] with k hl hr
    apply integral_congr_ae
    filter_upwards [hμ.1, hL.ae hl, hR.ae hr] with z hz ha hb
    by_cases h₁ : spectator x v k β z.1 = 0
    · simp [contraction, h₁]
    by_cases h₂ : spectator x w k β z.2 = 0
    · simp [contraction, h₂]
    have hP : total z.1 = total z.2 := hz.2.2
    have ha' : Fin.append (c.hbar⁻¹ • z.1) k ∈ frozenSlice c u i (r+n) := ha h₁
    have hb' : Fin.append (c.hbar⁻¹ • z.2) k ∈ frozenSlice c u j (s+n) := hb h₂
    simp only [frozenSlice, mem_ofPred_eq, physical_append] at ha' hb'
    have hδ := upperFrozenCount_spectator_abs_le c u z.1 z.2 (c.hbar • k) hP
    rw [ha'.1,hb'.1] at hδ
    have hcap := ha'.2
    have hsoft := exists_active_soft_of_upperFrozenCount_ne c z.1 z.2 (c.hbar • k) hP
      ((div_le_iff₀ (planck_pos c)).mpr (hcap.trans_eq (mul_comm _ _)))
      (by rw [ha'.1,hb'.1]; exact hne)
    rw [total_append, Prod.fst_add] at hcap
    have hactive : (total z.1).1 ≤ c.mass*u :=
      (le_add_of_nonneg_right (show 0 ≤ (total (c.hbar • k)).1 by
        simp only [total, nullVec, Prod.fst_sum]; positivity)).trans hcap
    simp only [contraction, h hrs.1 hrs.2 (jump_le hδ) z.1 z.2 hP hactive hsoft]
  · simp only [lifted, ite_eq_right hrs]

theorem radialJump_frozen (p : Packets x) (hv : boundedEnergy x (c.mass*u) v)
    (hw : boundedEnergy x (c.mass*u) w) (hi : (upperFrozenSpectral x u).P {i} v = v)
    (hj : (upperFrozenSpectral x u).P {j} w = w) (hne : i ≠ j) :
    RadialJump p |(i : ℝ)-j| v w := by
  intro M r s n hd
  exact (lifted_frozen_congr p M 0 r s n hv hw hi hj hne
    (fun _ _ h => (hd.not_ge h).elim)).trans (lifted_zero_block p _ _ _ _ v w rfl)

private theorem core_congr_of_lifted (p : Packets x) (M N : BlockLaw)
    (v w : collisionCoreSubmodule x)
    (h : ∀ r s n, lifted p M r s n v w = lifted p N r s n v w) :
    collisionCoreElement p M v w = collisionCoreElement p N v w := by
  simp only [collisionCoreElement, liftElement, h]

theorem upperFrozenPair_core (p : Packets x) (A : CollisionData) (full : Bool)
    (hu : 1 ≤ u) (v w : collisionCoreSubmodule x)
    (hv : boundedEnergy x (c.mass*u) v) (hw : boundedEnergy x (c.mass*u) w)
    (hi : (upperFrozenSpectral x u).P {i} v = v)
    (hj : (upperFrozenSpectral x u).P {j} w = w) (hne : i ≠ j) :
    collisionCoreElement p (pairOnlyBlock (pairKernel A c full)) v w =
      collisionCoreElement p (pairOnlyBlock (upperFrozenPairKernel A c full u)) v w := by
  apply core_congr_of_lifted
  intro r s n
  apply lifted_frozen_congr p _ _ r s n hv hw hi hj hne
  intro _ _ _
  by_cases h : (r,s) = (2,2)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h
    intro a b hP hcap hsoft
    funext l m
    rw [pairOnlyBlock_two_two, pairOnlyBlock_two_two, upperFrozenPairKernel,
      ite_eq_left (upperFrozen_pair_mass hu a b hP hcap hsoft)]
  · simp [pairOnlyBlock,h]

/-- Ordinary transfers in the off-diagonal frozen count entry are
supported below the invariant-mass threshold, uniformly in the degree. -/
theorem upperFrozenOrdinary_lifted (p : Packets x) (A : CollisionData)
    (hu : 1 ≤ u) (hc : 4 / (c.vertex * c.mass) ≤ u)
    (hv : boundedEnergy x (c.mass*u) v) (hw : boundedEnergy x (c.mass*u) w)
    (hi : (upperFrozenSpectral x u).P {i} v = v)
    (hj : (upperFrozenSpectral x u).P {j} w = w) (hne : i ≠ j) (r s n : ℕ) :
    lifted p (fun _ _ => ordinaryBlock A c) r s n v w =
      lifted p (upperFrozenOrdinaryBlock A c u) r s n v w := by
  apply lifted_frozen_congr p _ _ r s n hv hw hi hj hne
  intro hr hs _ a b hP hcap hsoft
  funext l m
  by_cases hW : ordinaryWindow A c a b = 0
  · simp [upperFrozenOrdinaryBlock, ordinaryBlock, hW]
  · exact (ite_eq_left (upperFrozen_ordinary_mass hu hc A hr hs a b hP hcap hW hsoft)).symm

end QG.Scalar.Scattering
