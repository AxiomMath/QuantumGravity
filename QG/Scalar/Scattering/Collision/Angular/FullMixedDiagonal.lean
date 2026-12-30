import QG.Scalar.Scattering.Collision.Generators.FullCollisionBase
import QG.Scalar.Scattering.Collision.Angular.MixedChartCompression

/-! The exact diagonal block of the full generator on the mixed pair chart. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

theorem FullCollisionCoreBounds.ordinaryCoreOperator_pair_inner_zero
    (h : FullCollisionCoreBounds p A) (u v : collisionCoreSubmodule x)
    (hu : finiteCount x 2 u) (hv : finiteCount x 2 v) :
    ⟪(v : x.H.E), h.ordinaryCoreOperator u⟫_ℂ = 0 := by
  calc
    _ = collisionCoreElement p (higherOrdinaryBlock A c univ) u v :=
      collisionLiftCoreOperator_inner _ _ _ _ _
    _ = liftElement p (higherOrdinaryBlock A c univ) 2 u v := collisionCoreElement_eq p _ _ _ hu hv
    _ = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
        Finset.sum_eq_zero fun j hj => ?_
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      exact lifted_zero_block p _ _ _ _ _ _ (by
        have hdeg : ¬ 5 ≤ a - j + (b - j) := by omega
        simp only [higherOrdinaryBlock, hdeg, false_and, ite_false])

theorem FullCollisionCoreBounds.fullCoreOperator_pair_inner
    (h : FullCollisionCoreBounds p A) (u v : collisionCoreSubmodule x)
    (hu : finiteCount x 2 u) (hv : finiteCount x 2 v) :
    ⟪(v : x.H.E), h.fullCoreOperator u⟫_ℂ = ⟪(v : x.H.E), h.baseCoreOperator u⟫_ℂ := by
  rw [h.fullCoreOperator_eq_add, inner_add_right, h.ordinaryCoreOperator_pair_inner_zero u v hu hv,
    add_zero]

/-- The diagonal pairing of the actual full lift is the adjusted angular
pairing on the physical common-total chart. -/
theorem FullCollisionCoreBounds.fullCoreOperator_mixedChart_inner
    (h : FullCollisionCoreBounds p A) {D E : ℝ} {f v : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hv : Ordered (cartesian c (mixedChartLabel v)))
    (hD : ∀ P, D < P.1 → f P = 0)
    (hvE : boundedEnergy x E (p.inject 2 (mixedChartLabel v))) :
    ∃ u : collisionCoreSubmodule x, (u : x.H.E) = p.inject 2 (mixedChartLabel f) ∧
      ⟪p.inject 2 (mixedChartLabel v), h.fullCoreOperator u⟫_ℂ =
      ((((2 * Real.pi)^4)⁻¹) : ℝ) • ∫ P in futureCone,
        angularPair (boostedOrderedSG c A true P) (f P) (v P) := by
  obtain ⟨huP, huD⟩ := mixedChartLabel_inject_support p hf hD
  have huN : finiteCount x 2 (p.inject 2 (mixedChartLabel f)) :=
    huP ▸ mixedPairProjection_finiteCount (p.inject 2 (mixedChartLabel f))
  have hvN : finiteCount x 2 (p.inject 2 (mixedChartLabel v)) :=
    (finiteCount_iff 2 _).mpr fun n hn => p.others 2 _ hv n (ne_of_lt hn)
  let u : collisionCoreSubmodule x := ⟨p.inject 2 (mixedChartLabel f), 2, D, huD, huN⟩
  let w : collisionCoreSubmodule x := ⟨p.inject 2 (mixedChartLabel v), 2, E, hvE, hvN⟩
  have hi : ∀ k, D < (total k).1 → mixedChartLabel f k = 0 := by
    intro k hk
    funext i
    cases h₀ : i 0 <;> cases h₁ : i 1 <;> simp [mixedChartLabel, h₀, h₁, hD _ hk]
  exact ⟨u, rfl, (collisionLiftCoreOperator_inner _ _ _ u w).trans
    ((collisionCoreElement_eq p _ u w huN hvN).trans
      (liftElement_mixedChartLabel p A true le_rfl hf hv
        (integrable_mixedPair_contraction p A true hf hv hi)))⟩

end QG.Scalar.Scattering
