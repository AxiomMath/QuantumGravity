import QG.Scalar.Scattering.Collision.Angular.MixedChartIntegrability
import QG.Scalar.Scattering.Collision.Angular.MixedChartRange
import QG.Scalar.Scattering.Collision.Angular.MixedPairEvolution

/-! Exact core matrix coefficients of the bounded auxiliary compression. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

theorem graph_pairCompression_mixed (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    {D : ℝ} {u : x.H.E} (huD : boundedEnergy x D u) (huP : mixedPairProjection x u = u) :
    Graph x.K.operator u (pairCompression p A hA D 3 u) := by
  have huN : finiteCount x 2 u := huP ▸ mixedPairProjection_finiteCount u
  let w : collisionCoreSubmodule x := ⟨u, 2, D, huD, huN⟩
  have hw : Graph x.K.operator u (x.K.operator ⟨u, g.1 w.property⟩) :=
    ⟨g.1 w.property, rfl⟩
  have he := (pairGenerator_core_eq g hA w hw).trans
    (pairCompression_eq_core p A hA w huD huN (by decide : 2 + 1 ≤ 3)).symm
  exact he ▸ hw

/-- The auxiliary compression has no component outside the physical mixed sector. -/
theorem pairCompression_mixed_fixed (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    {D : ℝ} {u : x.H.E} (huD : boundedEnergy x D u) (huP : mixedPairProjection x u = u) :
    mixedPairProjection x (pairCompression p A hA D 3 u) = pairCompression p A hA D 3 u := by
  have h := graph_pairCompression_mixed p A g hA huD huP
  have hp := pairGenerator_mixedPairProjection x g h
  rw [huP] at hp
  exact (graphValue hp h.choose).symm.trans (graphValue h h.choose)

/-- The compression pairing uses one common total, with the angular kernel
evaluated at that total. The test column can have a different energy cutoff. -/
theorem pairCompression_mixedChart_inner (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    {D E : ℝ} {f v : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hv : Ordered (cartesian c (mixedChartLabel v)))
    (hD : ∀ P, D < P.1 → f P = 0)
    (hvE : boundedEnergy x E (p.inject 2 (mixedChartLabel v))) :
    ⟪p.inject 2 (mixedChartLabel v), pairCompression p A hA D 3
      (p.inject 2 (mixedChartLabel f))⟫_ℂ =
    ((((2 * Real.pi)^4)⁻¹) : ℝ) • ∫ P in futureCone,
      angularPair (boostedOrderedSG c A false P) (f P) (v P) := by
  obtain ⟨huP, huD⟩ := mixedChartLabel_inject_support p hf hD
  have huN : finiteCount x 2 (p.inject 2 (mixedChartLabel f)) := huP ▸ mixedPairProjection_finiteCount (p.inject 2 (mixedChartLabel f))
  have hvN : finiteCount x 2 (p.inject 2 (mixedChartLabel v)) := by
    apply (finiteCount_iff 2 _).mpr
    intro n hn
    exact p.others 2 _ hv n (ne_of_lt hn)
  have hg := graph_pairCompression_mixed p A g hA huD huP
  have hi : ∀ k, D < (total k).1 → mixedChartLabel f k = 0 := by
    intro k hk
    funext i
    cases h₀ : i 0 <;> cases h₁ : i 1 <;> simp [mixedChartLabel, h₀, h₁, hD _ hk]
  exact (g.2.1 _ _ _ _ _ (boundedEnergy_mono (le_max_left D E) huD)
    (boundedEnergy_mono (le_max_right D E) hvE) huN hvN hg).trans
    (liftElement_mixedChartLabel p A false le_rfl hf hv
      (integrable_mixedPair_contraction p A false hf hv hi))

end QG.Scalar.Scattering
