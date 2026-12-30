import QG.Scalar.Scattering.Collision.Angular.FullMixedCrossing

/-! The finite-band mixed diagonal has the exact adjusted chart pairing. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

theorem fullMixedBandProjection_fixed {D : ℝ} {v : x.H.E}
    (hD : boundedEnergy x D v) (hm : mixedPairProjection x v = v) :
    fullMixedBandProjection x D v = v := by
  change x.F.energy.P (Iic D) (mixedPairProjection x v) = v
  rw [hm]
  exact hD

/-- The bounded diagonal, on screened chart sections inside the lab-energy
band, pairs with the angular kernel of the true prescription. -/
theorem FullCollisionCoreBounds.mixedBandDiagonal_mixedChart_inner
    (h : FullCollisionCoreBounds p A) {D : ℝ} {f v : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hv : Ordered (cartesian c (mixedChartLabel v)))
    (hD : ∀ P, D < P.1 → f P = 0)
    (hvE : boundedEnergy x D (p.inject 2 (mixedChartLabel v))) :
    ⟪p.inject 2 (mixedChartLabel v), h.mixedBandDiagonal D
      (p.inject 2 (mixedChartLabel f))⟫_ℂ =
      ((((2 * Real.pi)^4)⁻¹) : ℝ) • ∫ P in futureCone,
        angularPair (boostedOrderedSG c A true P) (f P) (v P) := by
  let P := fullMixedBandProjection x D
  let U := p.inject 2 (mixedChartLabel f)
  let W := p.inject 2 (mixedChartLabel v)
  obtain ⟨huP, huD⟩ := mixedChartLabel_inject_support p hf hD
  obtain ⟨u, hu, hform⟩ := h.fullCoreOperator_mixedChart_inner hf hv hD hvE
  -- The chart label has no components outside the mixed pair sector.
  have hvP : mixedPairProjection x W = W :=
    mixedChartLabel_inject_projection p hv
  have hPU : P U = U := fullMixedBandProjection_fixed huD huP
  have hPW : P W = W := fullMixedBandProjection_fixed hvE hvP
  have huP' : mixedPairProjection x U = U := huP
  have huN : finiteCount x 2 U := huP' ▸ mixedPairProjection_finiteCount U
  have hvN : finiteCount x 2 W := hvP ▸ mixedPairProjection_finiteCount W
  have hcu : compressionInput x D 3 U = u :=
    Subtype.ext ((collisionCompressionCut_fixed huD (finiteCount_mono (by decide : 2 ≤ 3) huN)).trans hu.symm)
  have hcw : collisionCompressionCut x D 3 W = W :=
    collisionCompressionCut_fixed hvE (finiteCount_mono (by decide : 2 ≤ 3) hvN)
  change ⟪W, P (h.fullBandCompression D 3 (P U))⟫_ℂ = _
  rw [hPU]
  calc
    _ = ⟪W, P.adjoint (h.fullBandCompression D 3 U)⟫_ℂ := by
      rw [(fullMixedBandProjection_selfAdjoint x D).adjoint_eq]
    _ = ⟪P W, h.fullBandCompression D 3 U⟫_ℂ := P.adjoint_inner_right _ _
    _ = ⟪W, collisionCompressionCut x D 3 (h.fullCoreOperator u)⟫_ℂ := by
      rw [hPW, h.fullBandCompression_apply, hcu]
    _ = ⟪W, (collisionCompressionCut x D 3).adjoint (h.fullCoreOperator u)⟫_ℂ := by
      rw [(collisionCompressionCut_selfAdjoint x D 3).adjoint_eq]
    _ = ⟪collisionCompressionCut x D 3 W, h.fullCoreOperator u⟫_ℂ :=
      (collisionCompressionCut x D 3).adjoint_inner_right _ _
    _ = _ := by rw [hcw]; exact hform

end QG.Scalar.Scattering
