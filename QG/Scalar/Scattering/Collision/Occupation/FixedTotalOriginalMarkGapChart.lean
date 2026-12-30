import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedAngleNull

/-! The original mark's nominal soft gaps in the exact angular charts. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private unitDirection_smul_angle from QG.Scalar.Scattering.Collision.Mixed.MixedRestChart
open private residualPairBoost residualPairBoost_fixes_unit restSpatialIsometry restFix_apply
  from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz

/-- Non-collinearity of both members of a nominal pair in a rotated rest
chart, for each fixed nonzero soft momentum. -/
theorem ae_nominalPair_softGaps {P : Four} (hP : P ∈ futureCone)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) {k : Space3} (hk : k ≠ 0) :
    ∀ᵐ a : Angle ∂phaseTwo, ∀ i : Fin 2,
      let v := boostTo P (nullVec (opposite (invariantMass P) (R a.val) i))
      v.1 - ⟪v.2, unitDirection k⟫_ℝ ≠ 0 := by
  have hs := half_pos (invariantMass_pos_of_future P hP)
  let R' := R.trans (LinearIsometryEquiv.neg ℝ : Space3 ≃ₗᵢ[ℝ] Space3)
  filter_upwards [ae_boosted_softGap_ne_zero hP R hk hs,
    ae_boosted_softGap_ne_zero hP R' hk hs] with a h₁ h₂ i
  fin_cases i
  · exact h₁
  · have harg : opposite (invariantMass P) (R a.val) 1 = (invariantMass P / 2) • R' a.val := by
      change (-invariantMass P / 2) • R a.val = (invariantMass P / 2) • (-R a.val)
      rw [smul_neg, ← neg_smul, neg_div]
    change (boostTo P (nullVec (opposite (invariantMass P) (R a.val) 1))).1 -
      ⟪(boostTo P (nullVec (opposite (invariantMass P) (R a.val) 1))).2, unitDirection k⟫_ℝ ≠ 0
    rw [harg]
    exact h₂

private theorem restDirection_boostedRestPair_zero (P : Four) (hP : P ∈ futureCone) (a : Angle) :
    unitDirection (rest P (nullVec (boostedRestPair P a 0))).2 = a.val := by
  let L := pairBoost P hP
  change unitDirection (L.L.symm (nullVec (momentumMap L
    (opposite (invariantMass P) a.val 0)))).2 = _
  rw [← momentum_null L, L.L.symm_apply_apply]
  exact unitDirection_smul_angle _ (half_pos (invariantMass_pos_of_future P hP)) a

/-- The incoming original-mark nominal pair is regular for almost every
incoming direction, at each fixed nonzero outgoing soft momentum. -/
theorem ae_originalMark_incomingGaps {P : Four} (hP : P ∈ futureCone)
    {k : Space3} (hk : k ≠ 0) :
    ∀ᵐ a : Angle ∂phaseTwo, ∀ i : Fin 2,
      let n := unitDirection (rest P (nullVec (boostedRestPair P a 0))).2
      let v := boostTo P (nullVec (opposite (invariantMass P) n i))
      v.1 - ⟪v.2, unitDirection k⟫_ℝ ≠ 0 := by
  simp_rw [restDirection_boostedRestPair_zero P hP]
  exact ae_nominalPair_softGaps hP (LinearIsometryEquiv.refl ℝ Space3) hk

/-- The hard-pair rest direction in the original mark differs from the
three-body chart angle by a spatial isometry. Therefore the two nominal
outgoing gaps vanish only on a phase-two null set. -/
theorem ae_originalMark_outgoingGaps {P : Four} (hP : P ∈ futureCone)
    {k : Space3} (hk : k ≠ 0) (hPk : k ∈ threeBodySoftDomain P) :
    ∀ᵐ a : Angle ∂phaseTwo, ∀ i : Fin 2,
      let B := rest P (P - nullVec k)
      let n := unitDirection (rest B (rest P (nullVec (boostedRestPair (P - nullVec k) a 0)))).2
      let v := boostTo P (nullVec (opposite (invariantMass P) n i))
      v.1 - ⟪v.2, unitDirection k⟫_ℝ ≠ 0 := by
  let L := inverseBoost (pairBoost P hP)
  let H := P - nullVec k
  have hH : H ∈ futureCone := hPk
  let B := residualPairBoost L H hH
  let R := restSpatialIsometry B (residualPairBoost_fixes_unit L H hH)
  have he (a : Angle) :
      unitDirection (rest (rest P (P - nullVec k))
        (rest P (nullVec (boostedRestPair H a 0)))).2 = R a.val := by
    let L₀ := pairBoost H hH
    let t := opposite (invariantMass H) a.val 0
    change unitDirection (rest (L.L H) (L.L (nullVec (momentumMap L₀ t)))).2 = _
    rw [← momentum_null L₀]
    change unitDirection (B.L (nullVec t)).2 = _
    rw [restFix_apply B (residualPairBoost_fixes_unit L H hH)]
    change unitDirection (R ((invariantMass H / 2) • a.val)) = _
    rw [map_smul]
    exact unitDirection_smul_angle _ (half_pos (invariantMass_pos_of_future H hH)) (angleIsometry R a)
  filter_upwards [ae_nominalPair_softGaps hP R hk] with a ha i
  dsimp only
  rw [show unitDirection (rest (rest P (P - nullVec k))
    (rest P (nullVec (boostedRestPair (P - nullVec k) a 0)))).2 = R a.val from he a]
  exact ha i

end QG.Scalar.Scattering
