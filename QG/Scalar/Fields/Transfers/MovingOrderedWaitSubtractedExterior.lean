import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

/-! The selected ordinary exterior with the literal upper mass subtraction. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellRegion Canonical.RadialDelay QG.Recognition
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private movingOrderedWaitActivationWeight movingOrderedWaitActivation_borel
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorExterior
open private movingOrderedWaitHardCapProfile_measurable movingOrderedWaitHardCapProfile_bounds
  from QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorMass

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  (F : Profiles) {a : ℝ} (start : ℝ) (i : ℕ) (σ : ℝ) {cut : Space3 → ℝ} (hcut : Measurable cut)

private theorem orderedActivation_commutes_mass (ha : 0 < a) :
    Commute (movingOrderedWaitActivation x d F a start i)
      (movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
        movingOrderedWaitHardCapProfile) := by
  let A := movingOrderedWaitActivation x d F a start i
  let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
    movingOrderedWaitHardCapProfile
  have hD (n : ℕ) (v : x.H.E) := movingMassGate_wave (fockCoordinates x.F)
    c.hbar (scale i) σ hcut (movingOrderedWaitTaylorMassProfile_measurable c a)
    movingOrderedWaitHardCapProfile_measurable (movingOrderedWaitTaylorMassProfile_bound c ha)
    movingOrderedWaitHardCapProfile_bounds n v
  apply ContinuousLinearMap.ext
  intro v
  change A (D v) = D (A v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [movingOrderedWaitActivation_wave x d F a start i n v,
    movingOrderedWaitActivation_wave x d F a start i n (D v), hD n v, hD n (A v)]
    with k hA hAD hDv hDA
  change x.F.wave n (D v) k = _ at hDv
  change x.F.wave n (D (A v)) k = _ at hDA
  simp only [fockCoordinates] at hDv hDA
  change x.F.wave n (A v) k = _ at hA
  rw [hAD, hDA, hA, hDv, smul_smul, smul_smul, mul_comm]

private theorem orderedActivation_commutes_charge (V : Set Four) (hV : MeasurableSet V) :
    Commute (movingOrderedWaitActivation x d F a start i) (x.F.charge.P V) := by
  let A := movingOrderedWaitActivation x d F a start i
  let P := x.F.charge.P V
  apply ContinuousLinearMap.ext
  intro v
  change A (P v) = P (A v)
  apply wave_extensionality x.F
  intro n
  filter_upwards [movingOrderedWaitActivation_wave x d F a start i n v,
    movingOrderedWaitActivation_wave x d F a start i n (P v),
    x.F.particles V hV n v, x.F.particles V hV n (A v)] with k hA hAP hP hPA
  rw [hAP, hPA, hP, hA]
  split_ifs <;> simp

/-- The physical activation multiplies the single upper-subtracted
mass profile at the same dyad. Both factors are on the original carrier. -/
def movingOrderedWaitSubtractedExterior : Op x.H :=
  movingOrderedWaitActivation x d F a start i *
    movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
      movingOrderedWaitHardCapProfile

/-- On the literal absent-upper space the exterior agrees with the selected scattering
exterior, with no spectator truncation. -/
theorem movingOrderedWaitSubtractedExterior_absentUpper (ha : 0 < a) :
    let P := movingOrderedWaitAbsentUpper x hcut
    movingOrderedWaitSubtractedExterior x d F (a := a) start i σ hcut * P =
      trialSoftMultiplier x d F a start i * P := by
  intro P
  rw [movingOrderedWaitSubtractedExterior, movingOrderedWaitTaylorExterior_factor x d F a start i ha,
    mul_assoc, mul_assoc]
  congr 1
  exact movingOrderedWaitTaylorMassGate_absentUpper x i ha hcut

/-- The subtracted exterior is self-adjoint, takes both endpoints in
the original physical energy shell, and has zero energy transfer. Its
bound is independent of all occupation counts. -/
theorem movingOrderedWaitSubtractedExterior_spec (ha : 0 < a) (hσ : 0 < σ) (hστ : σ ≤ c.mass*a/16) :
    let A := movingOrderedWaitSubtractedExterior x d F (a := a) start i σ hcut
    let P := trialSoftEnergyProjection x a i
    IsSelfAdjoint A ∧ ‖A‖ ≤ 2/a ∧ P*A = A ∧ A*P = A ∧ TrialTransferUp x.F.energy A 0 := by
  intro A P
  let B := movingOrderedWaitActivation x d F a start i
  let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
    movingOrderedWaitHardCapProfile
  have hSpec := movingOrderedWaitTaylorMassGate_spec x i ha hσ hστ hcut
  change IsSelfAdjoint D ∧ ‖D‖ ≤ 2/a ∧ P*D = D ∧ D*P = D ∧
    TrialTransferUp x.F.energy D 0 at hSpec
  have hBD : Commute B D := orderedActivation_commutes_mass x d F start i σ hcut ha
  have hB : IsSelfAdjoint B := by
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    unfold B movingOrderedWaitActivation
    rw [boundedAdj _ movingOrderedWaitActivation_borel]
    congr 1
    funext t
    exact Complex.conj_ofReal _
  have hBnorm : ‖B‖ ≤ 1 := by
    unfold B movingOrderedWaitActivation
    apply boundedNorm _ movingOrderedWaitActivation_borel zero_le_one
    intro t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  change IsSelfAdjoint (B*D) ∧ ‖B*D‖ ≤ 2/a ∧ P*(B*D) = B*D ∧
    (B*D)*P = B*D ∧ TrialTransferUp x.F.energy (B*D) 0
  refine ⟨?_,(norm_mul_le _ _).trans ?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    change star (B*D) = B*D
    rw [star_mul, hB.star_eq, hSpec.1.star_eq, hBD.eq]
  · exact (mul_le_mul hBnorm hSpec.2.1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [hBD.eq, ← mul_assoc, hSpec.2.2.1, ← hBD.eq]
  · rw [mul_assoc, hSpec.2.2.2.1]
  · apply TrialTransferUp.of_commutes
    intro t
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact (orderedActivation_commutes_charge x d F (a := a) start i _ (measurable_fst measurableSet_Iic)).mul_left
      ((movingOrderedWaitMassGate_conserves x i σ hcut (movingOrderedWaitTaylorMassProfile_measurable c a)
        movingOrderedWaitHardCapProfile_measurable (movingOrderedWaitTaylorMassProfile_bound c ha)
        movingOrderedWaitHardCapProfile_bounds).1 _ (measurable_fst measurableSet_Iic))

end QG.Scalar.Fields
