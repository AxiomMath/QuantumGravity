import QG.Scalar.Scattering.UpperClock.TrialRows.FieldCoarseDecision
import QG.Scalar.Scattering.LowerClock.FieldCompression
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseRows
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression

/-! Continuous rounding and the adjacent coarse rows on the signed field closures. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Recognition
open scoped BoundedContinuousFunction

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum)
open private trialStep trialStep_continuous from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding
open private coarseLower coarseMiddle from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
open private inducedCompactCalculus inducedCompactCalculus_bounded
  from QG.Scalar.Scattering.UpperClock.TrialRows.FieldInducedCuts
open private coarseTrialEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The smooth threshold extends to a bounded continuous complex-valued test. -/
private def trialStepBCF : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (trialStep t : ℂ))
    (Complex.continuous_ofReal.comp trialStep_continuous) 1 fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg]
      · exact Real.smoothTransition.le_one _
      · exact Real.smoothTransition.nonneg _

private theorem roundedTrialCut_eq_boundedSpectrum (T : Op x.H) (hT : IsSelfAdjoint T) :
    roundedTrialCut T = (boundedSpectrum T hT).bounded trialStepBCF := by
  rw [inducedCompactCalculus_bounded T hT (Subset.rfl : spectrum ℂ T ⊆ spectrum ℂ T),
    roundedTrialCut, cfc_real_eq_complex trialStep hT,
    cfc_apply (fun z : ℂ => (trialStep z.re : ℂ)) T hT.isStarNormal
      ((Complex.continuous_ofReal.comp (trialStep_continuous.comp Complex.continuous_re)).continuousOn)]
  rfl

/-- Continuous rounding preserves the action on either signed field closure. -/
theorem fieldAction_roundedTrialCut (out : Bool) {T : Op x.H} (hT : IsSelfAdjoint T)
    (hAct : FieldAction out (fieldFamilies x) (fieldFamilies x) T) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (roundedTrialCut T) := by
  obtain ⟨R⟩ := exists_fieldRealization x
  obtain ⟨B, hB, hInt⟩ := R.exists_selfAdjoint_intertwines out hT hAct
  rw [roundedTrialCut_eq_boundedSpectrum T hT]
  exact (R.fieldAction_iff_intertwines out _).mpr
    ⟨_, hInt.boundedSpectrum_continuous hT hB trialStepBCF⟩

/-- The lower and middle free energy cuts preserve the signed field closure,
so the coarse compression and its continuous rounding do as well. -/
theorem fieldAction_coarseRoundedTrialCut (out : Bool) {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ)
    (hJoint : IsSelfAdjoint (coarseTrialJointCut x hb hC s))
    (hAct : FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseTrialJointCut x hb hC s)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseRoundedTrialCut x hb hC s) := by
  have hL : IsSelfAdjoint (coarseLower x b) := x.F.energy.symm _ measurableSet_Iio
  have hM : IsSelfAdjoint (coarseMiddle x b) := x.F.energy.symm _ measurableSet_Ico
  have hSymm : IsSelfAdjoint
      (coarseLower x b + coarseMiddle x b * coarseTrialJointCut x hb hC s * coarseMiddle x b) := by
    change star (_ + _ * _ * _) = _
    rw [star_add, star_mul, star_mul, hL.star_eq, hM.star_eq, hJoint.star_eq, mul_assoc]
  have hLact : FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseLower x b) :=
    fieldFamilies_energy x measurableSet_Iio out
  have hMact : FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseMiddle x b) :=
    fieldFamilies_energy x measurableSet_Ico out
  exact fieldAction_roundedTrialCut out hSymm
    (hLact.add ((hMact.comp hAct).comp hMact))

/-- The first cut and each adjacent difference preserve the field closure. -/
theorem fieldAction_coarseTrialRow (out : Bool) (R : ℕ → Op x.H)
    (hR : ∀ i, FieldAction out (fieldFamilies x) (fieldFamilies x) (R i)) (i : ℕ) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (coarseTrialRow R i) := by
  cases i with
  | zero => exact hR 0
  | succ i => exact (hR (i + 1)).sub (hR i)

/-- At each shell boundary, choose a coefficient common to the physical
cut and the two signed realizations. The resulting rounded rows act on
both field closures. -/
theorem exists_fieldRoundedShellRows (x : Realized c) {r ε : ℝ} {C : ℕ → Op x.H}
    (G : TrialShellBounds x.F.energy C r ε) (q : ℕ → ℝ) (hq : ∀ i, 0 < q i)
    (hSpatial : ∀ i, Commute (G.compression (32*q i)) (coarseSpatialCut x (q i)))
    (hAct : ∀ i out, FieldAction out (fieldFamilies x) (fieldFamilies x) (G.compression (32*q i))) :
    ∃ s : ℕ → ℝ,
      (∀ i, let A := G.compression (32*q i)
            0 < s i ∧ ‖(s i : ℂ) • (A * A)‖ ≤ Real.exp (-q i) ∧
            (boundedSpectrum (coarseTrialEnergy x (q i) A (s i))
              (coarseTrialEnergy_selfAdjoint x (hq i) (G.compression_selfAdjoint (32*q i)) (s i))).P
                {q i} = 0) ∧
      ∀ i out, FieldAction out (fieldFamilies x) (fieldFamilies x)
        (coarseTrialRow (fun j =>
          coarseRoundedTrialCut x (hq j) (G.compression_selfAdjoint (32*q j)) (s j)) i) := by
  classical
  choose s hs hBudget hAtom hJoint using fun i =>
    exists_fieldCoarseDecision x (hq i) (G.compression_selfAdjoint (32*q i)) (hAct i)
  refine ⟨s, fun i => ⟨hs i, hBudget i, hAtom i⟩, fun i out => ?_⟩
  exact fieldAction_coarseTrialRow out _ (fun j =>
    fieldAction_coarseRoundedTrialCut out (hq j) (G.compression_selfAdjoint (32*q j)) (s j)
      (coarseTrialJointCut_projection x (hq j) _ (s j) (hSpatial j)).1 (hJoint j out)) i

end QG.Scalar.Scattering
