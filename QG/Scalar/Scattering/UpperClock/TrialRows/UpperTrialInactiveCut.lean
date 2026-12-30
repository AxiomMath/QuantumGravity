import QG.Scalar.Scattering.UpperClock.TrialRows.InactiveSpectrum
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial

/-! Exact coarse trial decisions on free columns outside the active region. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_commutes boundedSpectrum_operator)
open QG.Scalar.Fields (bounded_commutes_of_events)
open private coarseFreeResolution coarseFreeResolution_cut coarseFreeResolution_operator
  trialEnergyClamp_continuous trialEnergyClamp_bounded
  coarseSpatialCut_freeEnergy coarseTrialEnergy_selfAdjoint
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private coarseLower coarseMiddle coarseFree_compression
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
open private roundedTrialCut_factors from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding
open private TrialShellBounds.cutoffIndex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression

variable {c : Constants} (x : Realized c)

private theorem coarseTrialEnergyCut_on_inactive {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ) (Q : Op x.H)
    (hQ : IsStarProjection Q) (hCQ : C * Q = 0)
    (hEnergy : ∀ D, MeasurableSet D → Commute Q (x.F.energy.P D)) :
    coarseTrialEnergyCut x hb hC s * Q = x.F.energy.P (Iio b) * Q := by
  let T := coarseTrialEnergy x b C s
  let hT := coarseTrialEnergy_selfAdjoint x hb hC s
  let S := boundedSpectrum T hT
  let B := coarseFreeResolution x b
  have hB (D : Set ℝ) (hD : MeasurableSet D) : Commute Q (B.P D) :=
    hEnergy _ ((trialEnergyClamp_continuous b).measurable hD)
  have hF : Commute (coarseFreeEnergy x b) Q :=
    (bounded_commutes_of_events x.F.energy Q hEnergy (trialEnergyClamp_bounded hb)).symm
  have hQC : Q * C = 0 := by
    simpa only [star_mul, hC.star_eq, hQ.isSelfAdjoint.star_eq, star_zero] using congrArg star hCQ
  have hC' : Commute C Q := hCQ.trans hQC.symm
  have hTQ : Commute T Q :=
    (hF.add_left hC').add_left ((hC'.mul_left hC').smul_left _)
  have he : T * Q = coarseFreeEnergy x b * Q := by
    change (coarseFreeEnergy x b + C + (s : ℂ) • (C * C)) * Q = _
    rw [add_mul, add_mul, hCQ, smul_mul_assoc, mul_assoc, hCQ, mul_zero, smul_zero, add_zero, add_zero]
  have h := spectralCut_eq_on_reducingProjection S B T (coarseFreeEnergy x b) Q
    (boundedSpectrum_operator T hT) (coarseFreeResolution_operator x hb) hQ
    (fun _ hD => (boundedSpectrum_commutes T hT Q hQ hTQ hD).symm) hB he (measurableSet_Iio (a := b))
  change coarseTrialEnergyCut x hb hC s * Q = (coarseFreeResolution x b).P (Iio b) * Q at h
  rwa [coarseFreeResolution_cut x hb] at h

/-- A projection reduced by the free cuts and killed by the trial
interaction keeps the exact free energy decision after rounding. -/
theorem coarseRoundedTrialCut_on_inactive {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ) (Q : Op x.H)
    (hQ : IsStarProjection Q) (hCQ : C * Q = 0)
    (hEnergy : ∀ D, MeasurableSet D → Commute Q (x.F.energy.P D))
    (hSpatial : Commute Q (coarseSpatialCut x b))
    (hCS : Commute C (coarseSpatialCut x b)) :
    coarseRoundedTrialCut x hb hC s * Q = x.F.energy.P (Iio b) * Q := by
  let L := coarseLower x b
  let F := coarseMiddle x b
  let J := coarseTrialJointCut x hb hC s
  let P := x.F.energy.P (Iio b)
  let U := L + F * J * F
  have hL : IsSelfAdjoint L := x.F.energy.symm _ measurableSet_Iio
  have hF : IsSelfAdjoint F := x.F.energy.symm _ measurableSet_Ico
  have hJ : IsSelfAdjoint J := (coarseTrialJointCut_projection x hb hC s hCS).1
  have hU : IsSelfAdjoint U := by
    change star (L + F * J * F) = _
    rw [star_add, star_mul, star_mul, hL.star_eq, hF.star_eq, hJ.star_eq, ← mul_assoc F J F]
  have hJQ : J * Q = P * Q := by
    change (coarseTrialEnergyCut x hb hC s * coarseSpatialCut x b) * Q = P * Q
    rw [mul_assoc, hSpatial.symm.eq, ← mul_assoc,
      coarseTrialEnergyCut_on_inactive x hb hC s Q hQ hCQ hEnergy, mul_assoc,
      hSpatial.eq, ← mul_assoc, coarseSpatialCut_freeEnergy]
  have hFQ : Commute Q F := hEnergy _ measurableSet_Ico
  have hUQ : U * Q = P * Q := by
    change (L + F * J * F) * Q = _
    calc
      _ = L * Q + F * (J * Q) * F := by
        rw [add_mul, mul_assoc (F * J), hFQ.symm.eq, ← mul_assoc (F * J) Q F,
          mul_assoc F J Q]
      _ = (L + F * P * F) * Q := by
        rw [hJQ, add_mul, mul_assoc (F * P), ← hFQ.eq, ← mul_assoc (F * P) Q F,
          mul_assoc F P Q]
      _ = P * Q := congrArg (· * Q) (coarseFree_compression x hb)
  have hPP : P * P = P := by
    rw [← x.F.energy.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  have hQP : Commute Q P := hEnergy _ measurableSet_Iio
  have h₁ : U * (P * Q) = P * Q := by
    rw [hQP.symm.eq, ← mul_assoc, hUQ, mul_assoc, hQP.eq, ← mul_assoc, hPP]
  have h₀ : U * (Q - P * Q) = 0 := by rw [mul_sub, hUQ, h₁, sub_self]
  obtain ⟨h₁',h₀'⟩ := roundedTrialCut_exact_columns U (P * Q) (Q - P * Q) hU h₁ h₀
  change roundedTrialCut U * Q = P * Q
  rwa [mul_sub, h₁', sub_eq_zero] at h₀'

end QG.Scalar.Scattering
