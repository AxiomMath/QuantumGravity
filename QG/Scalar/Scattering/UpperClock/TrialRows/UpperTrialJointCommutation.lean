import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision

/-! Strong spatial commutation and exact inactive decisions for the
bounded trial energy of an upper shell compression. -/

noncomputable section
open Set MeasureTheory Polynomial QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_commutes)
open QG.Scalar.Fields (bounded_commutes_of_events)
open private coarseTrialEnergy_selfAdjoint trialEnergyClamp_bounded from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private TrialShellBounds.cutoffIndex from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellCompression
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision
open private trialSoft_active_sandwich from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell

open private trialEnergyClamp trialEnergyClamp_continuous coarseFreeResolution_operator from
  QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

private theorem energyCut_commutes_spatial {D : Set ℝ} {B : Set Space3}
    (hD : MeasurableSet D) (hB : MeasurableSet B) :
    Commute (x.F.energy.P D) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  rw [x.F.totalEnergy D hD]
  exact projectionsCommute x.F.charge (measurable_fst hD) (measurable_snd hB)

private theorem coarseFreeEnergy_commutes_of_events {b : ℝ} (hb : 0 < b)
    (R : Op x.H) (hR : ∀ D, MeasurableSet D → Commute R (x.F.energy.P D)) :
    Commute (coarseFreeEnergy x b) R :=
  (bounded_commutes_of_events x.F.energy R hR (trialEnergyClamp_bounded hb)).symm

private theorem coarseTrialEnergy_commutes_of_events {b : ℝ} (hb : 0 < b)
    (C R : Op x.H) (s : ℝ) (hCR : Commute C R)
    (hR : ∀ D, MeasurableSet D → Commute R (x.F.energy.P D)) :
    Commute (coarseTrialEnergy x b C s) R := by
  change Commute (coarseFreeEnergy x b + C + (s : ℂ) • (C*C)) R
  exact ((coarseFreeEnergy_commutes_of_events x hb R hR).add_left hCR).add_left
    ((hCR.mul_left hCR).smul_left _)

/-- The real spectral resolution of the bounded shell trial before the two
endpoint moves and the momentum maximum. -/
def boundedShellTrialResolution {a ζ b : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C a ζ) (hb : 0 < b) (s : ℝ) : Spectrum x.H :=
  boundedSpectrum (coarseTrialEnergy x b (D.compression (32*b)) s)
    (coarseTrialEnergy_selfAdjoint x hb (D.compression_selfAdjoint (32*b)) s)

/-- Every Borel cut of the bounded shell trial commutes with every Borel
physical spatial-charge projection. -/
theorem boundedShellTrialResolution_spatial {a ζ b : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C a ζ) (hb : 0 < b) (s : ℝ)
    (hC : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    {U : Set ℝ} (hU : MeasurableSet U) {B : Set Space3} (hB : MeasurableSet B) :
    Commute ((boundedShellTrialResolution x D hb s).P U) (x.F.charge.P (Prod.snd ⁻¹' B)) := by
  let R := x.F.charge.P (Prod.snd ⁻¹' B)
  have hR : IsStarProjection R :=
    ⟨by change R * R = R
        rw [← x.F.charge.inter _ _ (measurable_snd hB) (measurable_snd hB), inter_self],
      x.F.charge.symm _ (measurable_snd hB)⟩
  have hE (E : Set ℝ) (hE : MeasurableSet E) : Commute R (x.F.energy.P E) :=
    (energyCut_commutes_spatial x hE hB).symm
  have hCR := D.compression_commutes (32*b) (hE _ measurableSet_Iic).symm (fun j => hC j B hB)
  exact boundedSpectrum_commutes _ _ R hR (coarseTrialEnergy_commutes_of_events x hb _ R s hCR hE) hU

/-- The finite shell compression annihilates the whole inactive summand. -/
theorem shellCompression_mul_inactive {r ζ : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C r ζ) (L : ℝ) (hC : ∀ j, C j * A.active = C j) :
    D.compression L * (1 - A.active) = 0 := by
  let Q := 1 - A.active
  let P := x.F.energy.P (Iic L)
  have hQP : Commute Q P := by
    change Commute (1 - A.active) (x.F.energy.P (Iic L))
    rw [x.F.totalEnergy _ measurableSet_Iic]
    exact (Commute.one_left _).sub_left (active_commutes_charge x A (measurable_fst measurableSet_Iic))
  have hZero (j : ℕ) : C j * Q = 0 := by
    change C j * (1 - A.active) = 0
    rw [mul_sub, mul_one, hC j, sub_self]
  unfold TrialShellBounds.compression
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j _
  change P * C j * P * Q = 0
  rw [mul_assoc (P * C j), hQP.symm.eq, ← mul_assoc (P * C j) Q P,
    mul_assoc P (C j) Q, hZero, mul_zero, zero_mul]

set_option maxHeartbeats 600000 in
/-- The inactive region reduces every trial cut, and on that region the
cut is the cut of the exact clamped free multiplier used in the bounded
trial. -/
theorem boundedShellTrialResolution_inactive {r ζ b : ℝ} {C : ℕ → Op x.H}
    (D : TrialShellBounds x.F.energy C r ζ) (hb : 0 < b) (s : ℝ)
    (hActive : ∀ j, C j * A.active = C j) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute (1 - A.active) ((boundedShellTrialResolution x D hb s).P U) ∧
    (boundedShellTrialResolution x D hb s).P U * (1 - A.active) =
      x.F.energy.P ((trialEnergyClamp b) ⁻¹' U) * (1 - A.active) := by
  let Q := 1 - A.active
  let C₀ := D.compression (32*b)
  let T := coarseTrialEnergy x b C₀ s
  let F := coarseFreeEnergy x b
  let S := boundedShellTrialResolution x D hb s
  let B := (marginal x.F.energy (trialEnergyClamp_continuous b).measurable).spectral
  have hQ : IsStarProjection Q :=
    (show IsStarProjection A.active from ⟨A.projection.2, A.projection.1⟩).one_sub
  have hQE (E : Set ℝ) (hE : MeasurableSet E) : Commute Q (x.F.energy.P E) := by
    rw [x.F.totalEnergy E hE]
    exact (Commute.one_left _).sub_left (active_commutes_charge x A (measurable_fst hE))
  have hCQ : C₀ * Q = 0 := shellCompression_mul_inactive x A D (32*b) hActive
  have hCsa : IsSelfAdjoint C₀ := D.compression_selfAdjoint _
  have hQC : Q * C₀ = 0 := by
    simpa only [star_mul, hQ.isSelfAdjoint.star_eq, hCsa.star_eq, star_zero]
      using congrArg star hCQ
  have hTQ : Commute T Q :=
    coarseTrialEnergy_commutes_of_events x hb C₀ Q s (hCQ.trans hQC.symm) hQE
  have hS (E : Set ℝ) (hE : MeasurableSet E) : Commute Q (S.P E) :=
    (boundedSpectrum_commutes _ _ Q hQ hTQ hE).symm
  have hB (E : Set ℝ) (hE : MeasurableSet E) : Commute Q (B.P E) :=
    hQE _ ((trialEnergyClamp_continuous b).measurable hE)
  have he : T * Q = F * Q := by
    change (F + C₀ + (s : ℂ) • (C₀ * C₀)) * Q = F * Q
    rw [add_mul, add_mul, hCQ, smul_mul_assoc, mul_assoc, hCQ, mul_zero, smul_zero, add_zero, add_zero]
  exact ⟨hS U hU, spectralCut_eq_on_reducingProjection S B T F Q
    (QG.Scalar.Binding.BoundedBlockSpectrum.boundedSpectrum_operator _ _)
    (coarseFreeResolution_operator x hb) hQ hS hB he hU⟩

end QG.Scalar.Scattering
