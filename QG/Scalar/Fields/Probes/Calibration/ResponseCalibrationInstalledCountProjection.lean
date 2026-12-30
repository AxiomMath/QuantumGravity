import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSpectatorRow
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount

/-! Read the raw spectator event via the original endpoint projections. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition FittedCartesianSymmetry Boson Removal
open private shellLegCount shellLegCount_append from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianCount
open private trialAnnularSectorEvent from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularProjections
open private installedRawRow_out installedRawRow_in from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawSpectatorRow

private theorem installedRawCountEvent {V : Set Space3} (p s q : ℕ)
    (a : Modes p) (z : Modes (s+q)) (ha : a.1 ∈ trialLegSet V p) :
    (Removal.join a z).1 ∈ trialAnnularSectorEvent V (s+p) q (p+(s+q)) ↔
      z ∈ installedSpectatorCount V s (s+q) := by
  have hN : p+(s+q) = s+p+q := by omega
  have ha' : shellLegCount V a.1 = p := by
    simp only [shellLegCount, Finset.filter_true_of_mem fun t _ => ha t, Finset.card_univ, Fintype.card_fin]
  change (p+(s+q) = s+p+q ∧ shellLegCount V (Fin.append a.1 z.1) = s+p) ↔
    shellLegCount V z.1 = s
  simp only [hN, true_and, shellLegCount_append, ha']
  omega

/-- On active legs the original total and active occupation projection
acts by the exact number of active momenta in the remaining raw list. -/
theorem installedRaw_annularProjection {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (p s q : ℕ) (v : H.E) :
    ∀ᵐ z : Modes p × Modes (s+q) ∂(dm p).prod (dm (s+q)),
      z.1.1 ∈ trialLegSet V p →
      raw (F.wave (p+(s+q)) (trialAnnularProjection F hV (s+p) q v)) z.1 z.2 =
        if z.2 ∈ installedSpectatorCount V s (s+q) then raw (F.wave (p+(s+q)) v) z.1 z.2 else 0 := by
  have hw := trialAnnularProjection_wave F hV (s+p) q (p+(s+q)) v
  have hp := (quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (p+(s+q)))))
    (ν := (count : Measure (Spins (p+(s+q)))))).ae hw
  filter_upwards [(join_preserving p (s+q)).quasiMeasurePreserving.ae hp] with z hz ha
  change F.wave (p+(s+q)) (trialAnnularProjection F hV (s+p) q v) (Removal.join z.1 z.2).1 =
    (trialAnnularSectorEvent V (s+p) q (p+(s+q))).indicator (F.wave (p+(s+q)) v)
      (Removal.join z.1 z.2).1 at hz
  by_cases h : z.2 ∈ installedSpectatorCount V s (s+q)
  · rw [indicator_of_mem ((installedRawCountEvent p s q z.1 z.2 ha).mpr h)] at hz
    simp only [ite_eq_left h, raw, congrFun hz]
  · rw [indicator_of_notMem ((installedRawCountEvent p s q z.1 z.2 ha).not.mpr h)] at hz
    simp only [ite_eq_right h, raw, congrFun hz, Pi.zero_apply, mul_zero]

/-- If the coefficient is carried by the active band, placing the two
original count projections at the endpoints represents the same raw row
with the full survivor measure used by the polarized position pairing. -/
theorem installedRawRow_countProjection {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (p n s q : ℕ)
    (K : Modes p → Modes n → ℂ) (v w : H.E)
    (hK : ∀ a b, K a b ≠ 0 → a.1 ∈ trialLegSet V p ∧ b.1 ∈ trialLegSet V n) :
    (∫ z, installedRawRowIntegrand F K v w z
      ∂((dm p).prod (dm n)).prod ((dm (s+q)).restrict (installedSpectatorCount V s (s+q)))) =
    ∫ z, installedRawRowIntegrand (m := s+q) F K
      (trialAnnularProjection F hV (s+n) q v) (trialAnnularProjection F hV (s+p) q w) z
      ∂((dm p).prod (dm n)).prod (dm (s+q)) := by
  let D := (univ : Set (Modes p × Modes n)) ×ˢ installedSpectatorCount V s (s+q)
  have hD : MeasurableSet D := MeasurableSet.univ.prod
    (measurable_fst (trialActiveCountEvent_measurable hV (s+q) s))
  have hMeasure : (((dm p).prod (dm n)).prod (dm (s+q))).restrict D =
      ((dm p).prod (dm n)).prod ((dm (s+q)).restrict (installedSpectatorCount V s (s+q))) := by
    rw [← prod_restrict, restrict_univ]
  rw [← hMeasure, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [(installedRawRow_out p n (s+q)).ae (installedRaw_annularProjection F hV p s q w),
    (installedRawRow_in p n (s+q)).ae (installedRaw_annularProjection F hV n s q v)] with z ho hi
  by_cases hzero : K z.1.1 z.1.2 = 0
  · by_cases hz : z ∈ D
    · rw [indicator_of_mem hz]
      simp only [installedRawRowIntegrand, hzero, zero_mul]
    · rw [indicator_of_notMem hz]
      simp only [installedRawRowIntegrand, hzero, zero_mul]
  · obtain ⟨ha,hb⟩ := hK _ _ hzero
    have hOut := ho ha
    have hIn := hi hb
    by_cases hz : z.2 ∈ installedSpectatorCount V s (s+q)
    · rw [indicator_of_mem (show z ∈ D from ⟨mem_univ _,hz⟩)]
      simp only [ite_eq_left hz] at hOut hIn
      simp only [installedRawRowIntegrand, hOut, hIn]
    · rw [indicator_of_notMem (show z ∉ D from fun h => hz h.2)]
      simp only [ite_eq_right hz] at hOut hIn
      simp only [installedRawRowIntegrand, hOut, hIn, map_zero, mul_zero]

end QG.Scalar.Scattering.ParticleCalibration
