import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondBlock
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial

/-! The second bounded energy test has both strong free limits on the
actual coarse row. Its Gram terms include the leakage out of that row. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private tendsto_apply_uniformly_bounded delayFreeConjugate_bound
  from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private trialEnergyClamp trialEnergyClamp_continuous coarseFreeResolution
  coarseFreeResolution_operator coarseFreeEnergy_selfAdjoint coarseFreeEnergy_free
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c)

private def strongFreeLimit (out : Bool) (A B : Op x.H) : Prop :=
  ∀ v, Tendsto (fun t => delayFreeConjugate x A t v) (times out) (𝓝 (B v))

private theorem strongFreeLimit.mul {x : Realized c} {out : Bool} {A B C D : Op x.H}
    (hA : strongFreeLimit x out A B) (hC : strongFreeLimit x out C D) :
    strongFreeLimit x out (A * C) (B * D) := by
  intro v
  refine (tendsto_apply_uniformly_bounded (delayFreeConjugate_bound x A) (hC v) (hA (D v))).congr
    fun t => ?_
  simp only [delayFreeConjugate_apply, mul_apply_eq_comp, delay_free_cancel]

private theorem strongFreeLimit.add {x : Realized c} {out : Bool} {A B C D : Op x.H}
    (hA : strongFreeLimit x out A B) (hC : strongFreeLimit x out C D) :
    strongFreeLimit x out (A + C) (B + D) := by
  intro v
  simpa only [delayFreeConjugate_apply, add_apply, map_add] using (hA v).add (hC v)

private theorem strongFreeLimit.sub {x : Realized c} {out : Bool} {A B C D : Op x.H}
    (hA : strongFreeLimit x out A B) (hC : strongFreeLimit x out C D) :
    strongFreeLimit x out (A - C) (B - D) := by
  intro v
  simpa only [delayFreeConjugate_apply, sub_apply, map_sub] using (hA v).sub (hC v)

private theorem strongFreeLimit.smul {x : Realized c} {out : Bool} {A B : Op x.H}
    (hA : strongFreeLimit x out A B) (s : ℂ) :
    strongFreeLimit x out (s • A) (s • B) := by
  intro v
  simpa only [delayFreeConjugate_apply, _root_.smul_apply, map_smul]
    using (hA v).const_smul s

private theorem strongFreeLimit.one (out : Bool) : strongFreeLimit x out 1 1 := by
  intro v
  refine tendsto_const_nhds.congr fun t => ?_
  simpa only [delayFreeConjugate_apply, one_apply_eq_self, neg_neg] using
    (delay_free_cancel x (-t) v).symm

private theorem strongFreeLimit.zero_iff {A : Op x.H} :
    (∀ out, strongFreeLimit x out A 0) ↔ Canonical.CellFrame.decaysOnFree x A := by
  simp only [strongFreeLimit, zero_apply]
  constructor
  · intro h out v
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [delayFreeConjugate_apply, free_norm, times] using tendsto_zero_iff_norm_tendsto_zero.mp (h out v)
  · intro h out v
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [delayFreeConjugate_apply, free_norm, times] using tendsto_zero_iff_norm_tendsto_zero.mp (h out v)

/-- Extend the second operator to the ambient space using the bounded free
energy on the orthogonal complement of its coarse row. -/
def secondTrialFreeExtension (U E C : Op x.H) (s : ℝ) : Op x.H :=
  secondTrialBlock U E C s + (1 - U) * E * (1 - U)

theorem secondTrialFreeExtension_selfAdjoint {U E C : Op x.H}
    (hU : IsStarProjection U) (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ) :
    IsSelfAdjoint (secondTrialFreeExtension x U E C s) := by
  refine (secondTrialBlock_selfAdjoint hU hE hC s).add ?_
  have hD : IsSelfAdjoint (1 - U) := hU.one_sub.isSelfAdjoint
  change star ((1 - U) * E * (1 - U)) = _
  rw [star_mul, star_mul, hD.star_eq, hE.star_eq, mul_assoc]

private theorem secondTrialFreeExtension_decay {U Q E C : Op x.H}
    (hU : IsStarProjection U) (hQ : IsStarProjection Q) (hE : IsSelfAdjoint E)
    (hC : IsSelfAdjoint C) (hEQ : Commute E Q) (s : ℝ)
    (hUfree : ∀ out v, Tendsto (fun t => delayFreeConjugate x U t v) (times out) (𝓝 (Q v)))
    (hEfree : ∀ t, delayFreeConjugate x E t = E)
    (hCfree : Canonical.CellFrame.decaysOnFree x C) :
    Canonical.CellFrame.decaysOnFree x (secondTrialFreeExtension x U E C s - E) := by
  rw [← strongFreeLimit.zero_iff]
  intro out
  have hU' : strongFreeLimit x out U Q := hUfree out
  have hC' := (strongFreeLimit.zero_iff x).2 hCfree out
  have hE' : strongFreeLimit x out E E := fun v => by
    simpa only [hEfree] using tendsto_const_nhds (x := E v)
  have hD := (strongFreeLimit.one x out).sub hU'
  have hF := hU'.mul ((hE'.add hC').mul hU')
  have hK := (hU'.mul hC').mul (hC'.mul hU')
  have hJ := ((hU'.mul hE').mul hD).mul ((hD.mul hE').mul hU')
  have hT := (((hF.add ((hK.add hJ).smul (s : ℂ))).add ((hD.mul hE').mul hD)).sub hE')
  have hQ₀ : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ.isIdempotentElem.eq, sub_self]
  have hLeak : (1 - Q) * E * Q = 0 := by rw [mul_assoc, hEQ.eq, ← mul_assoc, hQ₀, zero_mul]
  have hDiag : Q * (E * Q) + (1 - Q) * E * (1 - Q) = E := by
    have hD : Commute E (1 - Q) := (Commute.one_right E).sub_right hEQ
    have h₁ : Q * (E * Q) = E * Q := by
      rw [← mul_assoc, hEQ.symm.eq, mul_assoc, hQ.isIdempotentElem.eq]
    have h₂ : (1 - Q) * E * (1 - Q) = E * (1 - Q) := by
      rw [hD.symm.eq, mul_assoc, hQ.one_sub.isIdempotentElem.eq]
    rw [h₁, h₂, ← mul_add, show Q + (1 - Q) = 1 by abel, mul_one]
  simp only [add_zero, mul_zero, zero_mul, hLeak,
    smul_zero, hDiag, sub_self] at hT
  rw [secondTrialFreeExtension, secondTrialBlock, secondTrialGram]
  simpa only [star_mul, hU.isSelfAdjoint.star_eq, hC.star_eq, hE.star_eq,
    star_sub, star_one, ← mul_assoc] using hT

private theorem trialEnergyClamp_preimage_Iio {b p : ℝ} (hp : 0 < p) (hp' : p < 32*b) :
    trialEnergyClamp b ⁻¹' Iio p = Iio p := by
  ext e
  change max 0 (min e (32*b)) < p ↔ e < p
  rw [max_lt_iff, min_lt_iff]
  simp only [hp, not_lt_of_ge hp'.le, or_false, true_and]

private theorem trialEnergyClamp_preimage_point {b p : ℝ} (hp : 0 < p) (hp' : p < 32*b) :
    trialEnergyClamp b ⁻¹' {p} = {p} := by
  ext e
  change max 0 (min e (32*b)) = p ↔ e = p
  constructor
  · intro h
    have hm : min e (32*b) = p := by
      rcases le_or_gt (min e (32*b)) 0 with hs | hs
      · rw [max_eq_left hs] at h
        linarith
      · rwa [max_eq_right hs.le] at h
    rcases le_or_gt e (32*b) with he | he
    · simpa only [min_eq_left he] using hm
    · rw [min_eq_right he.le] at hm
      linarith
  · intro he
    rw [he, min_eq_left hp'.le, max_eq_right hp.le]

/-- The second energy cut tends strongly to the sharp free energy cut
at every positive threshold below the cap, at both signed ends. -/
theorem secondTrialFreeExtension_cut_tendsto {U Q C : Op x.H} {b p : ℝ}
    (hb : 0 < b) (hp : 0 < p) (hp' : p < 32*b)
    (hU : IsStarProjection U) (hQ : IsStarProjection Q)
    (hEQ : Commute (coarseFreeEnergy x b) Q) (hC : IsSelfAdjoint C) (s : ℝ)
    (hUfree : ∀ out v, Tendsto (fun t => delayFreeConjugate x U t v) (times out) (𝓝 (Q v)))
    (hCfree : Canonical.CellFrame.decaysOnFree x C) (out : Bool) (v : x.H.E) :
    let E := coarseFreeEnergy x b
    let T := secondTrialFreeExtension x U E C s
    let hT := secondTrialFreeExtension_selfAdjoint x hU (coarseFreeEnergy_selfAdjoint x hb) hC s
    Tendsto (fun t => delayFreeConjugate x ((boundedSpectrum T hT).P (Iio p)) t v)
      (times out) (𝓝 (x.F.energy.P (Iio p) v)) := by
  dsimp only
  have he : (coarseFreeResolution x b).P (Iio p) = x.F.energy.P (Iio p) := by
    change x.F.energy.P (trialEnergyClamp b ⁻¹' Iio p) = _
    rw [trialEnergyClamp_preimage_Iio hp hp']
  rw [← he]
  refine freeTrialProjection_tendsto x (boundedSpectrum_operator _ _) (coarseFreeResolution_operator x hb)
    (coarseFreeEnergy_free x hb) out
    (secondTrialFreeExtension_decay x hU hQ (coarseFreeEnergy_selfAdjoint x hb) hC hEQ s
      hUfree (coarseFreeEnergy_free x hb) hCfree) measurableSet_Iio v ?_
  rw [frontier_Iio]
  change Measure.map (trialEnergyClamp b) (x.F.energy.law v) {p} = 0
  rw [Measure.map_apply (trialEnergyClamp_continuous b).measurable (measurableSet_singleton p),
    trialEnergyClamp_preimage_point hp hp', freeEnergy_positive_point_law c x hp]

end QG.Scalar.Scattering
