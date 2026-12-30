import QG.Scalar.Scattering.Shifts.HardShiftComplexRow
import QG.Scalar.Scattering.Shifts.HardShiftMarkedPointwise

/-! The exact complex matrix entry in the incoming lab energy. This
puts the time phase in the outgoing lab-energy variable for the adjoint. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_shiftGuard measurable_shiftSpinEntry measurable_shiftIncoming
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

def hardShiftBareSample (c : Constants) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : Sector 2) (z : Sample) : ℂ :=
  if activeSample k z ∧ future (shifted c k i z.1) then
    ∑ s : Spins 2, (↑(∏ j : Fin 2, spinEntry c k i j z.1 z.2 (s j) (a j) : ℝ) : ℂ) *
      u (incoming c k i z.1 z.2) s
  else 0

set_option maxHeartbeats 700000 in
theorem measurable_hardShiftBareSample (c : Constants) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) {u : Sector 2} (hu : ∀ s, Measurable (fun p => u p s)) :
    Measurable (hardShiftBareSample c k i a u) := by
  have hmap : Measurable (fun z : Sample => (k,z)) := measurable_const.prodMk measurable_id
  have hI := (measurable_shiftIncoming c i).comp hmap
  have hM (s : Spins 2) : Measurable (fun z : Sample =>
      ∏ j : Fin 2, spinEntry c k i j z.1 z.2 (s j) (a j)) := by
    apply Finset.measurable_prod
    intro j _
    have hj : Measurable (fun y : Shell 3 × Sample =>
        spinEntry c y.1 i j y.2.1 y.2.2 (s j) (a j)) :=
      measurable_shiftSpinEntry c i j (s j) (a j)
    simpa only [Function.comp_def] using hj.comp hmap
  have hG : MeasurableSet {z : Sample | activeSample k z ∧ future (shifted c k i z.1)} :=
    (measurable_shiftGuard c i).preimage hmap
  have hterm (s : Spins 2) : Measurable (fun z : Sample =>
      (↑(∏ j : Fin 2, spinEntry c k i j z.1 z.2 (s j) (a j) : ℝ) : ℂ) *
        u (incoming c k i z.1 z.2) s) :=
    (Complex.continuous_ofReal.measurable.comp (hM s)).mul ((hu s).comp hI)
  exact (Finset.measurable_sum Finset.univ (fun s _ => hterm s)).piecewise hG measurable_const

theorem hardShiftSample_eq_bare (c : Constants) (k : Shell 3) (i : Fin 2)
    (a : Spins 2) (u : Sector 2) (z : Sample) :
    sample c k i a u z = (hardShiftRowWeight k z : ℂ) * hardShiftBareSample c k i a u z := by
  unfold sample hardShiftBareSample hardShiftRowWeight
  split_ifs <;> simp

private theorem hardShiftToIncoming_comp (c : Constants) (k : Shell 3) (hk : k 2 ≠ 0)
    (i : Fin 2) (z : Sample) : hardShiftToIncoming c k i (hardShiftToJitter c k i z) = z := by
  have hs : 0 < hardShiftJitterSlope c k := by
    unfold hardShiftJitterSlope
    apply div_pos (norm_pos_iff.mpr hk)
    unfold logFactor
    positivity
  have h₂ : (hardShiftToIncoming c k i (hardShiftToJitter c k i z)).2 = z.2 := rfl
  refine Prod.ext ?_ h₂
  change (shifted c k i ((z.1 - hardShiftBaseEnergy k i) / hardShiftJitterSlope c k)).1 = z.1
  rw [hardShift_shiftedEnergy_affine, mul_div_cancel₀ _ hs.ne']
  ring

theorem hardShiftFreeSample_integral_incoming (c : Constants) (k : Shell 3) (hk : k 2 ≠ 0)
    (i : Fin 2) (a : Spins 2) (t : ℝ) {u : Sector 2} (hu : ∀ s, Measurable (fun p => u p s)) :
    (∫ z, hardShiftFreePhase c t k i z * sample c k i a u z ∂sampleMeasure) =
    ∫ z, cis (t * (energy k - z.1) / c.hbar) *
        hardShiftBareSample c k i a u (hardShiftToJitter c k i z)
      ∂sampleMeasure.withDensity (hardShiftIncomingDensity c k i) := by
  let f : Sample → ℂ := fun z => hardShiftFreePhase c t k i z * hardShiftBareSample c k i a u z
  have hmap : Measurable (fun z : Sample => (k,z)) := measurable_const.prodMk measurable_id
  have hp := (measurable_hardShiftFreePhase c t i).comp hmap
  have hf : Measurable f := hp.mul (measurable_hardShiftBareSample c k i a hu)
  have hW : Measurable (fun z => (hardShiftRowWeight k z).toNNReal) :=
    (measurable_hardShiftRowWeight k).real_toNNReal
  calc
    _ = ∫ z, f z ∂hardShiftRowMeasure k := by
      have hμ : hardShiftRowMeasure k =
          sampleMeasure.withDensity (fun z => ((hardShiftRowWeight k z).toNNReal : ℝ≥0∞)) := rfl
      rw [hμ, integral_withDensity_eq_integral_smul hW]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only
        rw [hardShiftSample_eq_bare, NNReal.smul_def, Complex.real_smul,
          Real.coe_toNNReal _ (hardShiftRowWeight_nonneg k z)]
        unfold f
        ring
    _ = _ := by
      rw [hardShiftRowMeasure_integral_incoming c k hk i hf]
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        have hz := congrArg Prod.fst (hardShiftToIncoming_comp c k hk i z)
        change (shifted c k i (hardShiftToJitter c k i z).1).1 = z.1 at hz
        simp only [f, hardShiftFreePhase, hz]

end QG.Scalar.Scattering
