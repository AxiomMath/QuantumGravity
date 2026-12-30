import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationCoefficient
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRowSymmetry

/-! The angular and reversal laws for the calibration. The outer and
inner pair have different radial weights. The cubic is odd under the
mate, even after its slots have been polarized. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel ContinuousMultilinearMap FittedTaylorWickSymmetry FittedGramSymmetry FittedCartesianSymmetry
open QG.Scalar.Binding
open BindingInternalRotation (spatial)
open BindingSourceRotation (spinWeight)
open private spinTensor spinDelta spinTensor_rotate spinDelta_rotate spinTensor_sign spinDelta_sign
  gram_rotation gram_sign gram_mate shellMotion_tail
  from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient

variable {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool) (L : ℝ) (A : TrialTaylorForm 3)
    (c : Constants)
local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "K" => coefficient B ε L A c
local notation "T" => column ε L A c j
local notation "G[" k "," l "]" =>
  trialLocalizedGram (patch L) (fun _ => 1) (pairTaper (Prod.fst (Prod.snd B))) (k 1) (l 1)
local notation "M[" k "," l "]" =>
  spinTensor spinDelta (spinTensor (G[k,l])
    (fun d e => T d e (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail l))))

private theorem exteriorWeight_motion (Q : Space3 ≃ₗᵢ[ℝ] Space3)
    (k : Shell (o+2)) (l : Shell (i+2)) :
    exteriorWeight B ε (ShellMotion Q (o+2) k, ShellMotion Q (i+2) l) =
      exteriorWeight B ε (k,l) := by
  have he (m : ℕ) (z : Shell m) (d : Fin m) : ShellMotion Q m z d = Q (z d) := rfl
  have ht (d : Fin 3) :
      trialSignedTail ε (ShellMotion Q (o+2) k) (ShellMotion Q (i+2) l) d =
        Q (trialSignedTail ε k l d) := by
    unfold trialSignedTail
    cases (trialSignedSlots ε).symm d <;> rfl
  have h : assigned B ε (ShellMotion Q (o+2) k, ShellMotion Q (i+2) l) ↔
      assigned B ε (k,l) := by
    simp only [assigned, he, ht, annulus_radial]
  unfold exteriorWeight
  by_cases hz : assigned B ε (k,l)
  · rw [ite_eq_left (h.mpr hz), ite_eq_left hz]
    simp only [he, Q.norm_map]
  · rw [ite_eq_right (mt h.mp hz), ite_eq_right hz]

variable (h : TailLaws (patch_measurable L) (measurable_const (a := (1 : ℝ)))
    (bandMask_measurable j) (fun _ => ⟨zero_le_one,le_rfl⟩) (bandMask_bounds j)
    (bandMask_compact j) ε (Complex.I • A) c)
include h

private theorem column_rotation (g : VacancySO3) (k : Shell o) (l : Shell i)
    (a : Spins o) (b : Spins i) :
    (∑ d, T a d (ShellMotion (spatial g) o k) (ShellMotion (spatial g) i l) *
      spinWeight (spatial g) d b) = ∑ d, spinWeight (spatial g) a d * T d b k l := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [column, tailKernel, trialLocalizedTaylorCoeff, smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm] using
    h.rotation g k l a b

private theorem column_sign (k : Shell o) (l : Shell i) (a : Spins o) (b : Spins i) :
    T a b k l * RowSign.weight b = RowSign.weight a * T a b k l := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [column, tailKernel, trialLocalizedTaylorCoeff, smul_apply, smul_eq_mul,
    mul_assoc, mul_left_comm] using h.sign k l a b

private theorem column_mate (k : Shell o) (l : Shell i) (a : Spins o) (b : Spins i) :
    T a b (-k) (-l) = -conj (T a b k l) := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  simpa only [column, tailKernel, trialLocalizedTaylorCoeff, smul_apply, smul_eq_mul,
    map_mul, Complex.conj_I, neg_mul, mul_neg] using
    h.mate k l a b

set_option maxHeartbeats 1200000 in
theorem coefficient_rotation : RotationLaw c K := by
  intro g k l _ a b
  let Q := spatial g
  let k' := ShellMotion Q (o+2) k
  let l' := ShellMotion Q (i+2) l
  have hw : trialPairEnergyWeights c (k' 0) (l' 0) (k' 1) (l' 1) =
      trialPairEnergyWeights c (k 0) (l 0) (k 1) (l 1) := by
    have he (m : ℕ) (z : Shell m) (d : Fin m) : ShellMotion Q m z d = Q (z d) := rfl
    simp only [k', l', he, trialPairEnergyWeights, Q.norm_map]
  have hm : (∑ d, M[k',l'] a d * spinWeight Q d b) =
      ∑ d, spinWeight Q a d * M[k,l] d b := by
    apply spinTensor_rotate Q (spinDelta_rotate Q)
    apply spinTensor_rotate Q (gram_rotation (patch_measurable L)
      (measurable_const (a := (1 : ℝ))) (pairTaper_measurable B.2.1)
      (fun _ => ⟨zero_le_one,le_rfl⟩) (pairTaper_bounds B.2.1) (pairTaper_compactSupport B.2.1)
      (patch_radial L) (fun _ _ => rfl) (pairTaper_radial _) g (k 1) (l 1))
    intro d e
    simpa only [k', l', shellMotion_tail, Q] using column_rotation ε L A c h g
      (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail l)) d e
  change (∑ d, K a d (k',l') * spinWeight Q d b) =
    ∑ d, spinWeight Q a d * K d b (k,l)
  have hw' : exteriorWeight B ε (k',l') = exteriorWeight B ε (k,l) :=
    exteriorWeight_motion B ε Q k l
  simp only [coefficient, density, hw, hw', mul_assoc]
  simp_rw [← Finset.mul_sum]
  rw [hm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem coefficient_sign : ScalarSignLaw c K := by
  intro k l _ a b
  have ht := spinTensor_sign spinDelta_sign
    (spinTensor_sign (gram_sign (g := patch L) (θ := fun _ => 1) (θ' := pairTaper B.2.1)
      (k 1) (l 1)) (column_sign ε L A c h (Fin.tail (Fin.tail k)) (Fin.tail (Fin.tail l)))) a b
  rw [coefficient, density, mul_assoc, mul_assoc, ht,
    mul_left_comm (RowSign.weight a), mul_left_comm (RowSign.weight a)]

theorem coefficient_mate : OddMateLaw c K := by
  intro k l _ a b
  have ht (m : ℕ) (z : Shell (m+1)) : Fin.tail (-z) = -Fin.tail z := rfl
  have hd : conj (spinDelta (a 0) (b 0)) = spinDelta (a 0) (b 0) := by
    by_cases h' : a 0 = b 0 <;> simp [spinDelta, h']
  have hw : exteriorWeight B ε (-k,-l) = exteriorWeight B ε (k,l) :=
    exteriorWeight_motion B ε (LinearIsometryEquiv.neg ℝ) k l
  simp only [coefficient, density, hw, Pi.neg_apply, trialPairEnergyWeights, norm_neg, map_mul,
    Complex.conj_ofReal, spinTensor, ht, column_mate ε L A c h, hd, mul_neg,
    gram_mate (θ := fun _ => 1) (fun _ _ => rfl) (pairTaper_radial B.2.1)]

end QG.Scalar.Scattering.ParticleCalibration
