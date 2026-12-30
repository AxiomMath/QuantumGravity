import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularInput
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSymmetrize
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing

/-! The normalized annular restriction and the Fock symmetrizer are
adjoint under the original Cartesian inner products. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialAnnularSpinAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension

theorem trialAnnularInput_extend_pairing {V : Set Space3} (hV : MeasurableSet V) {p q : ℕ}
    {w : Sector (p+q)} (hw : SymmetricSector w)
    (g : Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q)) :
    ⟪trialAnnularInput hw, g⟫_ℂ =
      sectorInner w (trialAnnularExtend V (fun z i => g z i)) := by
  let μ := trialAnnularMeasure V p q
  let e := trialAnnularAppend p q
  let f := trialAnnularSpinAppend p q
  let A := trialActivePattern V (trialAnnularPattern p q)
  let z : Sector (p+q) := fun k i => g (e.symm k) (f.symm i)
  let r : ℝ := Real.sqrt ((p+q).choose p : ℝ)
  have hA := trialActivePattern_measurable hV (trialAnnularPattern p q)
  have he : MeasurePreserving e μ (volume.restrict A) := trialAnnularAppend_measurePreserving hV p q
  have hlabel : ∀ i, MemLp ((trialAnnularLabelled V (fun k j => g k j)) · i) 2 volume := by
    intro i
    have h : MemLp (A.indicator (z · i)) 2 (volume : Measure (Shell (p+q))) := by
      rw [memLp_indicator_iff_restrict hA.nullMeasurableSet]
      exact ((EuclideanSpace.proj (f.symm i) : EuclideanSpace ℂ (Spins p × Spins q) →L[ℂ] ℂ).comp_memLp' (Lp.memLp g)).comp_measurePreserving (he.symm e)
    refine (memLp_congr_ae (Eventually.of_forall fun k => ?_)).mp h
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
      exact (congrFun (indicator_of_mem hk z) i).symm
    · rw [indicator_of_notMem hk]
      exact (congrFun (indicator_of_notMem hk z) i).symm
  rw [trialAnnularExtend_eq_symmetrize, sectorInner_const_smul_right,
    sectorInner_symmetrize_right hw hlabel, L2.inner_def]
  change (∫ k, ⟪trialAnnularInput hw k, g k⟫_ℂ ∂μ) =
    (r : ℂ) * ∫ k, ∑ i, conj (w k i) * (A.indicator z) k i
  have hId : (fun k => ∑ i, conj (w k i) * (A.indicator z) k i) =
      A.indicator (fun k => ∑ i, conj (w k i) * z k i) := by
    funext k
    by_cases hk : k ∈ A
    · simp [indicator_of_mem hk]
    · simp [indicator_of_notMem hk]
  rw [hId, integral_indicator hA, ← he.integral_comp e.measurableEmbedding, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (trialAnnularInput_ae_eq (V := V) hw)] with k hk
  rw [PiLp.inner_apply, ← f.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply', hk i]
  change conj ((r : ℂ) * w (Fin.append k.1 k.2) (f i)) * g k i =
    (r : ℂ) * (conj (w (e k) (f i)) * g (e.symm (e k)) (f.symm (f i)))
  rw [e.symm_apply_apply, f.symm_apply_apply]
  change conj ((r : ℂ) * w (Fin.append k.1 k.2) (f i)) * g k i =
    (r : ℂ) * (conj (w (trialAnnularAppend p q k) (f i)) * g k i)
  rw [trialAnnularAppend_apply, map_mul, Complex.conj_ofReal, mul_assoc]

end QG.Scalar.Scattering
