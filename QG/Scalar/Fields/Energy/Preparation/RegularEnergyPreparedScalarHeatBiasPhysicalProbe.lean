import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasPhysical
import QG.Scalar.Geometry.CalibrationNative.NativeProbeFourthMoment

/-! Square integrability and the exact total mass of the physical
divided probe pairs on the dilated native column. -/

noncomputable section

open Filter MeasureTheory
open scoped NNReal

namespace QG.Scalar.Fields

open ScalarModel BH Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry (pair_translate_continuous)
open QG.Scalar.Geometry.NativeProbeRegularity

/-- The actual physical coherent pair profiles are square-integrable.
Their combined squared norm is the native quartic probe mass times the
same physical volume Jacobian as the symbol integral. -/
theorem regularPhysicalEnergyFit_pair_mass {s : Schedule} {j : ℕ} (S : Stage s j)
    {L : ℝ} (hL : 0 < L) {z : Amp} (hz : Amplitude z) :
    let probe := fun i => dilate L (S.probe i)
    let f := (r j : ℂ) • dilate L z
    let value := fun i k => regularCoherentPairValue j (probe i) (probe k) f
    (∀ i k, MemLp (value i k) 2 volume) ∧
      (∑ i, ∑ k, ∫ y : Space3, ‖value i k y‖ ^ 2) =
        L ^ 3 * ∫ y : Space3, probePower S.probe (DS.translate y z) ^ 2 := by
  intro probe f value
  let N (y : Space3) := probePower S.probe (DS.translate y z) ^ 2
  let W (y : Space3) := regularEnergyProbePower probe (DS.translate y (dilate L z)) ^ 2
  have hp : ∀ i, Amplitude (probe i) := fun i => dilate_valid hL (S.probes i).1.1
  have hzphys := dilate_valid hL hz
  have hPull (y : Space3) : W y = N (L⁻¹ • y) := by
    have hy : L • (L⁻¹ • y) = y := by
      rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have h := regularPhysicalEnergyFit_probePower S hL (L⁻¹ • y) z
    rw [hy] at h
    exact congrArg (· ^ 2) h
  have hN : Integrable N := integrable_native_probe_square S hz
  have hW : Integrable W :=
    (hN.comp_smul (inv_ne_zero hL.ne')).congr (ae_of_all _ fun y => (hPull y).symm)
  have hSum (y : Space3) : (∑ i, ∑ k, ‖value i k y‖ ^ 2) = W y :=
    regularCoherentPairValue_sum_native j probe hp hzphys y
  have hCont (i k : Fin S.count) : Continuous (value i k) := by
    change Continuous (regularCoherentPairValue j (probe i) (probe k) f)
    rw [show f = (r j : ℂ) • dilate L z from rfl,
      funext (regularCoherentPairValue_native j (hp i) (hp k) hzphys)]
    exact (pair_translate_continuous (hp i) hzphys).mul
      (pair_translate_continuous (hp k) hzphys)
  have hMass (i k : Fin S.count) : Integrable (fun y => ‖value i k y‖ ^ 2) := by
    refine hW.mono' (((hCont i k).norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hSum]
    refine (Finset.single_le_sum (f := fun l => ‖value i l y‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ k, ‖value i k y‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨fun i k => (memLp_two_iff_integrable_sq_norm (hCont i k).aestronglyMeasurable).2
    (hMass i k), ?_⟩
  have hRow (i : Fin S.count) :
      (∑ k, ∫ y : Space3, ‖value i k y‖ ^ 2) = ∫ y : Space3, ∑ k, ‖value i k y‖ ^ 2 :=
    (integral_finsetSum _ fun k _ => hMass i k).symm
  simp_rw [hRow]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun k _ => hMass i k)]
  simp_rw [hSum, hPull]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume N hL.le,
    finrank_euclideanSpace_fin, smul_eq_mul]

end QG.Scalar.Fields
