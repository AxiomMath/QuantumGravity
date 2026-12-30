import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingTransported
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickValue
import QG.Scalar.Fields.Energy.Traces.RegularEnergyLocalization
import QG.Scalar.Geometry.Radial.Mesh.RadialStageTube

/-! The divided two-removal factors on a scaled native coherent label
give the uncompressed exterior probe power. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace NNReal

namespace QG.Scalar.Fields

open ScalarModel BH Boson
open QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open NativeAntiWickCoherent
open private regularPairingSpaceUnitary_label from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarAntiWickPairingTranslation

variable {H : Hilbert} {ι : Type*} [Fintype ι]

private theorem regularPairing_translate_pair (y : Space3) (a z : Amp) :
    pairAmp (DS.translate (-y) a) z = pairAmp a (DS.translate y z) := by
  have he : DS.translate y (DS.translate (-y) a) = a := by
    rw [translate_add, add_neg_cancel]
    funext k p
    simp [DS.translate, cis]
  have h := space_pair y (DS.translate (-y) a) z
  simpa only [← regularPairingSpaceUnitary_label, he] using h.symm

private theorem regularPairing_translate_smul (y : Space3) (t : ℂ) (z : Amp) :
    DS.translate y (t • z) = t • DS.translate y z := by
  funext k p
  simp only [DS.translate, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem regularPairing_scale_label (P : DS.Modes) (j : ℕ) (z : Amp) (y : Space3) :
    (r j)⁻¹ • label P (DS.translate y ((r j : ℂ) • z)) = label P (DS.translate y z) := by
  have hr : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold r; positivity)
  ext i
  change (↑((r j)⁻¹) : ℂ) * pairAmp (P.b i) (DS.translate y ((r j : ℂ) • z)) = _
  rw [regularPairing_translate_smul, pair_smul_right, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ hr, one_mul]
  rfl

/-- Both divided ladders recover the physical exterior probes on the
unscaled native label. -/
theorem regularCoherentPairValue_native (j : ℕ) {a b z : Amp}
    (ha : Amplitude a) (hb : Amplitude b) (hz : Amplitude z) (y : Space3) :
    regularCoherentPairValue j a b ((r j : ℂ) • z) y =
      pairAmp a (DS.translate y z) * pairAmp b (DS.translate y z) := by
  have hr : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold r; positivity)
  rw [regularCoherentPairValue_eq_pairAmp j ha hb (amplitude_smul _ hz),
    pair_smul_right, pair_smul_right, mul_comm (↑(r j) : ℂ), mul_div_cancel_right₀ _ hr,
    mul_comm (↑(r j) : ℂ), mul_div_cancel_right₀ _ hr,
    regularPairing_translate_pair, regularPairing_translate_pair]

/-- Summing the pair densities restores the square of the exterior
probe power before the finite Gram-mesh compression. -/
theorem regularCoherentPairValue_sum_native (j : ℕ) (probe : ι → Amp)
    (hp : ∀ i, Amplitude (probe i)) {z : Amp} (hz : Amplitude z) (y : Space3) :
    (∑ i : ι, ∑ k : ι, ‖regularCoherentPairValue j (probe i) (probe k) ((r j : ℂ) • z) y‖^2) =
      regularEnergyProbePower probe (DS.translate y z)^2 := by
  simp_rw [regularCoherentPairValue_native j (hp _) (hp _) hz, norm_mul, mul_pow]
  rw [regularEnergyProbePower, pow_two, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm

private theorem regularPairing_label_continuous (P : DS.Modes) {z : Amp} (hz : Amplitude z) :
    Continuous fun y : Space3 => label P (DS.translate y z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin P.d => ℂ)).comp
  exact continuous_pi fun i => pair_translate_continuous (P.valid i) hz

private theorem regularPairing_native_weighted_integrable (P : DS.Modes) (j : ℕ)
    {a b z : Amp} (hz : Amplitude z) (B : MeshSpace P → ℝ) (hB : Continuous B)
    (hcomp : HasCompactSupport B)
    (hLp : MemLp (regularCoherentPairValue j a b ((r j : ℂ) • z)) 2 volume) :
    Integrable (fun y : Space3 => ‖regularCoherentPairValue j a b ((r j : ℂ) • z) y‖^2 *
      B (label P (DS.translate y z))) := by
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuous hB
  let w := fun y : Space3 => B (label P (DS.translate y z))
  have hw := hB.comp (regularPairing_label_continuous P hz)
  let value := regularCoherentPairValue j a b ((r j : ℂ) • z)
  have hValue := hLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  refine (hValue.mul_const C).mono' (hLp.aestronglyMeasurable.norm.pow 2 |>.mul
    hw.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  change ‖‖value y‖^2 * w y‖ ≤ ‖value y‖^2 * C
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC _) (sq_nonneg _)

/-- The ideal translated pair density has the same spatial integral as the
nonlinear term of the native fit with the compact coordinate symbol. -/
theorem regularCoherentPairValue_native_integral (P : DS.Modes) (j : ℕ) (probe : ι → Amp)
    (hp : ∀ i, Amplitude (probe i)) {z : Amp} (hz : Amplitude z)
    (B : MeshSpace P → ℝ) (hB : Continuous B) (hcomp : HasCompactSupport B)
    (hLp : ∀ i k, MemLp (regularCoherentPairValue j (probe i) (probe k) ((r j : ℂ) • z)) 2 volume) :
    (∑ i : ι, ∑ k : ι, ∫ y : Space3,
        ‖regularCoherentPairValue j (probe i) (probe k) ((r j : ℂ) • z) y‖^2 *
          B (label P (DS.translate y z))) =
      ∫ y : Space3, regularEnergyProbePower probe (DS.translate y z)^2 *
        B (label P (DS.translate y z)) := by
  let w (i k : ι) (y : Space3) :=
    ‖regularCoherentPairValue j (probe i) (probe k) ((r j : ℂ) • z) y‖^2 *
      B (label P (DS.translate y z))
  have hI (i k : ι) : Integrable (w i k) :=
    regularPairing_native_weighted_integrable P j hz B hB hcomp (hLp i k)
  change (∑ i : ι, ∑ k : ι, ∫ y : Space3, w i k y) = _
  calc
    _ = ∑ i : ι, ∫ y : Space3, ∑ k : ι, w i k y := by
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum Finset.univ fun k _ => hI i k).symm
    _ = ∫ y : Space3, ∑ i : ι, ∑ k : ι, w i k y :=
      (integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ => hI i k).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [w, ← Finset.sum_mul, regularCoherentPairValue_sum_native j probe hp hz]

end QG.Scalar.Fields
