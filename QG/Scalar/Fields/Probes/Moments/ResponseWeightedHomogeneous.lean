import QG.Scalar.Fields.Probes.Moments.ResponseWeightedKernel
import QG.Scalar.Fields.Probes.Moments.ResponseLabelDilation

/-! The weighted Hilbert--Schmidt estimate with the homogeneous contracted label. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open QG.Boson ScalarModel WhiteSymbol Removal
open private responseFibre_plane_le from QG.Scalar.Fields.Probes.Moments.ResponseWeightedKernel

private theorem response_contracted_square (g : Amp) (a : Component) (z : Space3) :
    ‖g z a‖ ^ 2 * ‖z‖ ^ (-16 / 15 : ℝ) = ‖weightAmp responseContractedWeight g z a‖ ^ 2 := by
  have hpow : (responseContractedWeight z) ^ 2 = ‖z‖ ^ (-16 / 15 : ℝ) := by
    unfold responseContractedWeight
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  rw [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by unfold responseContractedWeight; positivity), mul_pow, hpow, mul_comm]

set_option maxHeartbeats 1000000 in
/-- The first-leg contraction in the installed removal API satisfies the
    weighted bound on Lebesgue momentum pairs. The contracted label is
    measured at its homogeneous weight, uniformly through `B`. -/
theorem response_firstLeg_weighted_homogeneous : ∃ D : ℝ, 0 < D ∧ ∀ {K : Shell 3 → ℂ} {B : ℝ},
    0 ≤ B → Measurable K →
    (∀ k, (∑ j, k j = 0) → ‖K k‖ ≤ B / Real.sqrt (responseMinRadius k)) →
    ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp responseContractedWeight g) → ∀ a : Component,
      MemLp (responseWeightedPlane (firstLeg a K g)) 2 volume ∧
        (∫ p, ‖responseWeightedPlane (firstLeg a K g) p‖ ^ 2) ≤
          (D * B ^ 2) * normAmp (weightAmp responseContractedWeight g) ^ 2 := by
  obtain ⟨D, hD, hFibre⟩ := response_weighted_fibre
  refine ⟨D, hD, fun {K B} _hB hKm hK {g} hg hw a => ?_⟩
  let F (p : MomentumPair) := (B ^ 2 * ‖g p.1 a‖ ^ 2) * responseFibre (-p.1) p.2
  let G (z : Space3) := (D * B ^ 2) * ‖weightAmp responseContractedWeight g z a‖ ^ 2
  have hFg : AEStronglyMeasurable (fun p : MomentumPair => ‖g p.1 a‖ ^ 2) volume :=
    ((hg.1 a).aestronglyMeasurable.norm.pow 2).comp_fst
  have hsign : Measurable (fun p : MomentumPair => (-p.1, p.2)) := by fun_prop
  have hFf : Measurable (fun p : MomentumPair => responseFibre (-p.1) p.2) :=
    measurable_responseFibre.comp hsign
  have hFm : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_const.mul hFg).mul hFf.aestronglyMeasurable
  have hG : Integrable G volume := ((hw.1 a).integrable_norm_pow (by decide)).const_mul _
  have hFn (z u : Space3) : 0 ≤ F (z, u) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (responseFibre_nonneg _ _)
  have hFibInt (z : Space3) : Integrable (fun u => F (z, u)) volume := by
    change Integrable (fun u => (B ^ 2 * ‖g z a‖ ^ 2) * responseFibre (-z) u) volume
    exact ((hFibre (-z)).1).const_mul _
  have hFibBound (z : Space3) : (∫ u, F (z, u)) ≤ G z := by
    change (∫ u, (B ^ 2 * ‖g z a‖ ^ 2) * responseFibre (-z) u) ≤ _
    have hf := (hFibre (-z)).2
    rw [norm_neg] at hf
    rw [integral_const_mul]
    calc
      _ ≤ (B ^ 2 * ‖g z a‖ ^ 2) * (D * ‖z‖ ^ (-16 / 15 : ℝ)) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (D * B ^ 2) * (‖g z a‖ ^ 2 * ‖z‖ ^ (-16 / 15 : ℝ)) := by ring
      _ = G z := by
        rw [response_contracted_square]
  have hFi : Integrable F volume := by
    apply (integrable_prod_iff hFm).mpr
    refine ⟨ae_of_all _ hFibInt, hG.mono' hFm.norm.integral_prod_right' (ae_of_all _ fun z => ?_)⟩
    have he : (∫ u, ‖F (z, u)‖) = ∫ u, F (z, u) :=
      integral_congr_ae (ae_of_all _ fun u => Real.norm_of_nonneg (hFn z u))
    rw [he, Real.norm_of_nonneg (integral_nonneg (hFn z))]
    exact hFibBound z
  have hiG : (∫ p, F p) ≤ ∫ z, G z := by
    change (∫ p, F p ∂(volume : Measure Space3).prod volume) ≤ _
    rw [integral_prod _ hFi]
    exact integral_mono hFi.integral_prod_left hG hFibBound
  let T (p : MomentumPair) := (-p.1 - p.2, p.1)
  have hT : MeasurePreserving T volume volume := plane_pair 2 0 (by decide)
  have hFT : Integrable (fun p => F (T p)) volume := hT.integrable_comp_of_integrable hFi
  let L := responseWeightedPlane (firstLeg a K g)
  have hW : Measurable (fun k : Space3 => ((‖k‖ ^ (-23 / 30 : ℝ) : ℝ) : ℂ)) := by fun_prop
  have hLm : AEStronglyMeasurable L volume :=
    ((firstLeg_meas a hKm hg).mul (hW.comp measurable_fst).aestronglyMeasurable).mul
      (hW.comp measurable_snd).aestronglyMeasurable
  have hdom (p : MomentumPair) : ‖L p‖ ^ 2 ≤ F (T p) := by
    have h := responseFibre_plane_le hK g a p
    simpa only [L, F, T, show -(-p.1 - p.2) = p.1 + p.2 by abel] using h
  have hLi : MemLp L 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hLm).mpr
    refine hFT.mono' (hLm.norm.pow 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom p
  refine ⟨hLi, (integral_mono (hLi.integrable_norm_pow (by decide)) hFT hdom).trans ?_⟩
  rw [plane_integral_comp hT hFm]
  apply hiG.trans
  rw [show (∫ z, G z) = (D * B ^ 2) * ∫ z, ‖weightAmp responseContractedWeight g z a‖ ^ 2 from
    integral_const_mul _ _]
  exact mul_le_mul_of_nonneg_left (component_sq_le a hw) (by positivity)

end QG.Scalar.Fields
