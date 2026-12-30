import QG.Scalar.Fields.Energy.Traces.RegularForm

/-! A core estimate for the rounded residual and fitted rows of the original compression. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson Recognition Spectral Fields
open ScalarModel.BH hiding Compression Windows compressedForm corrected
open Canonical.BH (corrected)
open private roundingRows_absorbed from QG.Scalar.Fields.Energy.Traces.RegularForm

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

/-- On the free core, the rounded residual and fitted square sums are bounded
by twice the original compressed mean. -/
theorem lineCore_rows (d : Canonical.BH.Compression x J s)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hI : GuardInput S d.guard d.P d.G)
    {κ : ℝ} (hκ : 0 < κ) (hgap : 2 * d.guard.base ^ (-1 / 128 : ℝ) ≤ κ / 4)
    (hfit : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, 2 * r s.floor ≤ e / c.mass) →
      ENNReal.ofReal κ * fittedPowerMoment x v ≤
        ∑' j, ENNReal.ofReal (‖fittedColumn d.windows j v‖ ^ 2))
    (hcorr : ∀ v : x.H.E, (∀ᵐ e ∂x.F.energy.law v, d.guard.base ≤ e / c.mass) →
      (∑' j, ENNReal.ofReal (correctionMajorant d.windows v j)) ≤
        ENNReal.ofReal (κ / 4) * fittedPowerMoment x v)
    (v : x.H.E) (hv : core x v) :
    let A := d.guard.a
    let T := d.G * d.guard.guardOp * d.P
    (∑' j, ENNReal.ofReal (‖(spectralRootRow A j * roundedResidual d.P T) v‖ ^ 2)) +
      (∑' j, ENNReal.ofReal (‖fittedColumn d.windows j (T v)‖ ^ 2)) ≤
      ENNReal.ofReal (2 * rawMean d.C v) := by
  let A := d.guard.a
  let T := d.G * d.guard.guardOp * d.P
  let E := (roundingGapObservable c).spectral S
  let R (j : ℕ) := ‖(spectralRootRow A j * roundedResidual d.P T) v‖ ^ 2
  let F (j : ℕ) := ‖fittedColumn d.windows j (T v)‖ ^ 2
  change (∑' j, ENNReal.ofReal (R j)) + (∑' j, ENNReal.ofReal (F j)) ≤ _
  obtain ⟨hp, ht, _, hc⟩ := d.form.2.2.2.1 v hv
  change T v ∈ x.F.energy.root.domain at ht
  change HasSum (fun j => if s.floor ≤ j then corrected d.windows j (T v) else 0)
    (rawMean d.C v - freePrice x (d.P v) + freePrice x (T v) -
      freePrice x (freeWindow x s.lowχ (T v))) at hc
  have hz : freePrice x (0 : x.H.E) = 0 := by
    unfold freePrice
    have hg : Graph x.F.energy.root 0 0 := ⟨zero_mem _, map_zero _⟩
    rw [show rawMean x.F.energy (0 : x.H.E) = ‖(0 : x.H.E)‖ ^ 2 from
      (rootMoment (Boson.freeOrbit x.F c.quantum).positive hg).symm]
    simp
  rw [hI.low_window_zero S hF v, hz, sub_zero] at hc
  have hRounded : A = (roundedObservable c).spectral S := hI.rounded
  have hA : A.nonnegative := by
    rw [hRounded]
    exact roundedSpectrum_nonnegative c S
  have hDomain : A.root.domain = x.F.energy.root.domain := by
    rw [hRounded, ← rounded_root_domain S hF]
  have hPdom : d.P v ∈ A.root.domain := hDomain.symm ▸ hp
  have hTdom : T v ∈ A.root.domain := hDomain.symm ▸ ht
  have hR : HasSum R (rawMean A (d.P v) - rawMean A (T v)) :=
    roundedResidual_row_mean A hA d.P T hI.first.1 hI.first.2.1 hI.square_le
      (fun B hB => (hI.events B hB).1) (fun B hB => (hI.events B hB).2) hPdom hTdom
  have hFsum : Summable F := fittedColumn_summable_of_root d.windows ht
  obtain ⟨_, hK, hAbs⟩ := roundingRows_absorbed S hF hI d.windows hκ hgap hfit hcorr v hFsum
  have hFit : (∑' j, F j) ≤
      rawMean d.C v - freePrice x (d.P v) + freePrice x (T v) +
        ∑' j, correctionMajorant d.windows (T v) j := by
    have h := hFsum.tsum_le_tsum (fun j => by
      have hFrow := fittedColumn_sq_eq_corrected_add d.windows j (T v)
      obtain ⟨hC, _, hKrow⟩ := correctionColumns_spec d.windows (T v) j
      change ‖fittedColumn d.windows j (T v)‖ ^ 2 ≤ _
      linarith only [hFrow, hC, hKrow, sq_nonneg ‖correctionPositiveColumn d.windows j (T v)‖])
      (hc.summable.add hK)
    rwa [hc.summable.tsum_add hK, hc.tsum_eq] at h
  obtain ⟨hEP, hMeanP⟩ := roundingGap_mean S hF hp
  obtain ⟨hET, hMeanT⟩ := roundingGap_mean S hF ht
  have hPc : 0 ≤ freePrice x (d.P v) - rawMean A (d.P v) := by
    rw [hRounded, ← hMeanP,
      ← (spectralRootRow_mean E (roundingGap_nonnegative c S) hEP).tsum_eq]
    exact tsum_nonneg fun _ => sq_nonneg _
  rw [(spectralRootRow_mean E (roundingGap_nonnegative c S) hET).tsum_eq, hMeanT,
    ← hRounded] at hAbs
  have hRn : 0 ≤ ∑' j, R j := tsum_nonneg fun _ => sq_nonneg _
  have hFn : 0 ≤ ∑' j, F j := tsum_nonneg fun _ => sq_nonneg _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hR.summable,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hFsum,
    ← ENNReal.ofReal_add hRn hFn]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hR.tsum_eq, hFit, hAbs, hPc, hRn]

end QG.Scalar.Integration.RegisteredClockBlocks
