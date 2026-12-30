import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModulatedSlot
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLocalized
import QG.Scalar.Geometry.Flow.LabelHessianEnergy

/-! The Fourier sufficient condition for localized real tensor slots. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open scoped ComplexConjugate SchwartzMap

set_option autoImplicit false

open Filter MeasureTheory

open private energyData_ae from QG.Scalar.Geometry.Flow.LabelHessianEnergy

/-- The Fourier spectrum of the real tensor slot, with the scalar component set to zero. -/
def pilotGrazingSlotSpectrum (N q : ℕ) (K : ℝ) (y p : Space3) (H : Axis → Axis → 𝓢(Space3, ℂ)) : Amp :=
  let l := Real.sqrt K
  let Z := fun (k : Space3) (i j : Axis) =>
    ((l⁻¹ ^ 3 : ℝ) : ℂ) * (N:ℂ)^q * grazingCarrierPhase (-k) y *
      faceFlatComplexFourier (H i j) (l⁻¹ • (k-K • p))
  fun k => Sum.elim (fun d => (Z k d.1 d.2 + conj (Z (-k) d.1 d.2))/2) (fun _ => 0)

/-- A spectral energy error bound supplies the localized physical slots. -/
theorem pilotGrazingLocalizedFourier (c : Constants) (q : ℕ) (U : Set 𝓢(Space3, ℂ))
    (N : ℕ) {K : ℝ} (hK : 0 < K) (y p : Space3) (v : Amp)
    (H : Bool → Axis → Axis → 𝓢(Space3, ℂ)) (hH : ∀ s i j, H s i j ∈ U)
    (hOdd : ∀ s, PilotGrazingOddTensor (fun i j => pilotGrazingModulate (Real.sqrt K) y p (H s i j))) :
    let Z := fun s => pilotGrazingSlotSpectrum N q K y p (H s)
    let E := (Real.sqrt 2 : ℂ)⁻¹ • (weightedAmp (Z false) (fun k => ‖k‖) + Complex.I • Z true)
    normAmp (v - E) ≤ ((N:ℝ)⁻¹)^7 → PilotGrazingLocalized c q U N K y p v := by
  intro Z E hv
  choose u hu hFourier using fun s =>
    pilotGrazingModulatedSlot (Real.sqrt_pos.mpr hK) y p (H s) (hOdd s) ((N : ℂ)^q)
  have hSlice (s : Bool) : fourierSlice (u s, 0) = Z s := by
    funext k a
    rcases a with ⟨i, j⟩ | ⟨⟩
    · change fourierSlice (u s, 0) k (tt i j) = _
      simpa only [Z, pilotGrazingSlotSpectrum, Sum.elim_inl, Real.sq_sqrt hK.le] using
        (hFourier s k).2 i j
    · exact (hFourier s k).1
  let z : Label := ((u false, 0), (u true, 0))
  have hWeighted : weightedSlice (fun k => ‖k‖) z.1 = weightedAmp (Z false) (fun k => ‖k‖) := by
    change weightedSlice (fun k => ‖k‖) (u false, 0) = _
    unfold weightedSlice weightedAmp
    rw [hSlice false]
    funext k a
    simp only [Pi.smul_apply, Complex.real_smul]
  have hEnergy : energyData c z =ᵐ[volume] E := by
    change energyData c z =ᵐ[volume] (Real.sqrt 2 : ℂ)⁻¹ •
      (weightedAmp (Z false) (fun k => ‖k‖) + Complex.I • Z true)
    have h := energyData_ae c z
    rw [hWeighted, show fourierSlice z.2 = Z true from hSlice true] at h
    exact h
  refine ⟨H, hH, hOdd, u false, u true, hu false, hu true, ?_⟩
  change normAmp (v - energyData c z) ≤ _
  have hDifference : v - energyData c z =ᵐ[volume] v - E := EventuallyEq.rfl.sub hEnergy
  simpa only [normAmp, realFrame_pair_congr hDifference hDifference] using hv

end QG.Scalar.Measurements.Stations
