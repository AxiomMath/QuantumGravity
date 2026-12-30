import QG.Scalar.Fields.Flight.Columns.FlightFramePacketBound
import QG.Scalar.Fields.Flight.Time.FlightFrameRestore

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry

open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private amplitude_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

theorem flight_frame_time_tail (c : Constants)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I K : Set E} (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hVU : ∀ u, V (U u) = u)
    {v : E → ℝ → (Slots) → amplitudeSpace}
    (hv : ∀ i, FlightFramePacket K (fun t l u => U (v t l u) i)) (n : ℕ) :
    ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      let f := toAmp c (flightFrameRestore c l (v t l u))
      ∃ hf : Amplitude f, ‖amplitudePoint hf - v t l u‖ ≤ C*L*(l⁻¹)^n := by
  have hTest (i : Component) : FlightFrameTestBound K n
      (fun t l u => U (v t l u) i - flightFrameBandCut l (U (v t l u) i)) :=
    (hv i).band_tail hI hK hKI n
  obtain ⟨N, D, hD, hBound⟩ := FlightFrameTestBound.collect (r := fun _ => n) hTest
  let C := max 1 (‖V‖ * D)
  refine ⟨N, C, le_max_left _ _, ?_⟩
  intro t ht l hl p hp hp' u L hL hMoment f
  let x := v t l u
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l ^ 4}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  obtain ⟨hx, _⟩ := flight_frame_rep x
  have hRestore : f =ᵐ[volume] S.indicator (frameRep x.val) := toAmp_toEnergy c _
  have hf : Amplitude f := amplitude_ae (annulus_indicator_valid hS hx) hRestore.symm
  let y := amplitudePoint hf
  have hRep : frameRep y.val =ᵐ[volume] S.indicator (frameRep x.val) :=
    (frameRep_ampLp hf).trans hRestore
  have hCut (i : Component) : U y i = flightFrameBandCut l (U x i) := by
    apply Lp.ext
    filter_upwards [hU y i, hRep, flight_frame_band_cut hl (U x i), hU x i]
      with k hy hrep hband hxi
    rw [hy, hrep, hband]
    change S.indicator (frameRep x.val) k i = S.indicator (⇑(U x i)) k
    by_cases hk : k ∈ S
    · simpa only [indicator_of_mem hk] using hxi.symm
    · simp only [indicator_of_notMem hk, Pi.zero_apply]
  have hl₀ : 0 ≤ l := by linarith only [hl]
  have hInv : 0 ≤ (l⁻¹) ^ n := pow_nonneg (inv_nonneg.mpr hl₀) _
  have hSlots : ‖U (x - y)‖ ≤ D * L * (l⁻¹) ^ n := by
    rw [map_sub]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hD hL) hInv)).mpr
    intro i
    change ‖U x i - U y i‖ ≤ _
    rw [hCut]
    exact hBound t ht hl p hp hp' hL hMoment i
  refine ⟨hf, ?_⟩
  change ‖y - x‖ ≤ C * L * (l⁻¹) ^ n
  rw [norm_sub_rev, ← hVU (x - y)]
  calc
    _ ≤ ‖V‖ * ‖U (x - y)‖ := V.le_opNorm _
    _ ≤ ‖V‖ * (D * L * (l⁻¹) ^ n) := mul_le_mul_of_nonneg_left hSlots (norm_nonneg V)
    _ = (‖V‖ * D) * L * (l⁻¹) ^ n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hInv

end QG.Scalar.Fields
