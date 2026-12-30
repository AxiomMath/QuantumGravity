import QG.Scalar.Fields.Flight.Optics.FlightEnergyAdjoint
import QG.Scalar.Fields.Flight.Optics.FlightEnergyCut
import QG.Scalar.Fields.Flight.Optics.FlightEnergyTransfer
import QG.Scalar.Geometry.Flow.TangentAmplitude

/-! The physical graph is preserved by a pair of adjoint energy maps,
including through the sharp interface of the two wave equations. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson
open Geometry.DifferenceProof (mapSub mapValid normCongr)
open private amplitude_of_bounded_norms boundedAmplitudeWeight amplitudeWeight
  from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private infraredCut infraredCutAmp infraredCut_pair toAmp_infraredCutAmp
  from QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {T U : Amp → Amp} {M : ℝ}

private theorem energy_sandwich (c : Constants) (N K : ℕ)
    (hM : 0 ≤ M) (hT : BoundedReal T)
    (h : ∀ f, Amplitude f → normAmp (T f) ≤ M * normAmp f) (y : Amp) (hy : Amplitude y) :
    let v := infraredCutAmp c N (T (infraredCutAmp c K y))
    Amplitude v ∧ Amplitude (toAmp c v) ∧ normAmp v ≤ M * normAmp y := by
  obtain ⟨hz,_,hn,_⟩ := flight_energy_cut c K hy
  obtain ⟨ht,hu,hm,_⟩ := flight_energy_cut c N (mapValid hT hz)
  exact ⟨ht,hu,hm.trans ((h _ hz).trans (mul_le_mul_of_nonneg_left hn hM))⟩

/-- Neither output has to be known in advance to have finite amplitude.
The skew identity is used on smooth annuli, and both quantitative bounds
are energy bounds on the ordinary screened Lebesgue space. -/
theorem flight_energy_full (c : Constants) (hM : 0 < M) (hT : BoundedReal T)
    (hU : BoundedReal U) (ht : ∀ f, Amplitude f → normAmp (T f) ≤ M * normAmp f)
    (hu : ∀ f, Amplitude f → normAmp (U f) ≤ M * normAmp f)
    (hs : ∀ v w, Annular v → Annular w →
      (pairAmp (toAmp c (T v)) (toAmp c w)).im = (pairAmp (toAmp c v) (toAmp c (U w))).im)
    {v : Amp} (hv : Amplitude v) (ha : Amplitude (toAmp c v)) :
    Amplitude (toAmp c (T v)) ∧ normAmp (toAmp c (T v)) ≤ M * normAmp (toAmp c v) := by
  apply amplitude_of_bounded_norms c (X_zero_iff.mpr (mapValid hT hv))
  intro N
  change normAmp (weightedAmp (T v) (fun k => min (N:ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹)) ≤ _
  rw [← toAmp_infraredCutAmp]
  let P := infraredCutAmp c
  have hTrunc (K : ℕ) :
      normAmp (toAmp c (P N (T (P K v)))) ≤ M * normAmp (toAmp c v) := by
    apply flight_energy_transfer c (T := fun y => P N (T (P K y)))
      (U := fun y => P K (U (P N y))) hM
      (fun y hy _ => energy_sandwich c N K hM.le hT ht y hy)
      (fun y hy _ => energy_sandwich c K N hM.le hU hu y hy) _ v hv ha
    intro f g hf hf₀ hg hg₀
    have hF := flight_energy_cut c K hf
    have hG := flight_energy_cut c N hg
    rw [infraredCut_pair c N, ← infraredCut_pair c K]
    exact flight_energy_adjoint c hT hU hs hF.1 (hF.2.2.2.2 hf₀).1
      hG.1 (hG.2.2.2.2 hg₀).1
  have hLimit : Tendsto (fun K : ℕ => (N:ℝ) * (M * ((K:ℝ)⁻¹ * normAmp (toAmp c v))) +
      M * normAmp (toAmp c v)) atTop (𝓝 (M * normAmp (toAmp c v))) := by
    simpa only [Function.comp_apply,zero_mul,mul_zero,zero_add] using
      (((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
        (normAmp (toAmp c v))).const_mul M |>.const_mul (N:ℝ)).add_const (M * normAmp (toAmp c v))
  apply ge_of_tendsto hLimit
  filter_upwards [eventually_gt_atTop (0:ℕ)] with K hK
  let y := P K v
  have hy : Amplitude y := (flight_energy_cut c K hv).1
  have hDiff : normAmp (T v - T y) ≤ M * ((K:ℝ)⁻¹ * normAmp (toAmp c v)) := by
    rw [← normCongr (mapSub hT hv hy)]
    exact (ht _ (amplitude_sub hv hy)).trans (mul_le_mul_of_nonneg_left
      (((flight_energy_cut c K hv).2.2.2.2 ha).2.2 hK) hM.le)
  have hPrice := (flight_energy_cut c N (amplitude_sub (mapValid hT hv) (mapValid hT hy))).2.2.2.1
  have he : P N (T v - T y) = P N (T v) - P N (T y) := by
    funext k
    exact smul_sub _ _ _
  change normAmp (toAmp c (P N (T v - T y))) ≤ _ at hPrice
  rw [he,toAmp_sub_eq] at hPrice
  have hErr := hPrice.trans (mul_le_mul_of_nonneg_left hDiff (Nat.cast_nonneg N))
  have h₀ : Amplitude (toAmp c (P N (T v))) := (flight_energy_cut c N (mapValid hT hv)).2.1
  have h₁ : Amplitude (toAmp c (P N (T y))) := (flight_energy_cut c N (mapValid hT hy)).2.1
  refine le_trans ?_ (add_le_add hErr (hTrunc K))
  change normAmp (toAmp c (P N (T v))) ≤ _ + normAmp (toAmp c (P N (T y)))
  rw [← ampLp_norm (amplitude_sub h₀ h₁),ampLp_sub h₀ h₁,← ampLp_norm h₀,← ampLp_norm h₁]
  exact norm_le_norm_sub_add _ _

end QG.Scalar.Fields
