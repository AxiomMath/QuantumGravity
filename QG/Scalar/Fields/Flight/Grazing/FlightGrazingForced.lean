import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual

/-! Physical amplitude error for the signed forced grazing tangent on the same orbit. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions

open private boundedAmplitudeMap boundedAmplitudeMap_apply boundedAmplitudeWeight
  boundedWeight_valid xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private infraredCut infraredCutAmp toAmp_infraredCutAmp from QG.Scalar.Geometry.Radial.Evolution.InfraredTransfer
open private grazingEnergyFlight_zero from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPoweredBankResidual
open private normAmp_congr from QG.Scalar.Geometry.Spacetime.Restart
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private theorem grazing_truncated_amp_le (c : Constants) (N : ℕ) {p : Amp} (hp : AmpCore c p) :
    normAmp (weightedAmp p (boundedAmplitudeWeight c N)) ≤ normAmp (toAmp c p) := by
  change normAmp (weightedAmp p (fun k => min (N : ℝ) (Real.sqrt (c.hbar * ‖k‖))⁻¹)) ≤ _
  rw [← toAmp_infraredCutAmp]
  have hComm : toAmp c (infraredCutAmp c N p) = weightedAmp (toAmp c p) (infraredCut c N) := by
    funext k
    simp only [toAmp, infraredCutAmp, weightedAmp, smul_smul, mul_comm]
  rw [hComm]
  have hX : X 0 (toAmp c p) := by simpa only [X, xWeight_zero_eq] using hp.2
  have hm : Measurable (infraredCut c N) := by unfold infraredCut; fun_prop
  have hWeight (k : Space3) : |infraredCut c N k| ≤ 1 * bracket k ^ 0 := by
    rw [infraredCut, pow_zero, one_mul, abs_of_nonneg (by positivity)]
    exact min_le_right _ _
  simpa only [xNorm_zero_eq_normAmp, one_mul] using (weighted_amplitude_of_X hX hm hWeight).2

theorem flight_grazing_forced {c : Constants} (F : EinsteinFlow c) {d A δ D t I R : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    {z f : Amp} (hz : SmoothEnergy z) (hb : xNorm 6 z ≤ δ)
    (hg : ∀ s, |s| ≤ D → xNorm 6 (F.flow z s) ≤ δ)
    (ht : |t| < D) (hf : AmpCore c f)
    {v b : ℝ → Amp}
    (hv : ∀ s, |s| < D → AmpCore c (v s)) (hB : ∀ s, |s| < D → AmpCore c (b s))
    (hc : ∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-D) D))
    (hd : ∀ s, |s| < D → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (b s)) s)
    (initial : normAmp (toAmp c (v 0 - f)) ≤ I)
    (forcing : ∀ s ∈ uIcc 0 t, normAmp (toAmp c (b s)) ≤ R) :
    AmpCore c (energyFlight F z 0 t f) ∧
    normAmp (toAmp c (v t - energyFlight F z 0 t f)) ≤
      A * I + Real.sqrt (Fintype.card Component) * (A * R * |t|) := by
  have hA : 0 ≤ A := zero_le_one.trans W.bound
  have h₀ : |(0 : ℝ)| < D := abs_zero.le.trans_lt ((abs_nonneg t).trans_lt ht)
  have hSeg : uIcc 0 t ⊆ Ioo (-D) D :=
    ordConnected_Ioo.uIcc_subset (abs_lt.mp h₀) (abs_lt.mp ht)
  have hTime (s : ℝ) (hs : |s| ≤ D) : |s| ≤ F.time / δ := by linarith [abs_nonneg s]
  have hWait (s : ℝ) (hs : |s| ≤ D) : |t - s| < F.time / δ := by
    linarith [abs_sub t s, abs_nonneg t]
  have hbase := W.interval hδ hz hb
  have hTarget := W.at_date hδ hz hb hD hg ht.le
  have hCore (s : ℝ) (hs : |s| ≤ D) : CoreOperator c A (energyFlight F z s t) := by
    have hBack : F.flow (F.flow z t) (-(t - s)) =ᵐ[volume] F.flow z s := by
      have he : t + -(t - s) = s := by ring
      have h := F.solves_autonomy hbase.solved hTarget.solved (a := t) (b := -(t - s))
        (hTime t ht.le) hTarget.solved.1.symm (by rw [he]; exact hTime s hs)
        (by rw [abs_neg]; exact (hWait s hs).le)
      rw [he] at h
      exact h.symm
    exact (W.at_date hδ hz hb hD hg hs).core hTarget W.bound (hWait s hs)
      (by linarith [abs_sub t s, abs_nonneg t]) hBack
  let q := energyFlight F z 0 t f
  let g := energyFlight F z 0 t (v 0)
  let p (s : ℝ) := energyFlight F z s t (b s)
  have hOp := hCore 0 h₀.le
  have hq : AmpCore c q := hOp.maps f hf
  have hgv : AmpCore c g := hOp.maps (v 0) (hv 0 h₀)
  have hInput : AmpCore c (v 0 - f) := by
    refine ⟨fun m => x_sub ((hv 0 h₀).1 m) (hf.1 m), ?_⟩
    rw [toAmp_sub_eq]
    exact amplitude_sub (hv 0 h₀).2 hf.2
  have hLinear : energyFlight F z 0 t (v 0 - f) =ᵐ[volume] g - q := by
    simpa only [g, q, neg_smul, one_smul, neg_add_eq_sub] using
      hOp.linear f (v 0) hf (hv 0 h₀) (-1)
  have hInitial : normAmp (toAmp c (g - q)) ≤ A * I := by
    have he : toAmp c (energyFlight F z 0 t (v 0 - f)) =ᵐ[volume] toAmp c (g - q) :=
      hLinear.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
    rw [← normAmp_congr he]
    exact (hOp.bound _ hInput).trans (mul_le_mul_of_nonneg_left initial hA)
  have hX : X 0 (v t - g) := x_sub ((hv t ht).1 0) (hgv.1 0)
  have hContinuous : ContinuousOn (fun s => coordinates 0 (p s)) (uIcc 0 t) := by
    refine W.continuous (x := F.flow z) (v := b) (t := fun s => t - s) hδ isCompact_uIcc
      ?_ ?_ (fun m => (hc m).mono hSeg) (continuous_const.sub continuous_id).continuousOn 0
    · intro s hs
      have hs' := abs_lt.mpr (hSeg hs)
      exact ⟨(hbase.solved.2 s (abs_le.mp (hTime s hs'.le))).2.1, (hB s hs').1,
        hg s hs'.le, (hWait s hs'.le).le⟩
    · intro m s hs
      exact (solves_coordinates_hasDerivAt hbase.solved m s
        (abs_le.mp (hTime s (abs_lt.mpr (hSeg hs)).le))).continuousAt.continuousWithinAt
  have hCoordinates : coordinates 0 (v t - g) = ∫ s in (0 : ℝ)..t, coordinates 0 (p s) := by
    have he := grazingEnergyFlight_zero F W hδ hD hz hb hg ht.le (hv 0 h₀).1
    have hEq := SmallBranch.coordinates_congr
      ((hbase.equation _ (hv 0 h₀).1 t (hTime t ht.le)).1 0) (hgv.1 0) he
    have hDuhamel := W.duhamel hδ hz hb hD hg ht
      (fun s hs => (hv s hs).1) (fun s hs => (hB s hs).1) hc hd 0
    rw [hEq] at hDuhamel
    change coordinates 0 (v t - g) = ∫ s in (0 : ℝ)..t,
      coordinates 0 (F.tangent (F.flow z s) (b s) (t - s))
    rw [coordinates_sub ((hv t ht).1 0) (hgv.1 0), hDuhamel, add_sub_cancel_left]
  have hError : normAmp (toAmp c (v t - g)) ≤
      Real.sqrt (Fintype.card Component) * (A * R * |t|) := by
    apply amplitude_bound_of_truncations c hX
    intro N
    let w := boundedAmplitudeWeight c N
    change normAmp (weightedAmp (v t - g) w) ≤ _
    rw [← xNorm_zero_eq_normAmp (weightedAmp (v t - g) w)]
    refine (xNorm_le_coordinates (boundedWeight_valid c N hX)).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [← boundedAmplitudeMap_apply c N hX, hCoordinates,
      ← (boundedAmplitudeMap c N).intervalIntegral_comp_comm hContinuous.intervalIntegrable]
    rw [show |t| = |t - 0| by rw [sub_zero]]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hsI := uIoc_subset_uIcc hs
    have hs' := abs_lt.mpr (hSeg hsI)
    have hTransport := hCore s hs'.le
    have hp : AmpCore c (p s) := hTransport.maps (b s) (hB s hs')
    rw [boundedAmplitudeMap_apply c N (hp.1 0)]
    calc
      _ ≤ xNorm 0 (weightedAmp (p s) w) :=
        coordinates_norm_le_xNorm (boundedWeight_valid c N (hp.1 0))
      _ = normAmp (weightedAmp (p s) w) := xNorm_zero_eq_normAmp _
      _ ≤ normAmp (toAmp c (p s)) := grazing_truncated_amp_le c N hp
      _ ≤ A * normAmp (toAmp c (b s)) := hTransport.bound (b s) (hB s hs')
      _ ≤ A * R := mul_le_mul_of_nonneg_left (forcing s hsI) hA
  refine ⟨hq, ?_⟩
  have hFirst : Amplitude (toAmp c (v t - g)) := by
    rw [toAmp_sub_eq]
    exact amplitude_sub (hv t ht).2 hgv.2
  have hSecond : Amplitude (toAmp c (g - q)) := by
    rw [toAmp_sub_eq]
    exact amplitude_sub hgv.2 hq.2
  have hSplit : toAmp c (v t - q) = toAmp c (v t - g) + toAmp c (g - q) := by
    rw [toAmp_sub_eq c (v t) q, toAmp_sub_eq c (v t) g, toAmp_sub_eq c g q, sub_add_sub_cancel]
  change normAmp (toAmp c (v t - q)) ≤ _
  rw [hSplit, ← ampLp_norm (amplitude_add hFirst hSecond), ampLp_add hFirst hSecond]
  calc
    _ ≤ ‖ampLp (toAmp c (v t - g))‖ + ‖ampLp (toAmp c (g - q))‖ := norm_add_le _ _
    _ = normAmp (toAmp c (v t - g)) + normAmp (toAmp c (g - q)) := by
      rw [ampLp_norm hFirst, ampLp_norm hSecond]
    _ ≤ _ := (add_le_add hError hInitial).trans_eq (add_comm _ _)

end QG.Scalar.Fields
