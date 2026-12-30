import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open private annulus_indicator_valid annulus_indicator_contracts
  from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

set_option maxHeartbeats 800000 in
theorem flight_frame_impulse (l r : ℝ) (B P : FrameOp) (m G : amplitudeSpace)
    {e v : Amp} (he : Amplitude e) (he' : amplitudePoint he = P (-Complex.I • m))
    (hv : Amplitude v)
    (hCut : {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator (r • v) = r • v) :
    let w := {k : Space3 | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}.indicator
      (frameRep (B m + P (-Complex.I • G)).val)
    Amplitude w ∧ normAmp (w - r • v) ≤
      ‖B‖ * ‖m‖ + ‖P‖ * ‖G - r • m‖ + |r| * normAmp (e - v) := by

  intro w
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  let a : amplitudeSpace := B m + P (-Complex.I • G)
  let f : Amp := frameRep a.val
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hf : Amplitude f :=
    ⟨fun i => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) i).comp_memLp
      (a : RealFrameAmbient), a.2⟩
  have hrv : Amplitude (r • v) := by
    simpa only [Complex.coe_smul] using amplitude_smul (r : ℂ) hv
  have hCutSub : w - r • v = S.indicator (f - r • v) := by
    change S.indicator f - r • v = _
    calc
      _ = S.indicator f - S.indicator (r • v) := congrArg (S.indicator f - ·) hCut.symm
      _ = _ := by
        funext k
        by_cases hk : k ∈ S <;> simp [hk]
  have hRep : ampLp f = a.val := frameRep_ext (frameRep_ampLp hf)
  have hScale : ampLp (r • v) = r • ampLp v := by
    change ampLp ((r : ℂ) • v) = (r : ℂ) • ampLp v
    exact ampLp_smul (r : ℂ) hv
  have hSize : normAmp (f - r • v) = ‖a - r • amplitudePoint hv‖ := by
    rw [← ampLp_norm (amplitude_sub hf hrv), ampLp_sub hf hrv, hRep, hScale]
    rfl
  have hRead : ‖amplitudePoint he - amplitudePoint hv‖ = normAmp (e - v) := by
    change ‖ampLp e - ampLp v‖ = _
    rw [← ampLp_sub he hv, ampLp_norm (amplitude_sub he hv)]
  have hSplit : a - r • amplitudePoint hv =
      B m + P ((-Complex.I) • (G - r • m)) + r • (amplitudePoint he - amplitudePoint hv) := by
    have hComm : (-Complex.I) • (r • m) = r • ((-Complex.I) • m) := by
      change (-Complex.I) • ((r : ℂ) • m) = (r : ℂ) • ((-Complex.I) • m)
      exact smul_comm _ _ _
    have hLead : P ((-Complex.I) • (G - r • m)) =
        P ((-Complex.I) • G) - r • P ((-Complex.I) • m) := by
      rw [smul_sub (-Complex.I), hComm, P.map_sub, P.map_smul]
    rw [he', hLead, smul_sub r]
    dsimp only [a]
    abel
  have hRot : ‖(-Complex.I) • (G - r • m)‖ = ‖G - r • m‖ := by
    rw [norm_smul (-Complex.I) (G - r • m), norm_neg, Complex.norm_I, one_mul]
  have hP : ‖P ((-Complex.I) • (G - r • m))‖ ≤ ‖P‖ * ‖G - r • m‖ :=
    (P.le_opNorm ((-Complex.I) • (G - r • m))).trans_eq (congrArg (fun x : ℝ => ‖P‖ * x) hRot)
  have hErr : ‖r • (amplitudePoint he - amplitudePoint hv)‖ = |r| * normAmp (e-v) := by
    rw [norm_smul r (amplitudePoint he - amplitudePoint hv), Real.norm_eq_abs, hRead]
  refine ⟨annulus_indicator_valid hS hf, ?_⟩
  calc
    normAmp (w - r • v) ≤ normAmp (f - r • v) := by
      rw [hCutSub]
      exact annulus_indicator_contracts hS (amplitude_sub hf hrv)
    _ = ‖B m + P ((-Complex.I) • (G - r • m)) +
        r • (amplitudePoint he - amplitudePoint hv)‖ := hSize.trans (congrArg norm hSplit)
    _ ≤ ‖B m‖ + ‖P ((-Complex.I) • (G - r • m))‖ +
        ‖r • (amplitudePoint he - amplitudePoint hv)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (B.le_opNorm m) hP) hErr.le

end QG.Scalar.Fields
