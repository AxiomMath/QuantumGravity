import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalFourierCarrier
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Plane

/-! Strong free propagation of the actual moving packet with its
rotating carrier convention. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private packet_band_interval from QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPacketProfile
open private optical_cis_continuous from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private opticalBplusLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

/-- Free packet derivative, retaining the actual central carrier price. -/
def packetDateDerivative (L : Route t) (u : t.Port) (q : ℝ) : Wave :=
  fun k => -Complex.I * (↑(k - price t u) : ℂ) * packet L u q k

private theorem packet_joint_continuous (L : Route t) (u : t.Port) :
    Continuous (fun p : ℝ × ℝ => packet L u p.1 p.2) := by
  unfold packet
  refine ((Complex.continuous_ofReal.comp ((L.shape.1.1 0).continuous.comp ?_)).div_const _).mul
    (optical_cis_continuous.comp ?_)
  all_goals fun_prop

private theorem packetDateDerivative_continuous (L : Route t) (u : t.Port) :
    Continuous (fun p : ℝ × ℝ => packetDateDerivative L u p.1 p.2) := by
  unfold packetDateDerivative
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_snd.sub continuous_const))).mul (packet_joint_continuous L u)

private theorem packetDateDerivative_positiveBand (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    positiveBand (packetDateDerivative L u q) := by
  have hf := packet_positiveBand L hR u q
  have hs : tsupport (packetDateDerivative L u q) ⊆ tsupport (packet L u q) :=
    tsupport_mul_subset_right
  refine ⟨fun n => ?_, hf.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hf.2.2⟩
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_id.sub contDiff_const))).mul (hf.1 n)

theorem packet_hasDerivAt_pointwise (L : Route t) (u : t.Port) (q k : ℝ) :
    HasDerivAt (fun s => packet L u s k) (packetDateDerivative L u q k) q := by
  let x : ℝ → ℝ := fun s => -k * Lw d R - (k - price t u) * (s - portTime t u)
  have hx : HasDerivAt x (-(k - price t u)) q := by
    simpa only [x, mul_one, zero_sub] using
      (((hasDerivAt_id' q).sub_const (portTime t u)).const_mul (k - price t u)).const_sub (-k * Lw d R)
  have h := (QG.Scalar.Barriers.hasDerivAt_cis 1 (x q)).scomp q hx
  have h' : HasDerivAt (fun s => cis (x s))
      (-(k - price t u) • (Complex.I * cis (x q))) q := by
    simpa only [Function.comp_def, one_mul, Complex.ofReal_one, mul_one] using h
  convert h'.const_mul ((L.packet ((k - price t u) / gap d R) : ℂ) / Real.sqrt (gap d R)) using 1
  · rfl
  · rw [Complex.real_smul, Complex.ofReal_neg]
    simp only [packetDateDerivative, packet, x]
    ring

/-- The strong derivative in radial Lebesgue (L²) uses the same packet
and the same date derivative as the original pointwise profile. -/
theorem packet_radialLp_hasDerivAt (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    HasDerivAt (fun s => radialLp (packet_positiveBand L hR u s))
      (radialLp (packetDateDerivative_positiveBand L hR u q)) q := by
  let S := Icc (price t u - gap d R / 2) (price t u + gap d R / 2)
  have hS : IsCompact S := isCompact_Icc
  have h₀ (s k : ℝ) (hk : k ∉ S) : packet L u s k = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht => hk (packet_band_interval L hR u s ht)
  have h₁ (s k : ℝ) (hk : k ∉ S) : packetDateDerivative L u s k = 0 := by
    simp only [packetDateDerivative, h₀ s k hk, mul_zero]
  have hF := packet_joint_continuous L u
  have hD := packetDateDerivative_continuous L u
  have hv (s : ℝ) :
      compactSliceLp hS (hF.comp (continuous_const.prodMk continuous_id)) (h₀ s) =
        radialLp (packet_positiveBand L hR u s) :=
    Lp.ext ((compactSliceLp_ae hS _ _).trans (radialLp_ae _).symm)
  have hw :
      compactSliceLp hS (hD.comp (continuous_const.prodMk continuous_id)) (h₁ q) =
        radialLp (packetDateDerivative_positiveBand L hR u q) :=
    Lp.ext ((compactSliceLp_ae hS _ _).trans (radialLp_ae _).symm)
  have hh := compactSliceLp_hasDerivAt hS hF hD h₀ h₁ (packet_hasDerivAt_pointwise L u) q
  rw [funext hv, hw] at hh
  exact hh

/-- Spatial synthesis carries the strong free packet equation with the
same rotating price convention. -/
theorem packet_BplusLp_hasDerivAt (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    HasDerivAt (fun s => opticalBplusLp (packet_positiveBand L hR u s))
      (opticalBplusLp (packetDateDerivative_positiveBand L hR u q)) q := by
  have hh := (opticalFourierSynthesis.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt
    |>.comp_hasDerivAt q (packet_radialLp_hasDerivAt L hR u q)
  change HasDerivAt (fun s => opticalFourierSynthesis (radialLp (packet_positiveBand L hR u s)))
    (opticalFourierSynthesis (radialLp (packetDateDerivative_positiveBand L hR u q))) q at hh
  simpa only [opticalFourierSynthesis_radial] using hh

end QG.Scalar.Records
