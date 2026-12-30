import QG.Scalar.Geometry.Dirichlet.DilationEnergyEnvelope
import QG.Scalar.Geometry.Normalization.ContinuationLabelWeights
import QG.Scalar.Geometry.Normalization.PriorGaussianComovingLoad
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The exact scaling direction belongs to the weighted label domains of
the physical calibration. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson
open private labelWeight_toAmp_of_bounded_energy from QG.Scalar.Geometry.Normalization.ContinuationLabelWeights

set_option maxHeartbeats 1000000

private def amplitudeScaleQuotient (y : Amp) (h : ℝ) : Amp :=
  h⁻¹ • ((1 + h) • dilate (1 + h) (toAmp units y) - toAmp units y)

private theorem energy_orbit (y : Amp) {L : ℝ} (hL : 0 < L) {k : Space3} (hk : k ≠ 0)
    (i : Component) :
    toEnergy units (L • dilate L (toAmp units y)) k i = (L : ℂ)^2 * y (L • k) i := by
  have hR : 0 < Real.sqrt (units.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))
  have hS : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hLk : Real.sqrt (units.hbar * ‖L • k‖) =
      Real.sqrt L * Real.sqrt (units.hbar * ‖k‖) := by
    rw [norm_smul, Real.norm_of_nonneg hL.le, mul_left_comm, Real.sqrt_mul hL.le]
  simp only [toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, dilate, toAmp, hLk]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hR.ne', Complex.ofReal_ne_zero.mpr hS.ne']
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr hR.ne')).2
  ring

private theorem energy_of_scaleQuotient (y : Amp) {h : ℝ} (hh : 0 < h) {k : Space3}
    (hk : k ≠ 0) (i : Component) :
    toEnergy units (amplitudeScaleQuotient y h) k i =
      dilationSpectrumQuotient (fun q => y q i) (1 + h) k := by
  have horbit := energy_orbit y (show 0 < 1 + h by linarith) hk i
  have hR : 0 < Real.sqrt (units.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))
  have hIdentity : toEnergy units (toAmp units y) k i = y k i := by
    simp only [toEnergy, toAmp, weightedAmp, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hR.ne',
      one_smul]
  simp only [amplitudeScaleQuotient, dilationSpectrumQuotient, add_sub_cancel_left]
  simpa only [toEnergy, weightedAmp, Pi.smul_apply, Pi.sub_apply, smul_sub,
    smul_comm (Real.sqrt (units.hbar * ‖k‖)) h⁻¹] using
      congrArg (h⁻¹ • ·) (congrArg₂ (· - ·) horbit hIdentity)

private theorem scale_amp_ae_limit {y v : Amp} (hy : Amplitude (toAmp units y))
    (hgen : scaleGen (toAmp units y) v) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n ∧ h n ≤ 1) ∧
      ∀ᵐ k ∂(volume : Measure Space3), ∀ i : Component,
        Tendsto (fun n => amplitudeScaleQuotient y (h n) k i) atTop (𝓝 (v k i)) := by
  let u (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have huRange (n : ℕ) : 0 < u n ∧ u n ≤ 1 := by
    dsimp only [u]
    exact ⟨by positivity, (div_le_one (by positivity)).2
      (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  have hu : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (huRange n).1.ne'⟩
  have hq (n : ℕ) : Amplitude (amplitudeScaleQuotient y (u n)) := by
    have hL : 0 < 1 + u n := by linarith [(huRange n).1]
    exact amplitude_smul (↑((u n)⁻¹) : ℂ)
      (amplitude_sub (amplitude_smul ((1 + u n : ℝ) : ℂ) (dilate_valid hL hy)) hy)
  have hlimit : Tendsto (fun n => ampLp (amplitudeScaleQuotient y (u n))) atTop (𝓝 (ampLp v)) :=
    (ampLp_tendsto hq hgen.1).2 (hgen.2.2.comp hu)
  obtain ⟨s, _, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hlimit).exists_seq_tendsto_ae
  refine ⟨u ∘ s, fun n => huRange (s n), ?_⟩
  filter_upwards [hs, ae_all_iff.mpr (fun n => frameRep_ampLp (hq (s n))), frameRep_ampLp hgen.1]
    with k hk he hv
  intro i
  have ht : Tendsto (fun n => frameRep (ampLp (amplitudeScaleQuotient y (u (s n)))) k i)
      atTop (𝓝 (frameRep (ampLp v) k i)) :=
    (PiLp.continuous_apply 2 (fun _ : Component => ℂ) i).continuousAt.tendsto.comp hk
  rw [hv] at ht
  refine ht.congr fun n => ?_
  exact congrFun (he n) i

private theorem scale_energy_bounded {y v : Amp} (hy : SmoothEnergy y)
    (hf : Amplitude (toAmp units y)) (hScalar : ScalarOnly y)
    (hgen : scaleGen (toAmp units y) v) {B₀ B₁ B₂ : ℝ}
    (h₀ : decay y 0 B₀) (h₁ : decay y 1 B₁) (h₂ : decay y 2 B₂) :
    ∃ B ≥ 0, ∀ᵐ k ∂(volume : Measure Space3), ∀ i : Component, ‖toEnergy units v k i‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := scalar_energy_quotient_bounded hy h₀ h₁ h₂
  obtain ⟨h, hRange, hlim⟩ := scale_amp_ae_limit hf hgen
  have hPos (n : ℕ) : 0 < 1 + h n := by linarith [(hRange n).1]
  have hBound := ae_all_iff.mpr (fun n => hb (1 + h n)
    ⟨by linarith [(hRange n).1], by linarith [(hRange n).2]⟩ (by linarith [(hRange n).1]))
  have hTensor := ae_all_iff.mpr (fun n =>
    (Measure.quasiMeasurePreserving_smul (volume : Measure Space3) (hPos n).ne').ae hScalar)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hlim, hBound, hTensor, hScalar, Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
    with k hk hb htk hsk hk₀
  intro i
  have ht : Tendsto (fun n => ‖toEnergy units (amplitudeScaleQuotient y (h n)) k i‖) atTop
      (𝓝 ‖toEnergy units v k i‖) :=
    (tendsto_const_nhds (x := Real.sqrt (units.hbar * ‖k‖)) |>.smul (hk i)).norm
  refine le_of_tendsto' ht fun n => ?_
  rw [energy_of_scaleQuotient y (hRange n).1 hk₀ i]
  cases i with
  | inl p =>
    rcases p with ⟨j, l⟩
    change ‖dilationSpectrumQuotient (fun q => y q (tt j l)) (1 + h n) k‖ ≤ B
    simp only [dilationSpectrumQuotient, htk n j l, hsk j l, mul_zero, sub_self, smul_zero, norm_zero]
    exact hB
  | inr u =>
    cases u
    exact hb n

/-- The native canonical decay at orders zero through two bounds the
energy spectrum of the actual scale generator at the selected date.
Its assumed smooth energy controls the high-frequency label powers. -/
theorem continuation_scale_labelWeight {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J)
    (t : ℝ) {v : Amp} (hgen : scaleGen (toAmp units (A.y t)) v)
    (hv : SmoothEnergy (toEnergy units v)) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) v) := by
  obtain ⟨_, _, B₀, h₀⟩ := A.stationary {t} isCompact_singleton 0
  obtain ⟨_, _, B₁, h₁⟩ := A.stationary {t} isCompact_singleton 1
  obtain ⟨_, _, B₂, h₂⟩ := A.stationary {t} isCompact_singleton 2
  obtain ⟨C, hC, he⟩ := scale_energy_bounded (A.lift t).2.1 (A.lift t).2.2.1
    (A.lift t).1 hgen (h₀ t (by simp)).1 (h₁ t (by simp)).1 (h₂ t (by simp)).1
  have hEq := QG.Scalar.Fields.toAmp_toEnergy units v
  have hAmp : Amplitude (toAmp units (toEnergy units v)) := by
    refine ⟨fun i => (memLp_congr_ae (hEq.mono fun k hk => congrFun hk i)).2 (hgen.1.1 i), ?_⟩
    filter_upwards [hEq, hgen.1.2] with k hk hscreen
    rwa [hk]
  have hW := labelWeight_toAmp_of_bounded_energy units hv hAmp hC he m
  have hwEq : weightAmp (labelWeight m) (toAmp units (toEnergy units v)) =ᵐ[volume]
      weightAmp (labelWeight m) v := hEq.mono (fun k hk => by simp only [weightAmp, hk])
  refine ⟨fun i => (memLp_congr_ae (hwEq.mono fun k hk => congrFun hk i)).1 (hW.1 i), ?_⟩
  filter_upwards [hwEq, hW.2] with k hk hscreen
  rwa [← hk]

namespace PriorGaussian

open Canonical.BH.Calibration

/-- The actual continuation fields and the exact scaling direction supply
the label weights required by the fully loaded Gaussian admission theorem. -/
theorem exists_physical_prepared_gaussian_of_scaleGen
    {c : Constants} {x : Realized c} {f : Factors x} (hAssigned : Assigned x f)
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = E.boundary S B)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (hgen : scaleGen (toAmp units (A.y a)) v) (hv : SmoothEnergy (toEnergy units v)) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, physical T R :=
  exists_physical_prepared_gaussian_of_comovingLabelWeights hAssigned E S B hx D M v
    (A.lift a).2.2.1 hgen.1 (continuation_macro_labelWeight A a)
    (continuation_scale_labelWeight A a hgen hv)

end PriorGaussian

end QG.Scalar.Geometry
