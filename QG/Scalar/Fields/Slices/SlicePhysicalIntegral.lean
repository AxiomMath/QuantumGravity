import QG.Scalar.Fields.Slices.SlicePhaseIntegral
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The signed primitive in the energy scale agrees with its ordinary
physical Bochner integral, using two bounded weights to compare the
representatives even at low frequency. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1900000

private def physFactor (c : Constants) (k : Space3) : ℂ :=
  (Real.sqrt (c.hbar * ‖k‖) / (1 + Real.sqrt (c.hbar * ‖k‖)) : ℝ)

private def energyFactor (c : Constants) (k : Space3) : ℂ :=
  ((1 + Real.sqrt (c.hbar * ‖k‖))⁻¹ : ℝ)

private theorem physFactor_bound (c : Constants) (k : Space3) : ‖physFactor c k‖ ≤ 1 := by
  let r := Real.sqrt (c.hbar * ‖k‖)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  change ‖((r / (1 + r) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (by linarith)

private theorem energyFactor_bound (c : Constants) (k : Space3) : ‖energyFactor c k‖ ≤ 1 := by
  let r := Real.sqrt (c.hbar * ‖k‖)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  change ‖(((1 + r)⁻¹ : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

private def physIntegralCompare (c : Constants) : RealFrameAmbient →L[ℝ] Phase :=
  mulPhase (w := physFactor c) (by unfold physFactor; fun_prop) (physFactor_bound c) ∘L ampCoordinates

private def energyIntegralCompare (c : Constants) : Phase →L[ℝ] Phase :=
  mulPhase (w := energyFactor c) (by unfold energyFactor; fun_prop) (energyFactor_bound c)

private theorem coordinates_at_zero_ae {y : Amp} (hy : X 0 y) (i : Component) :
    ⇑(coordinates 0 y i) =ᵐ[volume] fun k => y k i := by
  rw [coordinates, dite_eq_left (hy.1 i)]
  exact (hy.1 i).coeFn_toLp.trans (Eventually.of_forall fun k => by simp [xWeight, weightedAmp])

private theorem physIntegralCompare_ae (c : Constants) (p : RealFrameAmbient) (i : Component) :
    ⇑(physIntegralCompare c p i) =ᵐ[volume] fun k => physFactor c k * frameRep p k i :=
  (mulPhase_ae (w := physFactor c) (by unfold physFactor; fun_prop) (physFactor_bound c)
    (ampCoordinates p) i).trans ((ampCoordinates_apply_ae p i).mono fun _ h => congrArg (_ * ·) h)

private theorem energyIntegralCompare_ae (c : Constants) {y : Amp} (hy : X 0 y) (i : Component) :
    ⇑(energyIntegralCompare c (coordinates 0 y) i) =ᵐ[volume] fun k => energyFactor c k * y k i :=
  (mulPhase_ae _ _ _ _).trans ((coordinates_at_zero_ae hy i).mono fun _ h => congrArg (_ * ·) h)

private theorem physFactor_toAmp_component (c : Constants) (y : Amp) (i : Component)
    {k : Space3} (hk : k ≠ 0) :
    physFactor c k * toAmp c y k i = energyFactor c k * y k i := by
  let r := Real.sqrt (c.hbar * ‖k‖)
  have hp : 0 < r := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
  have hr : (r / (1+r)) * r⁻¹ = (1+r)⁻¹ := by
    rw [div_eq_mul_inv, mul_comm r _, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  simp only [physFactor, energyFactor, toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hr]

private theorem compare_amplitude (c : Constants) {y : Amp} (hy : X 0 y) (ha : Amplitude (toAmp c y)) :
    physIntegralCompare c (ampLp (toAmp c y)) = energyIntegralCompare c (coordinates 0 y) := by
  funext i
  apply Lp.ext
  filter_upwards [physIntegralCompare_ae c (ampLp (toAmp c y)) i, energyIntegralCompare_ae c hy i,
    frameRep_ampLp ha, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hP hE ha' hk
  rw [hP, hE, ha']
  exact physFactor_toAmp_component c y i hk

/-- The energy representative formed by the signed integral is in the
ordinary physical domain and its physical amplitude is exactly the
integral of the original physical representatives. -/
theorem physical_phase_integral (c : Constants) {u : ℝ → Amp} {v : Amp} {a b : ℝ}
    (hu : ∀ t ∈ uIcc a b, AmpCore c (u t)) (hv : X 0 v)
    (hc : ContinuousOn (coordinates 0 ∘ u) (uIcc a b))
    (hP : ContinuousOn (fun t => ampLp (toAmp c (u t))) (uIcc a b))
    (hi : coordinates 0 v = ∫ t in a..b, coordinates 0 (u t)) :
    Amplitude (toAmp c v) ∧ ampLp (toAmp c v) = ∫ t in a..b, ampLp (toAmp c (u t)) := by
  let P : RealFrameAmbient := ∫ t in a..b, ampLp (toAmp c (u t))
  have he : physIntegralCompare c P = energyIntegralCompare c (coordinates 0 v) := by
    unfold P
    rw [hi, ← (physIntegralCompare c).intervalIntegral_comp_comm hP.intervalIntegrable]
    change _ = energyIntegralCompare c (∫ t in a..b, (coordinates 0 ∘ u) t)
    rw [← (energyIntegralCompare c).intervalIntegral_comp_comm hc.intervalIntegrable]
    exact intervalIntegral.integral_congr fun t ht => compare_amplitude c ((hu t ht).1 0) (hu t ht).2
  have hae : frameRep P =ᵐ[volume] toAmp c v := by
    have h (i : Component) : ∀ᵐ k ∂volume, frameRep P k i = toAmp c v k i := by
      filter_upwards [physIntegralCompare_ae c P i, energyIntegralCompare_ae c hv i,
        Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hP hE hk
      have hp : 0 < Real.sqrt (c.hbar * ‖k‖) :=
        Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))
      have hn : physFactor c k ≠ 0 := Complex.ofReal_ne_zero.mpr
        (div_pos hp (by positivity)).ne'
      apply mul_left_cancel₀ hn
      rw [physFactor_toAmp_component c v i hk, ← hP, ← hE, he]
    filter_upwards [ae_all_iff.mpr h] with k hk
    exact funext hk
  have hAmp : Amplitude (toAmp c v) := by
    constructor
    · intro i
      exact (Lp.memLp (ampCoordinates P i)).ae_eq
        ((ampCoordinates_apply_ae P i).trans (hae.mono fun k hk => congrFun hk i))
    · filter_upwards [hv.2] with k hk
      have hk' : Screen k (v k) := by simpa [xWeight, weightedAmp] using hk
      change Screen k (((Real.sqrt (c.hbar * ‖k‖))⁻¹ : ℝ) • v k)
      rw [← Complex.coe_smul]
      exact screen_smul _ hk'
  exact ⟨hAmp, frameRep_ext ((frameRep_ampLp hAmp).trans hae.symm)⟩

end QG.Scalar.Fields
