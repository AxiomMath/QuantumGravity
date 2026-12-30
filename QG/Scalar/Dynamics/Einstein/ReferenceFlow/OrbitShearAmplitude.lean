import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator
import QG.Scalar.Dynamics.Einstein.Fluctuations.CentreMoment

/-! Recover the physical amplitude equation for a corrected shear variation. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Geometry.Dirichlet (amplitude_velocity coordinates_lower scaleBase)
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private amplitude_continuousOn amplitude_hasDerivAt from QG.Scalar.Geometry.Flow.TangentAmplitude
open private amplitude_of_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private signed_label_velocity from QG.Scalar.Laboratory.Newton.Shear.NewtonSignedGenerator
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

private theorem shear_amplitude_smooth (c : Constants) {y : Amp}
    (hy : SmoothEnergy y) (ha : Amplitude (toAmp c y)) : SmoothEnergy (toAmp c y) := by
  intro m
  obtain ⟨_, _, hMoment⟩ := centre_moment c m
  have hDilate : dilate 1 (toAmp c y) = toAmp c y := by
    funext k i
    simp [dilate]
  have hWeighted : Amplitude (weightAmp (jointLabelWeight m) (toAmp c y)) := by
    simpa only [hDilate, one_smul] using (hMoment (hy m) ha (L := 1) (t := 1) le_rfl (by simp)).1
  have hm : Measurable (fun k : Space3 => bracket k ^ m) := by unfold bracket; fun_prop
  have hX := (weightAmp_budget ha hm hWeighted zero_le_one fun k => by
    have hBracket : bracket k ≤ 1 + ‖k‖ := by
      unfold bracket
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
    have hNonneg : 0 ≤ bracket k := Real.sqrt_nonneg _
    rw [one_mul, abs_of_nonneg (pow_nonneg hNonneg m), jointLabelWeight,
      abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ hNonneg hBracket m).1
  have he : xWeight m (toAmp c y) = weightAmp (fun k => bracket k ^ m) (toAmp c y) := by
    funext k i
    simp only [xWeight, weightedAmp, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rwa [X, he]

/-- The order-two Hamiltonian velocity preserves the smooth physical
amplitude and gives the signed label derivative at every interior date. -/
theorem orbit_shear_amplitude (c : Constants) {T : ℝ} (_hT : 0 < T) {z D : ℝ → Amp}
    (hz : ∀ s ∈ Icc (-T) T, SmoothEnergy (z s)) (hD : ∀ s ∈ Icc (-T) T, X 2 (D s))
    (hc : ContinuousOn (coordinates 2 ∘ D) (Icc (-T) T))
    (hv : ∀ s ∈ Icc (-T) T, X 2 (vectorField (D s)) ∧
      HasDerivAt (coordinates 2 ∘ z) (coordinates 2 (vectorField (D s))) s)
    (h0 : Amplitude (toAmp c (z 0))) :
    (∀ s ∈ Ioo (-T) T, Amplitude (toAmp c (z s)) ∧ SmoothEnergy (toAmp c (z s))) ∧
      ∀ s ∈ Ioo (-T) T, HasDerivAt (fun q => ampLp (toAmp c (z q)))
        (ampLp ((-1/c.hbar : ℝ) • QG.Scalar.Laboratory.newtonSignedLabel c (D s))) s := by
  have hLower {y : Amp} (hy : X 2 y) :
      coordinates 0 y = (scaleBase.comp scaleBase) (coordinates 2 y) :=
    (coordinates_lower (m := 0) (lower_X (by decide : 1 ≤ 2) hy).1).trans
      (congrArg scaleBase (coordinates_lower (m := 1) hy))
  have hDeriv (s : ℝ) (hs : s ∈ Ioo (-T) T) :
      HasDerivAt (coordinates 0 ∘ z) (coordinates 0 (vectorField (D s))) s := by
    obtain ⟨hX, hd⟩ := hv s (Ioo_subset_Icc_self hs)
    rw [hLower hX]
    apply ((scaleBase.comp scaleBase).hasFDerivAt.comp_hasDerivAt s hd).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with q hq
    exact hLower (hz q (Ioo_subset_Icc_self hq) 2)
  have hAt (s : ℝ) (hs : s ∈ Ioo (-T) T) : Amplitude (toAmp c (z s)) ∧
      HasDerivAt (fun q => ampLp (toAmp c (z q))) (ampLp (toAmp c (vectorField (D s)))) s := by
    let R := (|s| + T) / 2
    have hAbs : |s| < T := abs_lt.mpr hs
    have hsR : s ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
    have hRT : R < T := by dsimp [R]; linarith
    have hSub : Icc (-R) R ⊆ Ioo (-T) T := fun q hq =>
      ⟨(neg_lt_neg hRT).trans_le hq.1, hq.2.trans_lt hRT⟩
    have hX (q : ℝ) (hq : q ∈ Icc (-R) R) : X 0 (z q) := hz q (Ioo_subset_Icc_self (hSub hq)) 0
    have hGrad (q : ℝ) (hq : q ∈ Icc (-R) R) : X 2 (D q) := hD q (Ioo_subset_Icc_self (hSub hq))
    have hLocal (q : ℝ) (hq : q ∈ Icc (-R) R) := hDeriv q (hSub hq)
    have hCont := hc.mono (fun q hq => Ioo_subset_Icc_self (hSub hq))
    obtain ⟨ha, _⟩ := amplitude_continuousOn c hX hGrad hLocal hCont h0
    exact ⟨ha s (Ioo_subset_Icc_self hsR), amplitude_hasDerivAt c hsR hX hGrad hLocal hCont ha⟩
  refine ⟨fun s hs => ⟨(hAt s hs).1, shear_amplitude_smooth c (hz s (Ioo_subset_Icc_self hs)) (hAt s hs).1⟩, ?_⟩
  intro s hs
  have hEq : ((-1/c.hbar : ℝ) • QG.Scalar.Laboratory.newtonSignedLabel c (D s)) =ᵐ[volume]
      toAmp c (vectorField (D s)) := by
    simpa only [neg_div, one_smul] using signed_label_velocity c 1 (D s)
  have hVelocity := amplitude_velocity c (hD s (Ioo_subset_Icc_self hs))
  rw [ampLp_congr (amplitude_of_ae_eq hVelocity hEq.symm) hVelocity hEq]
  exact (hAt s hs).2

end QG.Scalar.Dynamics.Einstein
