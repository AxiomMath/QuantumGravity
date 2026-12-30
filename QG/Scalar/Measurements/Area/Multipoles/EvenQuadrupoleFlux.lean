import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAnnularRotation
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalOde
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleVertexTrace

/-! Transfer the full-ray pairing through equality of optical derivatives. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private oddQuadrupolePhysicalWeight_zero from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePhysicalWeight

/-- The solid-angle projection of the differentiated, normalized screen. -/
def matchedScreenStrain (c : Constants) (H : Harmonics) (z : Amp) (U : ℝ → Rays)
    (j : ModeIndex) (r : ℝ) : ℝ :=
  (∫ n : Angle, dot3
    (deriv (fun a => shape (Canonical.FlatCone.metric c z a) (U a) n.val r) 0)
    (tensorHarmonic H j n.val) ∂solid) / c.kappa

private theorem matchedTensorProfile_eq_primitive (c : Constants) (H : Harmonics)
    (z : Amp) (U : ℝ → Rays) {j : ModeIndex} (hj : j.type ≠ .scalar) :
    Canonical.FlatCone.profile c H z U j =
      tensorT (fun r => r * matchedScreenStrain c H z U j r) := by
  unfold Canonical.FlatCone.profile transformShape
  rw [ite_eq_right hj]
  congr 1
  funext r
  simp only [variationTrace, hj, ite_false, readTensor, matchedScreenStrain]
  ring

set_option maxHeartbeats 900000 in
/-- The one-witness comparison uses the explicit free odd master of the
rotated amplitude. No matched family for that rotated amplitude is required. -/
theorem polarQuadrupoleProfile_eq_annularTrace_of_opticalData
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) (U : ℝ → Rays)
    (H : Harmonics) (j : Fin 5) {s b : ℝ} (hs : 0 < s)
    (hSupp : ∀ k ∉ momentumAnnulus s b, z k = 0)
    (hData : let strain := matchedScreenStrain c H z U (polarQuadrupoleMode j)
     let master := oddQuadrupoleVelocityMaster c H j (2 * I.center) (rotateTensorAmplitude z)
     let F := fun r => r^2 * deriv strain r
     let G := fun r => r * master r
     (∀ r > 0, DifferentiableAt ℝ strain r ∧ DifferentiableAt ℝ G r ∧
       DifferentiableAt ℝ F r ∧ DifferentiableAt ℝ (deriv G) r ∧ deriv F r = deriv (deriv G) r) ∧
       ContinuousOn (fun r => r * strain r) (Ici 0)) :
    EqOn (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j))
      (oddQuadrupoleAnnularTrace s b
        (polarQuadrupolePhysicalWeight c H j (2 * I.center) z)) (Ioi 0) := by
  let strain := matchedScreenStrain c H z U (polarQuadrupoleMode j)
  let master := oddQuadrupoleVelocityMaster c H j (2 * I.center) (rotateTensorAmplitude z)
  obtain ⟨hOpt,hRead⟩ := hData
  have hMaster : Continuous master := by
    have h := oddQuadrupoleMixedVelocity_continuous c H j (rotateTensorAmplitude_annular hz)
    let γ (r : ℝ) : ℝ × ℝ := (2 * I.center - r, r)
    have hγ : Continuous γ := (continuous_const.sub continuous_id).prodMk continuous_id
    have hQ := Continuous.comp (g := fun p : ℝ × ℝ =>
      oddQuadrupoleMixedVelocity c H j (rotateTensorAmplitude z) p.1 p.2) (f := γ) h hγ
    have hR : Continuous (fun r : ℝ => r ^ 2 / Real.sqrt 12) :=
      (continuous_id.pow 2).div_const _
    change Continuous (fun r => (r ^ 2 / Real.sqrt 12) *
      oddQuadrupoleMixedVelocity c H j (rotateTensorAmplitude z) (2 * I.center-r) r)
    exact Continuous.mul hR hQ
  have hMaster₀ : Tendsto master (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : master 0 = 0 := by simp [master, oddQuadrupoleVelocityMaster]
    have hm : Tendsto master (𝓝[>] (0 : ℝ)) (𝓝 (master 0)) :=
      hMaster.continuousAt.continuousWithinAt.tendsto
    simpa only [h] using hm
  have hProfile : EqOn (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j)) master (Ioi 0) := by
    rw [matchedTensorProfile_eq_primitive c H z U (by simp [polarQuadrupoleMode])]
    exact tensorT_radiusStrain_eq_of_second_master hRead hMaster₀ hOpt
  intro r hr
  have hWeight : oddQuadrupolePhysicalWeight c H j (2 * I.center) (rotateTensorAmplitude z) =
      polarQuadrupolePhysicalWeight c H j (2 * I.center) z :=
    funext (oddQuadrupolePhysicalWeight_rotate_eq_polar c H j (2 * I.center) z)
  have hTrace := oddQuadrupoleVelocityMaster_eq_annularTrace c H j (2 * I.center)
    (rotateTensorAmplitude_annular hz) hs
    (fun k hk => rotateTensorAmplitude_zero (hSupp k hk)) hr
  rw [hWeight] at hTrace
  exact (hProfile hr).trans hTrace

/-- A trace comparison on the original polar family gives the signed
pairing on the whole positive ray against any interior compact cut. -/
theorem polarQuadrupoleMatchedFlux_of_annularTrace
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) (U : ℝ → Rays)
    (H : Harmonics) (j : Fin 5) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hSupp : ∀ k ∉ momentumAnnulus s t, z k = 0)
    (hTrace : EqOn (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j))
      (oddQuadrupoleAnnularTrace s t (polarQuadrupolePhysicalWeight c H j (2 * I.center) z)) (Ioi 0))
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (h₀ : ∀ r ≤ a, g r = 0) (h₁ : ∀ r ≥ b, g r = 0) :
    let flux := fun r => deriv (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j)) r *
      tensorT g r
    IntegrableOn flux (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), flux r) =
      (∫ k in momentumAnnulus s t, polarQuadrupolePhysicalWeight c H j (2 * I.center) z k *
        oddQuadrupolePositiveTransform g k).re := by
  intro flux
  let w := polarQuadrupolePhysicalWeight c H j (2 * I.center) z
  have hW : w = oddQuadrupolePhysicalWeight c H j (2 * I.center) (rotateTensorAmplitude z) :=
    (funext (oddQuadrupolePhysicalWeight_rotate_eq_polar c H j (2 * I.center) z)).symm
  have hw : ContDiff ℝ ∞ w := by
    rw [hW]
    obtain ⟨_,_,_,_,h,_⟩ := oddQuadrupolePhysicalWeight_annular c H j (2 * I.center)
      (rotateTensorAmplitude_annular hz)
    exact h
  have hwSupp (k : Space3) (hk : k ∉ momentumAnnulus s t) : w k = 0 := by
    rw [hW]
    exact oddQuadrupolePhysicalWeight_zero c H j (2 * I.center) (rotateTensorAmplitude z)
      (rotateTensorAmplitude_zero (hSupp k hk))
  let f (r : ℝ) := ((∫ k in momentumAnnulus s t, w k * oddQuadrupoleRaySlope k r) *
    (tensorT g r : ℂ)).re
  have hEq (r : ℝ) (hr : r ∈ Ioi a) : flux r = f r := by
    have hp : 0 < r := ha.trans hr
    change deriv (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j)) r * tensorT g r = _
    rw [(hTrace.eventuallyEq_of_mem (Ioi_mem_nhds hp)).deriv_eq,
      (oddQuadrupoleAnnularTrace_hasDerivAt hs hw.continuous.continuousOn hp).deriv]
    simp [f, Complex.mul_re]
  have hFlux := oddQuadrupoleAnnularFlux_integrable hs hst hw hwSupp hg ha h₁
  have hZero (r : ℝ) (hr : r ∈ Ioi (0 : ℝ) \ Ioi a) : flux r = 0 := by
    have hle : r ≤ a := le_of_not_gt hr.2
    have hi : (∫ y in (0 : ℝ)..r, g y) = 0 := by
      calc
        (∫ y in (0 : ℝ)..r, g y) = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le hr.1.le] at hy
          exact h₀ y (hy.2.trans hle)
        _ = 0 := intervalIntegral.integral_zero
    simp [flux, tensorT, h₀ r hle, hi]
  have hSub : Ioi a ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans hr
  constructor
  · have hRestricted : IntegrableOn flux (Ioi a) :=
      hFlux.congr_fun (fun r hr => (hEq r hr).symm) measurableSet_Ioi
    exact hRestricted.of_forall_sdiff_eq_zero measurableSet_Ioi hZero
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hSub hZero,
      setIntegral_congr_fun measurableSet_Ioi hEq]
    exact oddQuadrupoleAnnularPairing hs hw.continuous.continuousOn hg ha h₀ h₁ hFlux

/-- Once the averaged optical sources and tip limits are matched, the
actual polar profile is the odd profile of the rotated probe on the same
marked ray. The profiles use the original vertex-anchored tensor primitive. -/
theorem polarQuadrupoleProfile_eq_rotated_of_optical_eq
    (c : Constants) (H : Harmonics) (z : Amp) (U W : ℝ → Rays) (j : Fin 5)
    (hOpt : let f := matchedScreenStrain c H z U (polarQuadrupoleMode j)
     let g := matchedScreenStrain c H (rotateTensorAmplitude z) W (oddQuadrupoleMode j)
     ∀ r > 0, DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ g r ∧
       DifferentiableAt ℝ (fun t => t^2 * deriv f t) r ∧
       DifferentiableAt ℝ (fun t => t^2 * deriv g t) r ∧
       deriv (fun t => t^2 * deriv f t) r = deriv (fun t => t^2 * deriv g t) r)
    (hTipPolar : Tendsto (fun t => t^2 *
      deriv (matchedScreenStrain c H z U (polarQuadrupoleMode j)) t) (𝓝[>] 0) (𝓝 0))
    (hTipOdd : Tendsto (fun t => t^2 *
      deriv (matchedScreenStrain c H (rotateTensorAmplitude z) W (oddQuadrupoleMode j)) t)
      (𝓝[>] 0) (𝓝 0))
    (hInt : ∀ r > 0, IntervalIntegrable (fun t => t *
      matchedScreenStrain c H (rotateTensorAmplitude z) W (oddQuadrupoleMode j) t) volume 0 r) :
    EqOn (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j))
      (Canonical.FlatCone.profile c H (rotateTensorAmplitude z) W (oddQuadrupoleMode j)) (Ioi 0) := by
  rw [matchedTensorProfile_eq_primitive c H z U (by simp [polarQuadrupoleMode]),
    matchedTensorProfile_eq_primitive c H (rotateTensorAmplitude z) W (by simp [oddQuadrupoleMode])]
  exact tensorT_radiusStrain_eq_of_optical_eq (fun r hr => (hOpt r hr).1)
    (fun r hr => (hOpt r hr).2.1) (fun r hr => (hOpt r hr).2.2.1)
    (fun r hr => (hOpt r hr).2.2.2.1) (fun r hr => (hOpt r hr).2.2.2.2)
    hTipPolar hTipOdd hInt

/-- Equality of the optical profiles transfers the signed pairing on the
whole positive ray, including the exterior part of the tensor primitive. -/
theorem polarQuadrupoleMatchedFlux_of_rotated_profile
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z)
    (U : ℝ → Rays) {W : ℝ → Rays}
    (hW : Canonical.FlatCone.RaysAt c I (rotateTensorAmplitude z) W)
    (H : Harmonics) (j : Fin 5)
    (hProfile : EqOn (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j))
      (Canonical.FlatCone.profile c H (rotateTensorAmplitude z) W (oddQuadrupoleMode j)) (Ioi 0)) :
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ ∀ {g : ℝ → ℝ}, Continuous g →
      ∀ {a b : ℝ}, 0 < a → (∀ r ≤ a, g r = 0) → (∀ r ≥ b, g r = 0) →
      let flux := fun r => deriv (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j)) r *
        tensorT g r
      IntegrableOn flux (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), flux r) =
        (∫ k in momentumAnnulus s t,
          polarQuadrupolePhysicalWeight c H j (2 * I.center) z k *
            oddQuadrupolePositiveTransform g k).re := by
  obtain ⟨s,t,hs,hst,hFlux⟩ := oddQuadrupoleMatchedFlux (rotateTensorAmplitude_annular hz) hW H j
  refine ⟨s,t,hs,hst,?_⟩
  intro g hg a b ha h₀ h₁
  have hDeriv (r : ℝ) (hr : r ∈ Ioi 0) :
      deriv (Canonical.FlatCone.profile c H z U (polarQuadrupoleMode j)) r =
        deriv (Canonical.FlatCone.profile c H (rotateTensorAmplitude z) W (oddQuadrupoleMode j)) r :=
    (hProfile.eventuallyEq_of_mem (Ioi_mem_nhds hr)).deriv_eq
  obtain ⟨hIntegrable,hPair⟩ := hFlux hg ha h₀ h₁
  simp_rw [oddQuadrupolePhysicalWeight_rotate_eq_polar] at hPair
  exact ⟨hIntegrable.congr_fun (fun r hr => by rw [hDeriv r hr]) measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi (fun r hr => by rw [hDeriv r hr])).trans hPair⟩


end QG.Scalar.Laboratory
