import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Transport of the energy-domain skew flux through the original affine clock. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped ContDiff Topology Interval

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory

attribute [local instance] faceMasterSpeciesCountable faceMasterModeCountable
  faceMasterModeMeasurable faceMasterModeSingleton

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label}

private theorem stationFluxAffine_image (D : Diamond e b z) :
    D.affine '' Ioo 0 D.rim = Ioo 0 D.B := by
  rw [ContinuousOn.image_Ioo_of_strictMonoOn D.regular.2.2.2.2.2.1.le D.affineClock.1
    D.affineClock.2.1, D.ends.1, D.ends.2.1]

/-- The inverse clock is differentiable throughout the open affine interval,
so the preimage of any affine null set is radially null. -/
private theorem stationFluxAffine_pullback_ae (D : Diamond e b z) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂(volume.restrict (Ioo 0 D.B)), p t) :
    ∀ᵐ r ∂(volume.restrict (Ioo 0 D.rim)), p (D.affine r) := by
  let E := {t : ℝ | ¬p t} ∩ Ioo 0 D.B
  let R := Function.invFunOn D.affine (Icc 0 D.rim)
  have hE : volume E = 0 := by
    simpa only [ae_iff, Measure.restrict_apply' measurableSet_Ioo, E] using hp
  have hR : DifferentiableOn ℝ R E :=
    fun t ht => (faceAffineInverse_hasDerivAt D ht.2).differentiableAt.differentiableWithinAt
  have hRE := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hR hE
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  refine measure_mono_null (t := R '' E) ?_ hRE
  intro r hr
  have hrB : D.affine r ∈ Ioo 0 D.B :=
    stationFluxAffine_image D ▸ mem_image_of_mem _ hr.2
  exact ⟨D.affine r, ⟨hr.1,hrB⟩, D.affineClock.2.1.injOn.leftInvOn_invFunOn
    (Ioo_subset_Icc_self hr.2)⟩

private theorem stationFluxAffine_mode (D : Diamond e b z) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 D.B)
    (hg : AbsolutelyContinuousOnInterval g 0 D.B)
    (hInt : IntegrableOn (fun t => f t * deriv g t - deriv f t * g t) (Ioo 0 D.B)) :
    let F (r : ℝ) := Real.sqrt c.hbar * f (D.affine r)
    let G (r : ℝ) := Real.sqrt c.hbar * g (D.affine r)
    let w (r : ℝ) := F r * deriv G r - deriv F r * G r
    IntegrableOn w (Ioc 0 D.rim) ∧
      (∫ r in Ioc 0 D.rim, w r) =
        c.hbar * ∫ t in (0 : ℝ)..D.B, f t * deriv g t - deriv f t * g t := by
  intro F G w
  let q (t : ℝ) := c.hbar * (f t * deriv g t - deriv f t * g t)
  have hb : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hClock (r : ℝ) (hr : r ∈ Ioo 0 D.rim) : HasDerivAt D.affine (D.k (0,r)) r :=
    (D.chart.2.2.2 (0,r) (D.chart.2.1 (Ioo_subset_Ioc_self hr))).2.2.2.1 rfl
  have hDiff {v : ℝ → ℝ} (hv : AbsolutelyContinuousOnInterval v 0 D.B) :
      ∀ᵐ t ∂(volume.restrict (Ioo 0 D.B)), DifferentiableAt ℝ v t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hv.ae_differentiableAt]
      with t ht hd
    exact hd (by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self ht)
  have hEq : w =ᵐ[volume.restrict (Ioo 0 D.rim)]
      fun r => D.k (0,r) • q (D.affine r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, stationFluxAffine_pullback_ae D (hDiff hf),
      stationFluxAffine_pullback_ae D (hDiff hg)] with r hr hfr hgr
    have hFd : HasDerivAt F (Real.sqrt c.hbar * (deriv f (D.affine r) * D.k (0,r))) r :=
      ((hfr.hasDerivAt.comp r (hClock r hr)).const_mul _)
    have hGd : HasDerivAt G (Real.sqrt c.hbar * (deriv g (D.affine r) * D.k (0,r))) r :=
      ((hgr.hasDerivAt.comp r (hClock r hr)).const_mul _)
    change F r * deriv G r - deriv F r * G r = D.k (0,r) • q (D.affine r)
    rw [hFd.deriv,hGd.deriv,smul_eq_mul]
    dsimp only [F,G,q]
    calc
      _ = (Real.sqrt c.hbar)^2 * D.k (0,r) *
          (f (D.affine r) * deriv g (D.affine r) - deriv f (D.affine r) * g (D.affine r)) := by ring
      _ = _ := by rw [Real.sq_sqrt c.quantum.le]; ring
  have hDeriv (r : ℝ) (hr : r ∈ Ioo 0 D.rim) :
      HasDerivWithinAt D.affine (D.k (0,r)) (Ioo 0 D.rim) r :=
    (hClock r hr).hasDerivWithinAt
  have hMono := D.affineClock.2.1.monotoneOn.mono (Ioo_subset_Icc_self : Ioo 0 D.rim ⊆ _)
  have hq : IntegrableOn q (Ioo 0 D.B) := hInt.const_mul _
  have hR := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo hDeriv hMono q).mp (stationFluxAffine_image D ▸ hq)
  refine ⟨?_,?_⟩
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hR.congr hEq.symm
  rw [integral_Ioc_eq_integral_Ioo,integral_congr_ae hEq,
    ← integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hDeriv hMono q,
    stationFluxAffine_image D, intervalIntegral.integral_of_le hb.le,
    integral_Ioc_eq_integral_Ioo]
  exact integral_const_mul _ _

/-- The action-unit skew flux of all radial pullbacks equals the negative
canonical affine pairing, including absolute summability of the mode integrals. -/
theorem stationFluxAffine_hasSum (D : Diamond e b z) {positive : Bool} {F G : Profile}
    (hF : energyDomain positive D.B F) (hG : energyDomain positive D.B G) :
    let Y (j : ModeIndex) (r : ℝ) := Real.sqrt c.hbar * F j (D.affine r)
    let Z (j : ModeIndex) (r : ℝ) := Real.sqrt c.hbar * G j (D.affine r)
    let w (j : ModeIndex) (r : ℝ) := Y j r * deriv (Z j) r - deriv (Y j) r * Z j r
    (∀ j, IntegrableOn (w j) (Ioc 0 D.rim)) ∧
      HasSum (fun j => ∫ r in Ioc 0 D.rim, w j r) (-(c.hbar * faceSigma D.B F G)) := by
  intro Y Z w
  let s (j : ModeIndex) (t : ℝ) := F j t * deriv (G j) t - deriv (F j) t * G j t
  have hB : 0 < D.B := D.regular.2.2.2.2.2.2.1
  have hI : Integrable (fun p : ModeIndex × ℝ => s p.1 p.2) (faceAffineMeasure D.B) := by
    have h₁ := (facePosition_memLp hB hF).integrable_mul (faceDerivative_memLp hG)
    have h₂ := (faceDerivative_memLp hF).integrable_mul (facePosition_memLp hB hG)
    exact h₁.sub h₂
  have hSections : ∀ j, IntegrableOn (s j) (Ioo 0 D.B) :=
    Measure.ae_count_iff.mp hI.prod_right_ae
  have hRadial (j : ModeIndex) : IntegrableOn (w j) (Ioc 0 D.rim) ∧
      (∫ r in Ioc 0 D.rim, w j r) = c.hbar * ∫ t in (0 : ℝ)..D.B, s j t :=
    stationFluxAffine_mode D (hF.2.1 j) (hG.2.1 j) (hSections j)
  have hSum : Summable (fun j => ∫ t in (0 : ℝ)..D.B, s j t) := by
    simp_rw [intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo]
    exact (integrable_count_iff.mp hI.integral_prod_left).of_norm
  refine ⟨fun j => (hRadial j).1,?_⟩
  rw [show (fun j => ∫ r in Ioc 0 D.rim, w j r) =
    (fun j => c.hbar * ∫ t in (0 : ℝ)..D.B, s j t) from funext fun j => (hRadial j).2]
  simpa only [faceSigma, mul_neg, neg_neg] using hSum.hasSum.mul_left c.hbar

end QG.Scalar.Measurements.Stations
