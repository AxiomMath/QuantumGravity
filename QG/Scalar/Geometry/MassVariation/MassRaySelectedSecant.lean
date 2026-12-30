import QG.Scalar.Geometry.MassVariation.MassRaySelectedCoordinates
import QG.Scalar.Geometry.MassVariation.MassRaySegmentMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayStationarySecant
import QG.Scalar.Geometry.MassVariation.MassRayActualHessian

/-! Exact coefficient multiplier comparison on the physical auxiliary
secant between two stationary lifts on the same free input. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048

open private auxValueMap flatMetricValues freeMetricValues values_affine from
  QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields

private theorem auxiliarySlot_linComb (a b : Aux) (l m : ℝ) (q : AuxiliarySlot) :
    auxiliarySlot (l • a + m • b) q = l • auxiliarySlot a q + m • auxiliarySlot b q := by
  rcases q with ⟨(_ | _), (_ | _)⟩ <;> rfl

private theorem canonicalSegmentValues_eq {y : Amp} (hy : SmoothEnergy y) (a b : Aux)
    (t : ℝ) (x : Space3) :
    (baseDensityValues units y ((1-t) • a + t • b) x).coords =
      (1-t) • (baseDensityValues units y a x).coords + t • (baseDensityValues units y b x).coords := by
  have he (c : Aux) : (baseDensityValues units y c x).coords = flatMetricValues + freeMetricValues y x +
      auxValueMap (fun q => auxiliarySlot c q x) := by
    simpa only [zero_smul, add_zero] using values_affine hy (v := (0 : Amp)) x_zero (fun _ => c) 0 x
  simp only [he, auxiliarySlot_linComb, Pi.add_apply, Pi.smul_apply]
  have hlin :
      (fun q => (1-t) • auxiliarySlot a q x + t • auxiliarySlot b q x) =
        (1-t) • (fun q => auxiliarySlot a q x) + t • (fun q => auxiliarySlot b q x) := rfl
  rw [hlin, map_add, map_smul, map_smul]
  simp only [smul_add, sub_smul, one_smul]
  abel

private theorem rateCoordinates_comb_entry (D E : DensityRates) (l m : ℝ) (i : RateIndex) :
    (DensityRates.ofCoords (l • D.coords + m • E.coords)).entry i = l * D.entry i + m * E.entry i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩ <;> rfl

private theorem canonicalSegmentRates_eq {y : Amp} (hy : SmoothEnergy y) {a b : Aux}
    (ha : Energy.Stationary units y 0 a) (hb : Energy.Stationary units y 0 b)
    (t : ℝ) (x : Space3) :
    (baseDensityRates units y ((1-t) • a + t • b) x).coords =
      (1-t) • (baseDensityRates units y a x).coords + t • (baseDensityRates units y b x).coords := by
  let c := (1-t) • a + t • b
  let F := (1-t) • (baseDensityRates units y a x).coords + t • (baseDensityRates units y b x).coords
  have hda (q : AuxiliarySlot) := ((ha.regular _ (auxiliarySlot_mem a q)).1 1).differentiable one_ne_zero
  have hdb (q : AuxiliarySlot) := ((hb.regular _ (auxiliarySlot_mem b q)).1 1).differentiable one_ne_zero
  have hdc (f : Function3) (hf : f ∈ auxFields c) : Differentiable ℝ f := by
    obtain ⟨q,rfl⟩ := mem_auxFields_iff.mp hf
    simp only [c, auxiliarySlot_linComb]
    exact ((hda q).const_smul _).add ((hdb q).const_smul _)
  have H (q : AuxiliarySlot) (k : Axis) :
      partialD (auxiliarySlot c q) k x =
        (1-t) * partialD (auxiliarySlot a q) k x + t * partialD (auxiliarySlot b q) k x := by
    simp only [c, auxiliarySlot_linComb]
    simp only [partialD, fderiv_add ((hda q).const_smul _ x) ((hdb q).const_smul _ x),
      fderiv_const_smul (hda q x), fderiv_const_smul (hdb q x), add_apply, smul_apply, smul_eq_mul]
  change (baseDensityRates units y c x).coords = F
  suffices he : baseDensityRates units y c x = DensityRates.ofCoords F by
    exact congrArg DensityRates.coords he
  apply DensityRates.entry_injective
  funext i
  have he (d : Aux) (hd : ∀ f ∈ auxFields d, Differentiable ℝ f) :
      (baseDensityRates units y d x).entry i = freeMassRate y i x +
        ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i * partialD (auxiliarySlot d l.1) l.2 x := by
    rw [baseDensityRates_eq_free_add hy hd, congrFun (rateDirection_eq_sum d i) x, Finset.sum_apply]
    rfl
  simp only [F]
  rw [rateCoordinates_comb_entry, he c hdc,
    he a fun f hf => ((ha.regular f hf).1 1).differentiable one_ne_zero,
    he b fun f hf => ((hb.regular f hf).1 1).differentiable one_ne_zero]
  have hsum (v : Aux) (s : ℝ) :
      (∑ l : AuxiliarySlot × Axis, rateGradientEntry l i * (s * partialD (auxiliarySlot v l.1) l.2 x)) =
        s * ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i * partialD (auxiliarySlot v l.1) l.2 x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [H, mul_add (rateGradientEntry _ _), Finset.sum_add_distrib, hsum]
  ring

/-- The affine segment of the two actual stationary auxiliaries has
the canonical Hessian kernels with entrywise L∞, L³ and L^(3/2) bounds
relative to the true radial entrance kernel. -/
theorem continuation_stationary_secant_eventually_kernelBound
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (a b : ℝ → Aux)
    (ha : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0 (a s))
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0 (b s))
    {ε : ℝ} (hε : 0 < ε) :
    let V (s : ℝ) (c : Aux) (x : Space3) := (baseDensityValues units (A.y t+s • w) c x).coords
    let D (s : ℝ) (c : Aux) (x : Space3) := (baseDensityRates units (A.y t+s • w) c x).coords
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s (a s)) ∧ Continuous (V s (b s)) ∧
      Continuous (D s (a s)) ∧ Continuous (D s (b s)) ∧
      MemLp (D s (a s)) 3 volume ∧ MemLp (D s (b s)) 3 volume) →
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖V s (a s) x - V₀ x‖ < ε ∧ ‖V s (b s) x - V₀ x‖ < ε) →
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ),
      lpNorm (D s (a s) - D₀) 3 volume < ε ∧ lpNorm (D s (b s) - D₀) 3 volume < ε) →
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, let c := (1-θ) • a s + θ • b s
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel units (A.y t+s • w) c i j) ∧
        AuxiliaryKernelBound (canonicalHessianKernel units (A.y t+s • w) c -
          canonicalHessianKernel units (A.y t) (A.a t)) ε := by
  intro V D V₀ D₀ hreg hval hrate
  obtain ⟨R,m,hm,hcentre⟩ := continuation_centre_value_margin A t
  have hV₀ : Continuous V₀ := ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
  have hD₀ := continuation_centre_rate_spatialJetMemLp A t
  have h := eventually_interpolation_multiplier_bound units V₀ D₀
    (fun s => V s (a s)) (fun s => V s (b s)) (fun s => D s (a s)) (fun s => D s (b s))
    hV₀ (hD₀.smooth 0).continuous (hD₀.memLp []) hm hcentre hreg hval hrate hε
  filter_upwards [ha,hb,h] with s hsa hsb hs θ hθ
  let y := A.y t+s • w
  let c := (1-θ) • a s + θ • b s
  have hy : SmoothEnergy y := fun n => x_add ((A.lift t).2.1 n) (x_smul s (hw n))
  have hV (x : Space3) : (1-θ) • V s (a s) x + θ • V s (b s) x =
      (baseDensityValues units y c x).coords := (canonicalSegmentValues_eq hy (a s) (b s) θ x).symm
  have hD (x : Space3) : (1-θ) • D s (a s) x + θ • D s (b s) x =
      (baseDensityRates units y c x).coords := (canonicalSegmentRates_eq hy hsa hsb θ x).symm
  have hrV (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hrD (K : DensityRates) : DensityRates.ofCoords K.coords = K := by cases K; rfl
  have hK (i j : AuxiliaryJet) : MemLp (canonicalHessianKernel units y c i j)
      (coefficientExponent i j) volume := by
    change MemLp (fun x => densityJetCoefficient units (baseDensityValues units y c x)
      (baseDensityRates units y c x) i j) (coefficientExponent i j) volume
    simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD] using (hs θ hθ).1 i j
  refine ⟨fun i j => (hK i j).toLp _, fun i j => (hK i j).coeFn_toLp, ?_⟩
  simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD,canonicalHessianKernel,V₀,D₀,Pi.sub_def]
    using (hs θ hθ).2

/-- Quantitatively small Hessian multipliers on the physical secant
identify the two represented stationary lifts using the exact inverse
at the original entrance. -/
theorem continuation_stationary_secant_eventually_eq
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (a b : ℝ → Aux)
    (ha : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0 (a s))
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0 (b s))
    (hrep : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ u v : AuxiliarySlot → ScalarCompletion 6,
      (∀ i x, dirichletValue 4 (u i) x = auxiliarySlot (a s) i x) ∧
      (∀ i x, dirichletValue 4 (v i) x = auxiliarySlot (b s) i x))
    (hsec : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1,
      let c := (1-θ) • a s + θ • b s
      ∃ K : WeakHessianCoefficients,
        (∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel units (A.y t+s • w) c i j) ∧
        AuxiliaryKernelBound (canonicalHessianKernel units (A.y t+s • w) c -
          canonicalHessianKernel units (A.y t) (A.a t)) ε) :
    a =ᶠ[𝓝 (0 : ℝ)] b := by
  obtain ⟨_,_,B,hB⟩ := A.stationary {t} isCompact_singleton 6
  obtain ⟨T,hT,hInv⟩ := continuationCentreHessian_inverse A t (hB t (by simp)).2.2.1
  let C := max (B 0) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCinv (z : WeakAuxiliary) : ‖T.symm z‖ ≤ C * ‖z‖ :=
    (hInv z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  let K := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  let Q := C*K
  have hQ : 0 ≤ Q := mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let ε := 1 / (Q+1)
  have hε : 0 < ε := div_pos zero_lt_one (by positivity)
  have hsmall : C * (K * ε) < 1 := by
    rw [← mul_assoc]
    change Q * (1 / (Q+1)) < 1
    rw [mul_one_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  filter_upwards [ha,hb,hrep,hsec ε hε] with s hsa hsb hrep hseg
  obtain ⟨u,v,hu,hv⟩ := hrep
  have hy : SmoothEnergy (A.y t+s • w) := fun n => x_add ((A.lift t).2.1 n) (x_smul s (hw n))
  exact stationary_auxiliary_eq_of_segment_kernelBound hy hsa hsb u v hu hv T
    (continuationCentreHessianCoefficients A t) (canonicalHessianKernel units (A.y t) (A.a t))
    hT (continuationCentreHessianCoefficients_ae A t) hCinv hC hε.le hsmall hseg

end QG.Scalar.Geometry.Dirichlet
