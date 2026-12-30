import QG.Scalar.Geometry.MassVariation.MassRaySegmentMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant
import QG.Scalar.Geometry.MassVariation.MassRayFrozenCoordinates

/-! The physical Hessian on an auxiliary segment with fixed multipliers. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 900000

open private canonicalSegmentValues_eq from QG.Scalar.Geometry.MassVariation.MassRaySelectedSecant
open private freezeAuxiliaryMultipliers_regular freezeAuxiliaryMultipliers_two auxFields_two_combination from QG.Scalar.Geometry.MassVariation.MassRayFrozenPrimalSecant

private theorem canonicalSegmentRates_eq_of_smooth {y : Amp} {a b : Aux}
    (ha : Energy.RegularPoint units y a)
    (hA : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    (hB : ∀ f ∈ auxFields b, ContDiff ℝ 2 f)
    (θ : ℝ) (x : Space3) :
    (baseDensityRates units y ((1-θ) • a + θ • b) x).coords =
      (1-θ) • (baseDensityRates units y a x).coords + θ • (baseDensityRates units y b x).coords := by
  let d := b-a
  have hD (f : Function3) (hf : f ∈ auxFields d) : DifferentiableAt ℝ f x := by
    have he : d = (1 : ℝ) • b + (-1 : ℝ) • a := by simp [d,sub_eq_add_neg]
    rw [he] at hf
    exact (auxFields_two_combination hB hA 1 (-1) f hf).differentiable (by decide) x
  have H (r : ℝ) :
      baseDensityRates units y (a+r • d) x =
        (baseDensityRates units y a x).shiftBy (densityRatesDirection d x) r :=
    densityRates_affine units (Energy.data y) a d r x
      (fun f hf => (hA f hf).differentiable (by decide) x) hD
      (fun i j => (ha.metric i j).differentiable (by norm_num) x)
  have h₁ := H 1
  rw [one_smul, add_sub_cancel] at h₁
  have hθ : (1-θ) • a + θ • b = a + θ • d := by
    simp only [d,sub_smul,one_smul,smul_sub]
    abel
  have hshift (U V : DensityRates) (r : ℝ) :
      (U.shiftBy V r).coords = U.coords + r • V.coords := rfl
  rw [hθ,H,h₁,hshift,hshift,one_smul]
  simp only [smul_add,sub_smul,one_smul]
  abel

/-- Comparing the two endpoints of the frozen segment in uniform
physical values and Lebesgue L³ rates identifies the actual stationary
solutions close to a fixed compact-continuation entrance. -/
theorem continuation_stationary_eq_of_frozenPrimal_coordinates
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp) (hw : SmoothEnergy w)
    (a b : ℝ → Aux)
    (ha : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0 (a s))
    (hb : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.Stationary units (A.y t+s • w) 0 (b s))
    (hrep : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ u v : AuxiliarySlot → ScalarCompletion 6,
      (∀ q x, dirichletValue 4 (u q) x = auxiliarySlot (a s) q x) ∧
      (∀ q x, dirichletValue 4 (v q) x = auxiliarySlot (b s) q x)) :
    let f (s : ℝ) := freezeAuxiliaryMultipliers (a s) (b s)
    let y (s : ℝ) := A.y t+s • w
    let V (s : ℝ) (c : Aux) (x : Space3) := (baseDensityValues units (y s) c x).coords
    let D (s : ℝ) (c : Aux) (x : Space3) := (baseDensityRates units (y s) c x).coords
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s (a s)) ∧ Continuous (V s (f s)) ∧
      Continuous (D s (a s)) ∧ Continuous (D s (f s)) ∧
      MemLp (D s (a s)) 3 volume ∧ MemLp (D s (f s)) 3 volume) →
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖V s (a s) x - V₀ x‖ < ε ∧ ‖V s (f s) x - V₀ x‖ < ε) →
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ),
      lpNorm (D s (a s) - D₀) 3 volume < ε ∧ lpNorm (D s (f s) - D₀) 3 volume < ε) →
    a =ᶠ[𝓝 (0 : ℝ)] b := by
  intro f y V D V₀ D₀ hreg hval hrate
  obtain ⟨_,_,B,hB⟩ := A.stationary {t} isCompact_singleton 6
  obtain ⟨T,hT,hInv⟩ := continuationCentreHessian_inverse A t (hB t (by simp)).2.2.1
  let C := max (B 0) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCinv (z : WeakAuxiliary) : ‖T.symm z‖ ≤ C * ‖z‖ :=
    (hInv z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let K := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  let Q := C * (2*K)
  have hQ : 0 ≤ Q := mul_nonneg hC (by dsimp only [K]; positivity)
  let ε := 1/(Q+1)
  have hε : 0 < ε := div_pos zero_lt_one (by positivity)
  have hsmall : C * (2 * (K * ε)) < 1 := by
    rw [← mul_assoc 2 K ε, ← mul_assoc C (2*K) ε]
    change Q * (1/(Q+1)) < 1
    rw [mul_one_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨R,m,hm,hcentre⟩ := continuation_centre_value_margin A t
  have hV₀ : Continuous V₀ := ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
  have hD₀ := continuation_centre_rate_spatialJetMemLp A t
  have h := eventually_interpolation_multiplier_bound units V₀ D₀
    (fun s => V s (a s)) (fun s => V s (f s)) (fun s => D s (a s)) (fun s => D s (f s))
    hV₀ (hD₀.smooth 0).continuous (hD₀.memLp []) hm hcentre hreg hval hrate hε
  filter_upwards [ha,hb,hrep,h] with s hsa hsb hrep hs
  obtain ⟨u,v,hu,hv⟩ := hrep
  have hy : SmoothEnergy (y s) := fun n => x_add ((A.lift t).2.1 n) (x_smul s (hw n))
  refine stationary_auxiliary_eq_of_frozenPrimal_kernelBound hy hsa hsb u v hu hv T
    (continuationCentreHessianCoefficients A t) (canonicalHessianKernel units (A.y t) (A.a t))
    hT (continuationCentreHessianCoefficients_ae A t) hCinv hC hε.le hsmall (fun θ hθ => ?_)
  let c := (1-θ) • a s + θ • f s
  have hV (x : Space3) : (1-θ) • V s (a s) x + θ • V s (f s) x =
      (baseDensityValues units (y s) c x).coords := (canonicalSegmentValues_eq hy _ _ θ x).symm
  have hD (x : Space3) : (1-θ) • D s (a s) x + θ • D s (f s) x =
      (baseDensityRates units (y s) c x).coords :=
    (canonicalSegmentRates_eq_of_smooth (Energy.regularPoint_of_stationary hsa hy)
      (fun w hw => (hsa.regular w hw).1 2) (fun w hw => (freezeAuxiliaryMultipliers_regular hy hsa hsb).2 w hw 2) θ x).symm
  have hrV (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hrD (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
  have hK (i j : AuxiliaryJet) : MemLp (canonicalHessianKernel units (y s) c i j)
      (coefficientExponent i j) volume := by
    change MemLp (fun x => densityJetCoefficient units (baseDensityValues units (y s) c x)
      (baseDensityRates units (y s) c x) i j) (coefficientExponent i j) volume
    simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD] using (hs θ hθ).1 i j
  refine ⟨fun i j => (hK i j).toLp _, fun i j => (hK i j).coeFn_toLp, ?_⟩
  simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD,canonicalHessianKernel,V₀,D₀,Pi.sub_def]
    using (hs θ hθ).2

/-- One pair of physical coordinate tolerances at the entrance gives
uniqueness against a completed weak-critical graph endpoint. The two
endpoint fields need only two spatial derivatives. -/
theorem continuation_weak_eq_of_frozenPrimal_close
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) :
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    ∃ v > (0 : ℝ), ∃ d > (0 : ℝ), ∀ (y : Amp) (a b : Aux),
      SmoothEnergy y → Energy.RegularPoint units y a → Energy.RegularPoint units y b →
      (∀ f ∈ auxFields a, ContDiff ℝ 2 f) → (∀ f ∈ auxFields b, ContDiff ℝ 2 f) →
      (∀ w : TestAux, compactAux w → weakVariation units y a (testAux w) = 0) →
      (∀ w : TestAux, compactAux w → weakVariation units y b (testAux w) = 0) →
      ∀ u z : AuxiliarySlot → ScalarCompletion 6,
        (∀ q x, dirichletValue 4 (u q) x = auxiliarySlot a q x) →
        (∀ q x, dirichletValue 4 (z q) x = auxiliarySlot b q x) →
        let f := freezeAuxiliaryMultipliers a b
        let V (c : Aux) (x : Space3) := (baseDensityValues units y c x).coords
        let D (c : Aux) (x : Space3) := (baseDensityRates units y c x).coords
        (Continuous (V a) ∧ Continuous (V f) ∧ Continuous (D a) ∧ Continuous (D f) ∧
          MemLp (D a) 3 volume ∧ MemLp (D f) 3 volume) →
        (∀ x, ‖V a x - V₀ x‖ < v ∧ ‖V f x - V₀ x‖ < v) →
        (lpNorm (D a - D₀) 3 volume < d ∧ lpNorm (D f - D₀) 3 volume < d) →
        a = b := by
  intro V₀ D₀
  obtain ⟨_,_,B,hB⟩ := A.stationary {t} isCompact_singleton 6
  obtain ⟨T,hT,hInv⟩ := continuationCentreHessian_inverse A t (hB t (by simp)).2.2.1
  let C := max (B 0) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCinv (z : WeakAuxiliary) : ‖T.symm z‖ ≤ C * ‖z‖ :=
    (hInv z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let K := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  let Q := C * (2*K)
  have hQ : 0 ≤ Q := mul_nonneg hC (by dsimp only [K]; positivity)
  let ε := 1/(Q+1)
  have hε : 0 < ε := div_pos zero_lt_one (by positivity)
  have hsmall : C * (2 * (K * ε)) < 1 := by
    rw [← mul_assoc 2 K ε, ← mul_assoc C (2*K) ε]
    change Q * (1/(Q+1)) < 1
    rw [mul_one_div]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨R,m,hm,hcentre⟩ := continuation_centre_value_margin A t
  have hV₀ : Continuous V₀ := ((continuation_centre_value_spatialJetMemLp A t).smooth 0).continuous
  have hD₀ := continuation_centre_rate_spatialJetMemLp A t
  obtain ⟨v,hv,d,hd,hbound⟩ := interpolation_multiplier_bound_of_close units V₀ D₀
    hV₀ (hD₀.smooth 0).continuous (hD₀.memLp []) hm hcentre hε
  refine ⟨v,hv,d,hd,fun y a b hy ha hb hA hB hZeroA hZeroB u z hu hz => ?_⟩
  intro f V D hreg hval hrate
  have h := hbound (V a) (V f) (D a) (D f) hreg hval hrate
  refine weak_auxiliary_eq_of_frozenPrimal_kernelBound hy ha hb hA hB hZeroA hZeroB u z hu hz T
    (continuationCentreHessianCoefficients A t) (canonicalHessianKernel units (A.y t) (A.a t))
    hT (continuationCentreHessianCoefficients_ae A t) hCinv hC hε.le hsmall (fun θ hθ => ?_)
  let c := (1-θ) • a + θ • f
  have hV (x : Space3) : (1-θ) • V a x + θ • V f x =
      (baseDensityValues units y c x).coords := (canonicalSegmentValues_eq hy _ _ θ x).symm
  have hD (x : Space3) : (1-θ) • D a x + θ • D f x =
      (baseDensityRates units y c x).coords :=
    (canonicalSegmentRates_eq_of_smooth ha hA (freezeAuxiliaryMultipliers_two hy ha hb hA hB).2 θ x).symm
  have hrV (H : DensityValues) : DensityValues.ofCoords H.coords = H := by cases H; rfl
  have hrD (D : DensityRates) : DensityRates.ofCoords D.coords = D := by cases D; rfl
  have hK (i j : AuxiliaryJet) : MemLp (canonicalHessianKernel units y c i j)
      (coefficientExponent i j) volume := by
    change MemLp (fun x => densityJetCoefficient units (baseDensityValues units y c x)
      (baseDensityRates units y c x) i j) (coefficientExponent i j) volume
    simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD] using (h θ hθ).1 i j
  refine ⟨fun i j => (hK i j).toLp _,fun i j => (hK i j).coeFn_toLp,?_⟩
  simpa only [hV,hD,fieldHessianCoefficient,hrV,hrD,canonicalHessianKernel,V₀,D₀,Pi.sub_def]
    using (h θ hθ).2

end QG.Scalar.Geometry.Dirichlet
