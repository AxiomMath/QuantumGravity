import QG.Scalar.Fields.Newton.Angular.HighAngularPlateau
import QG.Scalar.Fields.Newton.Readings.HighPhaseLegs
import QG.Scalar.Fields.Newton.Activation.NewtonSoftReadings
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
import QG.Scalar.Laboratory.Paths.PathLoads
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLowerEdgeProfiles

/-! Exact scalar and angular activation readings on the dilated strong phase. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (dilatedEnergy)
open Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private toEnergy_toAmp X_ae from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private flux_component from QG.Scalar.Laboratory.Newton.Flow.NewtonOrderedPlateau
open private sq_weightAmp from QG.Scalar.Laboratory.Paths.PathLoads
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- In three momentum dimensions the dilation multiplies the soft density
integral by the scale, with the frequency rescaled and the direction fixed. -/
private theorem soft_density_dilation (c : Constants) (F : Profiles) (j : ℕ)
    {s : ℝ} (hs : 0 < s) (a : Amp) (q : Fin 6) :
    (∫ k, newtonSoftWeights F j (omega c 1 k) k q * ScalarModel.sq (dilatedEnergy s a) k) =
      s * ∫ k, newtonSoftWeights F j (s⁻¹ * (c.length * ‖k‖)) k q * ScalarModel.sq a k := by
  let g (k : Space3) :=
    newtonSoftWeights F j (s⁻¹ * (c.length * ‖k‖)) k q * ScalarModel.sq a k
  have hWeight (k : Space3) :
      newtonSoftWeights F j (omega c 1 k) k q =
        newtonSoftWeights F j (s⁻¹ * (c.length * ‖s • k‖)) (s • k) q := by
    have hω : s⁻¹ * (c.length * ‖s • k‖) = omega c 1 k := by
      rw [omega, one_mul, norm_smul, Real.norm_of_nonneg hs.le]
      field_simp [hs.ne']
    rw [hω]
    simp only [newtonSoftWeights, unitDirection_pos_smul s hs k]
  have hSq (k : Space3) : ScalarModel.sq (dilatedEnergy s a) k = s ^ 4 * ScalarModel.sq a (s • k) := by
    simp only [ScalarModel.sq, dilatedEnergy, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs.le, mul_pow, ← pow_mul, Finset.mul_sum]
  have hIntegrand :
      (fun k => newtonSoftWeights F j (omega c 1 k) k q * ScalarModel.sq (dilatedEnergy s a) k) =
        fun k => s ^ 4 * g (s • k) := by
    funext k
    rw [hWeight, hSq]
    dsimp only [g]
    ring
  rw [hIntegrand, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g s
    (hR := hs.le), finrank_euclideanSpace_fin, smul_eq_mul]
  change s ^ 4 * ((s ^ 3)⁻¹ * ∫ k, g k) = s * ∫ k, g k
  field_simp [hs.ne']

private theorem soft_phase_reading {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ d.windows.stage (scale i))
    {L : ℝ} (hL : 0 < L) (x : ↥freeSpace) {y : Amp} (hy : X 2 y)
    (hyx : trialStrongPoint hy = newtonPhaseDilation
      (div_pos hL (show 0 < scale i by unfold scale; positivity)) x)
    (q : Fin 6) :
    c.mass * highPhaseActivation d F i hL q.succ x =
      ∫ k, newtonSoftWeights F (d.windows.stage (scale i)) (omega c 1 k) k q * ScalarModel.sq y k := by
  let j := d.windows.stage (scale i)
  let s := L / scale i
  have hr : 0 < scale i := by unfold scale; positivity
  have hs : 0 < s := div_pos hL hr
  have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  obtain ⟨a, ha, hax⟩ := freeSpace_realize x.property
  let u := toAmp c a
  have hu_ae : toEnergy c u =ᵐ[volume] a := toEnergy_toAmp c a
  have hu : X 2 (toEnergy c u) := X_ae ha hu_ae.symm
  have hux : trialStrongPoint hu = x := Subtype.ext
    ((Canonical.SmallBranch.coordinates_congr hu ha hu_ae).trans hax)
  have hDil : trialStrongPoint hy = trialStrongPoint (dilatedEnergy_X_of_pos hs hu).1 :=
    hyx.trans ((congrArg (newtonPhaseDilation hs) hux.symm).trans (newtonPhaseDilation_apply hs hu))
  have hA : y =ᵐ[volume] dilatedEnergy s (toEnergy c u) :=
    Canonical.SmallBranch.ae_eq_of_coordinates_eq hy (dilatedEnergy_X_of_pos hs hu).1
      (congrArg (fun z : ↥freeSpace => z.val) hDil)
  have hRead := (high_phase_activation d F i hj hL q.succ).2.2.2 hu
  let ζ := trialOrderedExteriorTaper d.windows i
  change highPhaseActivation d F i hL q.succ (trialStrongPoint hu) =
    newtonReading u L (scale i) (newtonActivationLeg c F j (scale i) ζ q.succ) at hRead
  rw [hux, newton_soft_readings c F j hL hr ζ u q] at hRead
  calc
    _ = s * ∫ k, newtonSoftWeights F j (s⁻¹ * (c.length * ‖k‖)) k q *
        ScalarModel.sq (toEnergy c u) k := by
      have hFactor : c.mass * (s / c.mass) = s := by field_simp [hm.ne']
      rw [hRead, ← mul_assoc]
      change (c.mass * (s / c.mass)) * _ = _
      rw [hFactor]
    _ = ∫ k, newtonSoftWeights F j (omega c 1 k) k q *
        ScalarModel.sq (dilatedEnergy s (toEnergy c u)) k :=
      (soft_density_dilation c F j hs (toEnergy c u) q).symm
    _ = _ := integral_congr_ae (hA.mono fun k hk => by simp only [ScalarModel.sq, hk, j])

/-- The scalar activation is the energy of the lower-edge filtered field.
The remaining three angular coordinates give its flux, which identifies
the quartic angular defect. The lambda reading is bounded by the energy
reading whenever its squared weight is bounded by the squared taper. -/
theorem high_angular_read {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ d.windows.stage (scale i))
    (hLambda : ∀ w, (F.lambda (d.windows.stage (scale i)) w) ^ 2 ≤
      (theta F (d.windows.stage (scale i)) w) ^ 2)
    {L : ℝ} (hL : 0 < L) (x : ↥freeSpace) {y : Amp} (hy : X 2 y)
    (hyx : trialStrongPoint hy = newtonPhaseDilation
      (div_pos hL (show 0 < scale i by unfold scale; positivity)) x) :
    let j := d.windows.stage (scale i)
    let f := weightAmp (fun k => trialThetaAtLowerEdge F j 1 (omega c 1 k)) y
    let p := fun q => highPhaseActivation d F i hL q x
    p 1 ≤ p 2 ∧ c.mass * p 2 = normAmp f ^ 2 ∧
      c.mass ^ 2 * (p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)) =
        normAmp f ^ 4 - ‖flux f‖ ^ 2 := by
  intro j f p
  let θ (k : Space3) := trialThetaAtLowerEdge F j 1 (omega c 1 k)
  let lambdaWeight (k : Space3) := F.lambda j (omega c 1 k)
  let g := weightAmp lambdaWeight y
  have hθ (k : Space3) : θ k = theta F j (omega c 1 k) :=
    trialThetaAtLowerEdge_one F hj _
  have hω : Continuous (omega c 1) := by unfold omega; fun_prop
  have hyAmp := (amplitude_norm_of_X hy).1
  have hf : Amplitude f :=
    weighted_amp_of_bound hyAmp ((trialThetaAtLowerEdge_continuous F j 1).measurable.comp
      hω.measurable) zero_le_one fun k => by
        have hk := trialThetaAtLowerEdge_range F j 1 (omega c 1 k)
        exact (abs_of_nonneg hk.1).trans_le hk.2
  have hg : Amplitude g :=
    weighted_amp_of_bound hyAmp ((F.lambdaSmooth j 0).continuous.measurable.comp hω.measurable)
      zero_le_one fun k => by
        have hk := F.lambdaRange j (omega c 1 k)
        exact (abs_of_nonneg hk.1).trans_le hk.2
  have hOne : c.mass * p 1 = ∫ k, ScalarModel.sq g k := by
    refine (soft_phase_reading d F i hj hL x hy hyx 0).trans (integral_congr_ae ?_)
    exact ae_of_all _ fun k => (sq_weightAmp k lambdaWeight y).symm
  have hTwo : c.mass * p 2 = ∫ k, ScalarModel.sq f k := by
    refine (soft_phase_reading d F i hj hL x hy hyx 1).trans (integral_congr_ae ?_)
    refine ae_of_all _ fun k => ?_
    change theta F j (omega c 1 k) ^ 2 * ScalarModel.sq y k = ScalarModel.sq f k
    rw [← hθ k, show ScalarModel.sq f k = _ from sq_weightAmp k θ y]
  have hAngular (q : Fin 3) :
      c.mass * p (Fin.natAdd 3 q).succ = flux f q := by
    refine (soft_phase_reading d F i hj hL x hy hyx (Fin.natAdd 3 q)).trans
      ((integral_congr_ae ?_).trans (flux_component hf q).symm)
    refine ae_of_all _ fun k => ?_
    have hWeight :
        newtonSoftWeights F j (omega c 1 k) k (Fin.natAdd 3 q) =
          θ k ^ 2 * unitDirection k q := by
      rw [hθ k]
      fin_cases q <;> rfl
    change newtonSoftWeights F j (omega c 1 k) k (Fin.natAdd 3 q) * ScalarModel.sq y k =
      unitDirection k q * ScalarModel.sq f k
    rw [hWeight, show ScalarModel.sq f k = _ from sq_weightAmp k θ y]
    ring
  have hOrder : p 1 ≤ p 2 := by
    have hm : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
    apply le_of_mul_le_mul_left _ hm
    rw [hOne, hTwo]
    apply integral_mono (integrable_fibreNormSq hg) (integrable_fibreNormSq hf)
    intro k
    change ScalarModel.sq g k ≤ ScalarModel.sq f k
    rw [show ScalarModel.sq g k = _ from sq_weightAmp k lambdaWeight y,
      show ScalarModel.sq f k = _ from sq_weightAmp k θ y, hθ k]
    exact mul_le_mul_of_nonneg_right (hLambda (omega c 1 k))
      (Finset.sum_nonneg fun a _ => sq_nonneg ‖y k a‖)
  have hEnergy := hTwo.trans (energy_annuli_density_norm f hf)
  have hFlux₀ : c.mass * p 4 = flux f 0 := hAngular 0
  have hFlux₁ : c.mass * p 5 = flux f 1 := hAngular 1
  have hFlux₂ : c.mass * p 6 = flux f 2 := hAngular 2
  refine ⟨hOrder, hEnergy, ?_⟩
  calc
    _ = (c.mass * p 2) ^ 2 - ((c.mass * p 4) ^ 2 + (c.mass * p 5) ^ 2 +
        (c.mass * p 6) ^ 2) := by ring
    _ = _ := by
      rw [hEnergy, hFlux₀, hFlux₁, hFlux₂, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      ring

/-- The stage growth and lambda plateau give all three readings at every
sufficiently large scale index, uniformly in the positive dilation and
the strong phase point. -/
theorem high_angular_read_eventually {c : Constants} {M : UpperMesh} (d : Design c M)
    (F : Profiles) :
    ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L) (x : ↥freeSpace)
      {y : Amp} (hy : X 2 y), trialStrongPoint hy = newtonPhaseDilation
        (div_pos hL (show 0 < scale i by unfold scale; positivity)) x →
      let j := d.windows.stage (scale i)
      let f := weightAmp (fun k => trialThetaAtLowerEdge F j 1 (omega c 1 k)) y
      let p := fun q => highPhaseActivation d F i hL q x
      p 1 ≤ p 2 ∧ c.mass * p 2 = normAmp f ^ 2 ∧
        c.mass ^ 2 * (p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)) =
          normAmp f ^ 4 - ‖flux f‖ ^ 2 := by
  have hTop : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [hTop.eventually (eventually_ge_atTop 3)] with i hj
  intro L hL x y hy hyx
  exact high_angular_read d F i hj (high_angular_lambda_sq_le hj F) hL x hy hyx

end QG.Scalar.Fields
