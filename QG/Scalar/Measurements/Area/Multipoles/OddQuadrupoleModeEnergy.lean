import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleRadialEnergy
import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleLiftEnergy

/-! Exact first-energy norm and complex Gram of the frozen odd-mode inverse. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate ContDiff

namespace QG.Scalar.Laboratory

open private oddQuadrupoleCutProfile oddQuadrupoleCutProfile_contDiff
  oddQuadrupoleLine_fourier_data from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverseRadial
open private oddQuadrupoleLift oddQuadrupoleLift_amplitude from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverse
open private oddQuadrupoleLift_radial_norm weightedOddQuadrupoleRadial_eq
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleLiftEnergy
open private weightedDipoleRadial weightedDipoleRadial_normSq weightedDipoleRadial_measurable
  from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission
open private cutConeLine cutConeLine_integrable cutConeLine_fourier_deriv cutConeLine_sq_integral
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleEnergy
open private transform1_half_plancherel from QG.Scalar.Measurements.Area.Multipoles.DipoleEnergy
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private transform1_zero from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem oddQuadrupole_transformedRow (j : Fin 5) (g : ℝ → ℝ) :
    transformShape (oddQuadrupoleProfile j g) (oddQuadrupoleMode j) = tensorT g := by
  classical
  have hn : (oddQuadrupoleMode j).type ≠ .scalar := by change Species.odd ≠ Species.scalar; decide
  simp only [transformShape, oddQuadrupoleProfile, ite_true, hn, ite_false]

private theorem oddQuadrupole_transformedRow_zero (j : Fin 5) (g : ℝ → ℝ)
    {i : ModeIndex} (hi : i ≠ oddQuadrupoleMode j) :
    transformShape (oddQuadrupoleProfile j g) i = 0 := by
  classical
  have h0 : tensorT (0 : ℝ → ℝ) = 0 := by funext r; simp [tensorT]
  simp [transformShape, oddQuadrupoleProfile, hi, h0]

private theorem oddQuadrupoleMode_eq_iff {i j : Fin 5} : oddQuadrupoleMode i = oddQuadrupoleMode j ↔ i = j := by
  constructor
  · intro h
    exact Fin.ext (congrArg (fun m : ModeIndex => m.component.val) h)
  · exact congrArg oddQuadrupoleMode

/-- With the canonical normalization, the energy of the explicit amplitude
is the whole-positive-ray characteristic energy of the transformed shape. -/
theorem oddQuadrupoleAmplitude_modeEnergy_eq (c : Constants) (H : Harmonics) (I : Band)
    (j : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (oddQuadrupoleAmplitude c H I j g))^2 =
      flatCone_modeEnergy (transformShape (oddQuadrupoleProfile j g)) (oddQuadrupoleMode j) := by
  let T := 2 * I.center
  let u := oddQuadrupoleCutProfile T g
  let F := transform1 (oddQuadrupoleLine I g)
  let R := weightedDipoleRadial c I F 0
  have hu : ContDiff ℝ 1 u := oddQuadrupoleCutProfile_contDiff I hg hs
  have hA : 0 < I.A := by unfold Band.A; linarith [I.inside.2]
  have hB : I.B < T := by unfold Band.B T; linarith [I.inside.2]
  have hT : 0 ≤ T := by dsimp [T]; linarith [I.inside.1, I.inside.2]
  have hu0 : u 0 = 0 := by
    have hg0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hA.not_gt (hs h).1)
    simp [u, oddQuadrupoleCutProfile, hg0]
  have huT : u T = 0 := by
    have hgT : g T = 0 := image_eq_zero_of_notMem_tsupport (fun h => hB.not_gt (hs h).2)
    simp [u, oddQuadrupoleCutProfile, hgT]
  have hEq : toEnergy c (oddQuadrupoleAmplitude c H I j g) = oddQuadrupoleLift H j R := by
    rw [← weightedOddQuadrupoleRadial_eq c H I j g 0]
    funext k
    simp [xWeight, weightedAmp]
  have hR (r : ℝ) (hr : 0 < r) : r^2 * ‖R r‖^2 = 2 * ((2*r)^2 * ‖F (2*r)‖^2) := by
    change r^2 * ‖weightedDipoleRadial c I F 0 r‖^2 = _
    rw [weightedDipoleRadial_normSq c I F 0 hr, pow_zero, one_mul]
    ring
  obtain ⟨hI,hF₂,_⟩ := oddQuadrupoleLine_fourier_data I hg hs
  have hRadial : IntegrableOn (fun r : ℝ => r^2 * ‖R r‖^2) (Ioi 0) := by
    have hScale := (integrableOn_Ioi_comp_mul_left_iff
      (fun ξ : ℝ => ξ^2 * ‖F ξ‖^2) 0 (by norm_num : (0 : ℝ) < 2)).2
      (by simpa only [mul_zero] using hF₂.integrableOn)
    refine (hScale.const_mul (2 : ℝ)).congr ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr => (hR r hr).symm)
  have hAmp := oddQuadrupoleLift_amplitude H j
    (weightedDipoleRadial_measurable c I (transform1_of_integrable_continuous hI).measurable 0) hRadial
  have hFourier (ξ : ℝ) : ξ^2 * ‖F ξ‖^2 =
      ‖transform1 (cutConeLine T (deriv u)) ξ‖^2 := by
    rw [cutConeLine_fourier_deriv hT hu huT, hu0]
    simp only [Complex.ofReal_zero, neg_zero, zero_div, zero_add, norm_mul, mul_pow,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  obtain ⟨h1,h2⟩ := cutConeLine_integrable T (hu.continuous_deriv (by decide))
  have hang : angular (oddQuadrupoleMode j) = 6 := by norm_num [angular, oddQuadrupoleMode]
  rw [hEq, (oddQuadrupoleLift_radial_norm H j hAmp).2,
    setIntegral_congr_fun measurableSet_Ioi hR, integral_const_mul,
    integral_comp_mul_left_Ioi (fun ξ => ξ^2 * ‖F ξ‖^2) 0 (by norm_num : 0 < (2 : ℝ)),
    mul_zero, smul_eq_mul, ← mul_assoc]
  norm_num only [mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  simp_rw [hFourier]
  rw [transform1_half_plancherel h1 h2, cutConeLine_sq_integral hT,
    oddQuadrupoleCutProfile_energy I hg hs, flatCone_modeEnergy, oddQuadrupole_transformedRow, hang]

/-- The first-energy equality on the frozen inverse column, including its
whole-ray tensor-transform contribution. -/
theorem oddQuadrupoleInverse_modeEnergy_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (B.test (oddQuadrupoleProfile j g)))^2 =
      flatCone_modeEnergy (transformShape (oddQuadrupoleProfile j g)) (oddQuadrupoleMode j) := by
  let U := toEnergy c (B.test (oddQuadrupoleProfile j g))
  let V := toEnergy c (oddQuadrupoleAmplitude c H I j g)
  have he : pairAmp U U = pairAmp V V := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [oddQuadrupoleAmplitude_inverse_eq B j hg hs] with k hk
    simp only [U, V, toEnergy, weightedAmp, hk]
  calc
    _ = normAmp V ^ 2 := by change normAmp U ^ 2 = _; rw [normAmp, normAmp, he]
    _ = _ := oddQuadrupoleAmplitude_modeEnergy_eq c H I j (hg.of_le (by simp)) hs

/-- The full complex Gram on the frozen odd quadrupole rows, in the
transformed physical profile and with its untruncated tensor tail. -/
theorem oddQuadrupoleInverse_gram {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i j : Fin 5)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ I.range) (hgs : tsupport g ⊆ I.range) :
    pairAmp (B.test (oddQuadrupoleProfile i f)) (B.test (oddQuadrupoleProfile j g)) =
      (if i = j then 1 else 0) * ((2 / (c.hbar : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 (tensorT f) ξ) * transform1 (tensorT g) ξ)) := by
  classical
  unfold Canonical.Null.FlatInverse.test
  rw [B.norm _ _ (smoothList_oddQuadrupoleProfile i hf hfs) (smoothList_oddQuadrupoleProfile j hg hgs),
    shearGram, tsum_eq_single (oddQuadrupoleMode i)]
  · by_cases he : i = j
    · subst j
      simp only [oddQuadrupole_transformedRow, ite_true, one_mul]
      simp only [mul_assoc]
      ring
    · have hne : oddQuadrupoleMode i ≠ oddQuadrupoleMode j := mt oddQuadrupoleMode_eq_iff.mp he
      simp [he, oddQuadrupole_transformedRow_zero j g hne, transform1_zero]
  · intro k hk
    simp [oddQuadrupole_transformedRow_zero i f hk, transform1_zero]

/-- The explicit amplitudes have the same full complex Gram. -/
theorem oddQuadrupoleAmplitude_gram {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i j : Fin 5)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ I.range) (hgs : tsupport g ⊆ I.range) :
    pairAmp (oddQuadrupoleAmplitude c H I i f) (oddQuadrupoleAmplitude c H I j g) =
      (if i = j then 1 else 0) * ((2 / (c.hbar : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 (tensorT f) ξ) * transform1 (tensorT g) ξ)) := by
  rw [← oddQuadrupoleInverse_gram B i j hf hg hfs hgs]
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [oddQuadrupoleAmplitude_inverse_eq B i hf hfs,
    oddQuadrupoleAmplitude_inverse_eq B j hg hgs] with k hkf hkg
  rw [hkf, hkg]

end QG.Scalar.Laboratory
