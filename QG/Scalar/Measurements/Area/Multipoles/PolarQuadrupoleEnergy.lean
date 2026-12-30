import QG.Scalar.Measurements.Area.Multipoles.PolarQuadrupoleInverse

/-! First energy, complex Gram, and exact smooth admission of the polar inverse. -/

noncomputable section
open Filter Matrix MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped ComplexConjugate ContDiff Matrix

namespace QG.Scalar.Laboratory

open private norm_momentumDirection from QG.Scalar.Measurements.Area.Multipoles.PolarQuadrupoleRotation
open private polarQuadrupoleDirection polarQuadrupoleLift polarQuadrupole_project
  polarQuadrupoleLift_amplitude_iff amplitude_congr_column polarQuadrupole_transformedRow
  polarQuadrupole_transformedRow_zero polarQuadrupoleMode_eq_iff from QG.Scalar.Measurements.Area.Multipoles.PolarQuadrupoleInverse
open private oddQuadrupoleDirection oddQuadrupoleLift from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleInverse
open private dipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction
open private weightedDipoleRadial from QG.Scalar.Measurements.Area.Multipoles.DipoleAdmission
open private weightedOddQuadrupoleRadial_eq from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleLiftEnergy
open private oddQuadrupole_transformedRow from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleModeEnergy
open private transform1_zero from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

private theorem weightedPolarQuadrupoleRadial_eq (c : Constants) (H : Harmonics) (I : Band)
    (j : Fin 5) (g : ℝ → ℝ) (m : ℕ) :
    xWeight m (toEnergy c (polarQuadrupoleAmplitude c H I j g)) =
      polarQuadrupoleLift H j (weightedDipoleRadial c I (transform1 (oddQuadrupoleLine I g)) m) := by
  funext k a
  rcases a with ⟨u,v⟩ | ⟨⟩
  · simp only [polarQuadrupoleAmplitude, polarQuadrupoleLift, xWeight, toEnergy, weightedAmp,
      Pi.smul_apply, Sum.elim_inl, weightedDipoleRadial, bracket, Complex.real_smul]
    ring
  · simp [polarQuadrupoleAmplitude, polarQuadrupoleLift, xWeight, toEnergy, weightedAmp]

private theorem polarQuadrupole_weight_iff (c : Constants) (H : Harmonics)
    (I : Band) (j : Fin 5) (g : ℝ → ℝ) (m : ℕ) :
    X m (toEnergy c (polarQuadrupoleAmplitude c H I j g)) ↔
      X m (toEnergy c (oddQuadrupoleAmplitude c H I j g)) := by
  unfold X
  rw [weightedPolarQuadrupoleRadial_eq, weightedOddQuadrupoleRadial_eq]
  exact polarQuadrupoleLift_amplitude_iff H j _

private theorem tensorColumn_self_pair (S : Mat3) (R : ℂ) :
    let v : Fibre := Sum.elim (fun ab : Axis × Axis => (S ab.1 ab.2 : ℂ) * R) (fun _ => 0)
    (∑ a : Component, conj (v a) * v a) = (dot3 S S : ℂ) * (conj R * R) := by
  intro v
  simp only [v, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    mul_zero, Finset.sum_const_zero, add_zero, map_mul, Complex.conj_ofReal,
    dot3, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem polarQuadrupoleLift_self_pair (H : Harmonics) (j : Fin 5) (R : ℝ → ℂ) :
    pairAmp (polarQuadrupoleLift H j R) (polarQuadrupoleLift H j R) =
      pairAmp (oddQuadrupoleLift H j R) (oddQuadrupoleLift H j R) := by
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [(volume : Measure Space3).ae_ne 0] with k hk
  let n := ‖k‖⁻¹ • k
  let S := tensorHarmonic H (polarQuadrupoleMode j) n
  let O := tensorHarmonic H (oddQuadrupoleMode j) n
  have hn : ‖n‖ = 1 := norm_momentumDirection hk
  have hO : dot3 O O = dot3 S S := by
    rw [show O = crossMatrix n * S from oddQuadrupole_tensorHarmonic_eq_rotate_polar H j n hn,
      dot3_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_assoc (crossMatrix n)ᵀ,
      crossMatrix_transpose_mul n hn, polarQuadrupole_project H j hn, dot3_eq_trace]
  have hP : (∑ a : Component, conj (polarQuadrupoleLift H j R k a) * polarQuadrupoleLift H j R k a) =
      (dot3 S S : ℂ) * (conj (R ‖k‖) * R ‖k‖) := tensorColumn_self_pair S _
  have hQ : (∑ a : Component, conj (oddQuadrupoleLift H j R k a) * oddQuadrupoleLift H j R k a) =
      (dot3 O O : ℂ) * (conj (R ‖k‖) * R ‖k‖) := tensorColumn_self_pair O _
  rw [hP, hQ, hO]

private theorem polarQuadrupole_toEnergy_pair (c : Constants) (H : Harmonics) (I : Band)
    (j : Fin 5) (g : ℝ → ℝ) :
    pairAmp (toEnergy c (polarQuadrupoleAmplitude c H I j g))
        (toEnergy c (polarQuadrupoleAmplitude c H I j g)) =
      pairAmp (toEnergy c (oddQuadrupoleAmplitude c H I j g))
        (toEnergy c (oddQuadrupoleAmplitude c H I j g)) := by
  have hPolar := weightedPolarQuadrupoleRadial_eq c H I j g 0
  have hOdd := weightedOddQuadrupoleRadial_eq c H I j g 0
  have hOne (y : Amp) : xWeight 0 y = y := by
    funext k
    change bracket k ^ (0 : ℕ) • y k = y k
    rw [pow_zero, one_smul]
  rw [hOne] at hPolar hOdd
  rw [hPolar, hOdd, polarQuadrupoleLift_self_pair]

/-- The squared first-energy norm equals the characteristic energy on the whole positive ray. -/
theorem polarQuadrupoleAmplitude_modeEnergy_eq (c : Constants) (H : Harmonics) (I : Band)
    (j : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (polarQuadrupoleAmplitude c H I j g))^2 =
      flatCone_modeEnergy (transformShape (polarQuadrupoleProfile j g)) (polarQuadrupoleMode j) := by
  calc
    _ = normAmp (toEnergy c (oddQuadrupoleAmplitude c H I j g))^2 := by
      rw [normAmp, normAmp, polarQuadrupole_toEnergy_pair]
    _ = _ := by
      rw [oddQuadrupoleAmplitude_modeEnergy_eq c H I j hg hs, flatCone_modeEnergy,
        flatCone_modeEnergy, oddQuadrupole_transformedRow, polarQuadrupole_transformedRow]
      rfl

private theorem polarQuadrupole_weightedInverse_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) (w : Space3 → ℝ) :
    weightedAmp (B.test (polarQuadrupoleProfile j g)) w =ᵐ[volume]
      weightedAmp (polarQuadrupoleAmplitude c H I j g) w :=
  (polarQuadrupoleAmplitude_inverse_eq B j hg hs).mono (fun k hk => by simp only [weightedAmp, hk])

/-- The explicit polar column has finite first energy. -/
theorem polarQuadrupoleAmplitude_finiteEnergy {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    Amplitude (toEnergy c (polarQuadrupoleAmplitude c H I j g)) :=
  amplitude_congr_column (polarQuadrupole_weightedInverse_eq B j hg hs _)
    (B.finite _ (smoothList_polarQuadrupoleProfile j hg hs)).2

/-- The first-energy equality on the frozen inverse column, including its
whole-ray tensor-transform contribution. -/
theorem polarQuadrupoleInverse_modeEnergy_eq {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    normAmp (toEnergy c (B.test (polarQuadrupoleProfile j g)))^2 =
      flatCone_modeEnergy (transformShape (polarQuadrupoleProfile j g)) (polarQuadrupoleMode j) := by
  let U := toEnergy c (B.test (polarQuadrupoleProfile j g))
  let V := toEnergy c (polarQuadrupoleAmplitude c H I j g)
  have he : pairAmp U U = pairAmp V V := by
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [polarQuadrupoleAmplitude_inverse_eq B j hg hs] with k hk
    simp only [U, V, toEnergy, weightedAmp, hk]
  calc
    _ = normAmp V ^ 2 := by change normAmp U ^ 2 = _; rw [normAmp, normAmp, he]
    _ = _ := polarQuadrupoleAmplitude_modeEnergy_eq c H I j (hg.of_le (by simp)) hs

/-- The full complex Gram on the frozen polar quadrupole rows, in the
transformed physical profile and with its untruncated tensor tail. -/
theorem polarQuadrupoleInverse_gram {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i j : Fin 5)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ I.range) (hgs : tsupport g ⊆ I.range) :
    pairAmp (B.test (polarQuadrupoleProfile i f)) (B.test (polarQuadrupoleProfile j g)) =
      (if i = j then 1 else 0) * ((2 / (c.hbar : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 (tensorT f) ξ) * transform1 (tensorT g) ξ)) := by
  classical
  unfold Canonical.Null.FlatInverse.test
  rw [B.norm _ _ (smoothList_polarQuadrupoleProfile i hf hfs) (smoothList_polarQuadrupoleProfile j hg hgs),
    shearGram, tsum_eq_single (polarQuadrupoleMode i)]
  · by_cases he : i = j
    · subst j
      simp only [polarQuadrupole_transformedRow, ite_true, one_mul]
      simp only [mul_assoc]
      ring
    · have hne : polarQuadrupoleMode i ≠ polarQuadrupoleMode j := mt polarQuadrupoleMode_eq_iff.mp he
      simp [he, polarQuadrupole_transformedRow_zero j g hne, transform1_zero]
  · intro k hk
    simp [polarQuadrupole_transformedRow_zero i f hk, transform1_zero]

/-- The explicit amplitudes have the same full complex Gram. -/
theorem polarQuadrupoleAmplitude_gram {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (i j : Fin 5)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfs : tsupport f ⊆ I.range) (hgs : tsupport g ⊆ I.range) :
    pairAmp (polarQuadrupoleAmplitude c H I i f) (polarQuadrupoleAmplitude c H I j g) =
      (if i = j then 1 else 0) * ((2 / (c.hbar : ℂ)) *
        ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) * (conj (transform1 (tensorT f) ξ) * transform1 (tensorT g) ξ)) := by
  rw [← polarQuadrupoleInverse_gram B i j hf hg hfs hgs]
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [polarQuadrupoleAmplitude_inverse_eq B i hf hfs,
    polarQuadrupoleAmplitude_inverse_eq B j hg hgs] with k hkf hkg
  rw [hkf, hkg]

/-- The explicit polar column has every energy weight precisely when its
inverse-cube moment at the geometric vertex vanishes. -/
theorem polarQuadrupoleAmplitude_smoothEnergy_iff_tipMoment_zero (c : Constants) (H : Harmonics)
    (I : Band) (j : Fin 5) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    SmoothEnergy (toEnergy c (polarQuadrupoleAmplitude c H I j g)) ↔
      (∫ r in 0..(2 * I.center), g r / r^3) = 0 := by
  change SmoothEnergy (toEnergy c (polarQuadrupoleAmplitude c H I j g)) ↔
    oddQuadrupoleTipMoment I g = 0
  constructor
  · intro h
    exact oddQuadrupole_tipMoment_zero_of_secondWeight c H I j hg hs
      ((polarQuadrupole_weight_iff c H I j g 2).1 (h 2))
  · intro h m
    exact (polarQuadrupole_weight_iff c H I j g m).2
      (oddQuadrupoleAmplitude_smoothEnergy_of_tipMoment_zero c H I j hg hs h m)

/-- The geometric admission condition on the frozen polar inverse is the
vanishing of the single inverse-cube moment. -/
theorem polarQuadrupoleInverse_admitted_iff_tipMoment_zero {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {H : Harmonics} {I : Band}
    (B : Canonical.Null.FlatInverse e H I) (j : Fin 5) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ I.range) :
    B.Admitted (polarQuadrupoleProfile j g) ↔ (∫ r in 0..(2 * I.center), g r / r^3) = 0 := by
  rw [← polarQuadrupoleAmplitude_smoothEnergy_iff_tipMoment_zero c H I j hg hs]
  have hEq (m : ℕ) :
      xWeight m (toEnergy c (B.test (polarQuadrupoleProfile j g))) =ᵐ[volume]
        xWeight m (toEnergy c (polarQuadrupoleAmplitude c H I j g)) :=
    (polarQuadrupoleAmplitude_inverse_eq B j hg hs).mono fun k hk =>
      by simp only [xWeight, toEnergy, weightedAmp, hk]
  exact ⟨fun h m => amplitude_congr_column (hEq m) (h.2 m),
    fun h => ⟨smoothList_polarQuadrupoleProfile j hg hs,
      fun m => amplitude_congr_column (hEq m).symm (h m)⟩⟩


end QG.Scalar.Laboratory
