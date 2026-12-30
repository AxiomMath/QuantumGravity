import QG.Geometry.Constraints.Hessian

/-! Flat vector `L⁴` estimates from the second-order spatial multipliers. -/

noncomputable section
open MeasureTheory SchwartzMap FourierTransform QG.ScalarModel QG.Geometry
open scoped ENNReal FourierTransform

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem multiDirection_L4 : ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι]
    (f : Test) (g : ι → Test) (i j : ι → Axis),
    (∀ ξ, 𝓕 (complexTest f) ξ = ∑ k, directionMultiplier (i k) ξ *
      (directionMultiplier (j k) ξ * 𝓕 (complexTest (g k)) ξ)) →
    (eLpNorm f 4 volume).toReal ≤ C * ∑ k, (eLpNorm (g k) 4 volume).toReal := by
  obtain ⟨C, hC, hav⟩ := average_hessian
  refine ⟨9 * C, by positivity, fun {ι} _ f g i j hSymbol => ?_⟩
  let φ := complexTest (testCube f)
  let G (k : ι) : SchwartzMap Space3 ℂ := 𝓕 (complexTest (g k))
  let h (k : ι) (ξ : Space3) := (𝓕⁻ φ) ξ * G k ξ
  let u (k : ι) (ξ : Space3) := directionMultiplier (i k) ξ * (directionMultiplier (j k) ξ * h k ξ)
  have hh (k : ι) : Integrable (h k) :=
    (G k).integrable.bdd_mul (𝓕⁻ φ).continuous.aestronglyMeasurable
      (.of_forall (𝓕⁻ φ).toBoundedContinuousFunction.norm_coe_le_norm)
  have hgInv (k : ι) : 𝓕⁻ (⇑(G k)) = ⇑(complexTest (g k)) := by
    unfold G
    rw [← fourierInv_coe, fourierInv_fourier_eq]
  have hu (k : ι) : Integrable (u k) := direction_integrable (direction_integrable (hh k) (j k)) (i k)
  have hB (k : ι) : ‖∫ ξ, u k ξ‖ ≤
      C * ((eLpNorm f 4 volume).toReal ^ 3 * (9 * (eLpNorm (g k) 4 volume).toReal)) := by
    apply hav (i k) (j k) _ (hh k) _ (by positivity)
    intro v w
    have hp := sign_pair_bound f (G k).integrable ((G k).memLp 2 volume) v w
    rwa [hgInv, complexTest_norm] at hp
  let F : SchwartzMap Space3 ℂ := 𝓕 (complexTest f)
  have hFInv : 𝓕⁻ (⇑F) = ⇑(complexTest f) := by
    unfold F
    rw [← fourierInv_coe, fourierInv_fourier_eq]
  have hpair : (∫ x, φ x * complexTest f x) = ∑ k, ∫ ξ, u k ξ := by
    rw [← hFInv, integral_fourierInv_pair F.integrable, ← integral_finsetSum _ (fun k _ => hu k)]
    apply integral_congr_ae
    exact .of_forall fun ξ => by
      change (𝓕⁻ φ) ξ * F ξ = _
      rw [show F ξ = 𝓕 (complexTest f) ξ by rfl, hSymbol, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [u, h, G]; ring
  have hPow (x : Space3) : φ x * complexTest f x = ((f x ^ 4 : ℝ) : ℂ) := by
    simp [φ, complexTest_apply, testCube_apply, pow_succ]
  have hb : ‖∫ x, φ x * complexTest f x‖ ≤
      (9 * C * (∑ k, (eLpNorm (g k) 4 volume).toReal)) * (eLpNorm f 4 volume).toReal ^ 3 := by
    rw [hpair]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hB k).trans_eq ?_)
    calc
      _ = ∑ k, (9 * C * (eLpNorm f 4 volume).toReal ^ 3) * (eLpNorm (g k) 4 volume).toReal :=
        Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [← Finset.mul_sum]; ring
  simp_rw [hPow, integral_complex_ofReal, ← quartic_integral, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (eLpNorm f 4 volume).toReal ^ 4)] at hb
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := eLpNorm f 4 volume)) with he | hl
  · rw [← he]
    positivity
  · apply le_of_mul_le_mul_right _ (pow_pos hl 3)
    rwa [← pow_succ']

private def testGradDiv (Y : Axis → Test) (i : Axis) : Test := ∑ k, testD i (testD k (Y k))

def testVectorLap (Y : Axis → Test) (i : Axis) : Test :=
  testLap (Y i) + (1 / 3 : ℝ) • testGradDiv Y i

theorem testVectorLap_apply (Y : Axis → Test) (i : Axis) :
    ⇑(testVectorLap Y i) = vectorLap (fun k => Y k) i := by
  funext x
  simp only [testVectorLap, testGradDiv, add_apply, smul_apply, smul_eq_mul,
    testLap_apply, sum_apply, testD_apply, vectorLap]
  congr 2
  exact (partialD_sum (f := fun k => partialD (Y k) k) Finset.univ
    (fun k _ => (partialD_smooth (m := 1) ((Y k).smooth'.of_le (by simp)) k).differentiable
      one_ne_zero x) i).symm

private theorem fourier_testGradDiv (Y : Axis → Test) (i : Axis) (ξ : Space3) :
    𝓕 (complexTest (testGradDiv Y i)) ξ = (2 * Real.pi * Complex.I) ^ 2 *
      (ξ i : ℂ) * ∑ k, (ξ k : ℂ) * 𝓕 (complexTest (Y k)) ξ := by
  change fourierTransformCLM ℂ (complexTest (testGradDiv Y i)) ξ = _
  simp only [testGradDiv, map_sum, sum_apply, fourierTransformCLM_apply,
    fourier_testD, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem fourier_testVectorLap (Y : Axis → Test) (i : Axis) (ξ : Space3) :
    𝓕 (complexTest (testVectorLap Y i)) ξ = (2 * Real.pi * Complex.I) ^ 2 *
      (((‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 (complexTest (Y i)) ξ +
        (1 / 3 : ℂ) * (ξ i : ℂ) * ∑ k, (ξ k : ℂ) * 𝓕 (complexTest (Y k)) ξ) := by
  change fourierTransformCLM ℝ (complexTest (testVectorLap Y i)) ξ = _
  simp only [testVectorLap, map_add, map_smul, add_apply, smul_apply,
    fourierTransformCLM_apply, fourier_testLap, fourier_testGradDiv, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem fourier_scaled_testGradDiv (Y : Axis → Test) (i : Axis) (ξ : Space3) :
    𝓕 (complexTest ((4 / 3 : ℝ) • testGradDiv Y i)) ξ =
      ∑ k, directionMultiplier i ξ * (directionMultiplier k ξ * 𝓕 (complexTest (testVectorLap Y k)) ξ) := by
  let a : ℂ := (2 * Real.pi * Complex.I) ^ 2
  let r : ℂ := ‖ξ‖
  let z (k : Axis) : ℂ := ξ k
  let G (k : Axis) := 𝓕 (complexTest (Y k)) ξ
  let W (k : Axis) := 𝓕 (complexTest (testVectorLap Y k)) ξ
  let D := ∑ k, z k * G k
  have hW (k : Axis) : W k = a * (r ^ 2 * G k + (1 / 3 : ℂ) * z k * D) := by
    simpa only [W, G, a, r, z, D, Complex.ofReal_pow] using fourier_testVectorLap Y k ξ
  have hSquares : ∑ k, z k ^ 2 = r ^ 2 := by
    simp only [z, r, ← Complex.ofReal_pow, ← Complex.ofReal_sum, EuclideanSpace.real_norm_sq_eq]
  have hDot : ∑ k, z k * W k = (4 / 3 : ℂ) * a * r ^ 2 * D := by
    calc
      _ = (a * r ^ 2) * (∑ k, z k * G k) + (a * (1 / 3 : ℂ) * D) * ∑ k, z k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hW]; ring
      _ = _ := by
        rw [hSquares]
        change (a * r ^ 2) * D + (a * (1 / 3 : ℂ) * D) * r ^ 2 = _
        ring
  change fourierTransformCLM ℝ (complexTest ((4 / 3 : ℝ) • testGradDiv Y i)) ξ = _
  simp only [map_smul, smul_apply, fourierTransformCLM_apply, fourier_testGradDiv,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_ofNat]
  change (4 / 3 : ℂ) * (a * z i * D) = ∑ k, directionMultiplier i ξ * (directionMultiplier k ξ * W k)
  by_cases hξ : ξ = 0
  · subst ξ
    simp [directionMultiplier, z]
  have hR : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
  calc
    _ = (z i / r ^ 2) * ((4 / 3 : ℂ) * a * r ^ 2 * D) := by field_simp
    _ = _ := by
      rw [← hDot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        simp only [directionMultiplier, Complex.ofReal_div]
        change (z i / r ^ 2) * (z k * W k) = (z i / r) * (z k / r * W k)
        field_simp

/-- The flat longitudinal vector operator controls each second spatial
derivative on Schwartz tests in the physical `L⁴` norm. -/
theorem vectorLap_test_hessian_L4 : ∃ C : ℝ, 0 < C ∧ ∀ (Y : Axis → Test) (k i j : Axis),
    lpNorm (testD i (testD j (Y k))) 4 volume ≤
      C * ∑ l, lpNorm (vectorLap (fun a => Y a) l) 4 volume := by
  obtain ⟨C, hC, hDirection⟩ := multiDirection_L4
  obtain ⟨K, hK, hLap⟩ := hessian_L4
  refine ⟨K * (1 + C / 4), by positivity, fun Y k i j => ?_⟩
  let W := testVectorLap Y
  let A := ∑ l, lpNorm (W l) 4 volume
  have hA : 0 ≤ A := Finset.sum_nonneg fun l _ => lpNorm_nonneg
  have hW : lpNorm (W k) 4 volume ≤ A :=
    Finset.single_le_sum (fun l _ => lpNorm_nonneg (f := W l) (p := 4) (μ := volume)) (Finset.mem_univ k)
  have hG : lpNorm (testGradDiv Y k) 4 volume ≤ (3 * C / 4) * A := by
    have h := hDirection ((4 / 3 : ℝ) • testGradDiv Y k) W (fun _ => k) id (fourier_scaled_testGradDiv Y k)
    simp only [toReal_eLpNorm] at h
    change lpNorm ((4 / 3 : ℝ) • ⇑(testGradDiv Y k)) 4 volume ≤ C * A at h
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)] at h
    linarith
  have hDelta : lpNorm (testLap (Y k)) 4 volume ≤ (1 + C / 4) * A := by
    have he : ⇑(testLap (Y k)) = ⇑(W k) - (1 / 3 : ℝ) • ⇑(testGradDiv Y k) := by
      funext x
      simp only [W, testVectorLap, add_apply, smul_apply, Pi.sub_apply, Pi.smul_apply]
      ring
    rw [he]
    refine (lpNorm_sub_le ((W k).memLp 4 volume) (by norm_num)).trans ?_
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    linarith
  simp_rw [← testVectorLap_apply]
  calc
    _ ≤ K * lpNorm (testLap (Y k)) 4 volume := by simpa only [toReal_eLpNorm] using hLap (Y k) i j
    _ ≤ K * ((1 + C / 4) * A) := mul_le_mul_of_nonneg_left hDelta hK.le
    _ = _ := mul_assoc _ _ _ |>.symm

end QG.Scalar.Geometry.AuxiliaryPrice
