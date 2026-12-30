import QG.Scalar.Measurements.Area.Focusing.FlatConePairing
import QG.Scalar.Measurements.NullFaces.Flux.PatchProfile
import QG.Scalar.Measurements.Area.Focusing.AreaFocus

/-! The actual smooth species-restricted interval profiles form a real
symplectic space for the original flat inverse. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open private smoothList_sub from QG.Scalar.Measurements.NullFaces.Flux.PatchProfile
open private deriv_sq_integrable deriv_sq_summable from QG.Scalar.Measurements.Area.Focusing.AreaFocus

private theorem smoothList_const_smul {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (a : ℝ) : smoothList (a • Y) I.range := by
  obtain ⟨⟨K, hK, hKI, hKY⟩, hSmooth, hWeight⟩ := hY
  refine ⟨⟨K, hK, hKI, fun j => (tsupport_smul_subset_right (fun _ : ℝ => a) (Y j)).trans (hKY j)⟩,
    fun j n => (hSmooth j n).const_smul a, fun n m => ?_⟩
  have hDiff (j : ModeIndex) : iteratedDeriv n ((a • Y) j) = a • iteratedDeriv n (Y j) := by
    funext t
    exact iteratedDeriv_const_mul a (hSmooth j n).contDiffAt
  change (∑' j : ModeIndex, ∫⁻ t : ℝ,
    ENNReal.ofReal (((j.degree : ℝ) + 1) ^ m *
      (iteratedDeriv n ((a • Y) j) t) ^ 2)) < (⊤ : ℝ≥0∞)
  simp_rw [hDiff, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hFactor (j : ModeIndex) (t : ℝ) :
      ENNReal.ofReal (((j.degree : ℝ) + 1) ^ m * (a ^ 2 * iteratedDeriv n (Y j) t ^ 2)) =
        ENNReal.ofReal (a ^ 2) *
          ENNReal.ofReal (((j.degree : ℝ) + 1) ^ m * iteratedDeriv n (Y j) t ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg a)]
    ring_nf
  simp_rw [hFactor, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hWeight n m)

/-- The smooth tests in the frozen interval read, with the original species restriction. -/
def intervalProfiles (I : Band) (S : Set Species) : Submodule ℝ Profile where
  carrier := {Y | smoothList Y I.range ∧ chosen S Y}
  zero_mem' := ⟨⟨⟨∅, isCompact_empty, empty_subset _, by simp⟩,
    fun _ _ => contDiff_const, by simp⟩, fun _ _ => rfl⟩
  add_mem' {F G} hF hG := by
    change (smoothList F I.range ∧ chosen S F) at hF
    change (smoothList G I.range ∧ chosen S G) at hG
    refine ⟨?_, fun j hj => by simp [hF.2 j hj, hG.2 j hj]⟩
    simpa only [neg_one_smul, sub_neg_eq_add] using
      smoothList_sub hF.1 (smoothList_const_smul hG.1 (-1))
  smul_mem' a F hF := by
    change (smoothList F I.range ∧ chosen S F) at hF
    exact ⟨smoothList_const_smul hF.1 a, fun j hj => by simp [hF.2 j hj]⟩

private theorem radial_derivative_smooth {I : Band} {Y : Profile} (hY : smoothList Y I.range) :
    smoothList (fun j => deriv (Y j)) I.range := by
  obtain ⟨⟨K, hK, hKI, hKY⟩, hSmooth, hWeight⟩ := hY
  exact ⟨⟨K, hK, hKI, fun j => tsupport_deriv_subset.trans (hKY j)⟩,
    fun j n => (hSmooth j (n + 1)).deriv',
    fun n m => by simpa only [iteratedDeriv_succ'] using hWeight (n + 1) m⟩

private theorem faceSigma_derivative_pos {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (hne : Y ≠ 0) :
    0 < faceSigma I.B Y (fun j => deriv (Y j)) := by
  have hA : 0 < I.A := sub_pos.mpr I.inside.2
  have hAB : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  have hB := hA.trans hAB
  obtain ⟨K, _, hKI, hKY⟩ := hY.1
  have hZero (j : ModeIndex) {t : ℝ} (ht : t ∉ I.range) : Y j t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (hKI (hKY j h))
  let G (j : ModeIndex) := ∫ t in (0 : ℝ)..I.B, (deriv (Y j) t)^2
  have hPair (j : ModeIndex) :
      (∫ t in (0 : ℝ)..I.B,
        Y j t * deriv (deriv (Y j)) t - deriv (Y j) t * deriv (Y j) t) = -2 * G j := by
    have hY₁ := hY.2.1 j 1
    have hY₂ : ContDiff ℝ 1 (deriv (Y j)) := (hY.2.1 j 2).deriv'
    have hD₁ := hY₁.continuous_deriv (by norm_num)
    have hD₂ := hY₂.continuous_deriv (by norm_num)
    have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := Y j) (v := deriv (Y j)) (a := 0) (b := I.B)
      (fun t _ => (hY₁.differentiable (by norm_num) t).hasDerivAt)
      (fun t _ => (hY₂.differentiable (by norm_num) t).hasDerivAt)
      (hD₁.intervalIntegrable _ _) (hD₂.intervalIntegrable _ _)
    rw [hZero j (t := 0) (fun h => (not_lt_of_ge hA.le) h.1),
      hZero j (t := I.B) (fun h => (lt_irrefl I.B) h.2),
      zero_mul, zero_mul, sub_self, zero_sub] at hParts
    rw [intervalIntegral.integral_sub
      (f := fun t => Y j t * deriv (deriv (Y j)) t)
      (g := fun t => deriv (Y j) t * deriv (Y j) t)
      ((hY₁.continuous.mul hD₂).intervalIntegrable _ _) ((hD₁.mul hD₁).intervalIntegrable _ _)]
    simp only [G, pow_two]
    linarith
  have hG₀ (j : ModeIndex) : 0 ≤ G j :=
    intervalIntegral.integral_nonneg hB.le (fun _ _ => sq_nonneg _)
  have hGS : Summable G := Summable.of_nonneg_of_le hG₀
    (fun j => by
      dsimp only [G]
      rw [intervalIntegral.integral_of_le hB.le]
      exact setIntegral_le_integral (deriv_sq_integrable hY j)
        (Eventually.of_forall fun _ => sq_nonneg _))
    (deriv_sq_summable hY)
  obtain ⟨j, t, ht⟩ : ∃ j t, Y j t ≠ 0 := by
    by_contra! h
    exact hne (funext fun j => funext (h j))
  have htBand := hKI (hKY j (subset_tsupport _ ht))
  obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope (Y j)
    ((hA.trans htBand.1)) (hY.2.1 j 1).continuous.continuousOn
    ((hY.2.1 j 1).differentiable (by norm_num)).differentiableOn
  have hd : deriv (Y j) u ≠ 0 := by
    rw [hdu, hZero j (t := 0) (fun h => hA.not_gt h.1), sub_zero, sub_zero]
    exact div_ne_zero ht (hA.trans htBand.1).ne'
  have hp : 0 < G j := by
    apply intervalIntegral.integral_pos hB
      (((hY.2.1 j 1).continuous_deriv (by norm_num)).pow 2).continuousOn
      (fun _ _ => sq_nonneg _)
    exact ⟨u, ⟨hu.1.le, (hu.2.trans htBand.2).le⟩, sq_pos_of_ne_zero hd⟩
  unfold faceSigma
  simp only [hPair, tsum_mul_left]
  linarith [hGS.tsum_pos hG₀ j hp]

/-- Radial differentiation gives a smooth partner of the same species
with strictly positive pairing in the original physical amplitudes. -/
theorem intervalProfile_exists_pair_pos {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {H : Harmonics} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e H I) {Y : Profile} (hY : Y ∈ intervalProfiles I S)
    (hne : Y ≠ 0) :
    ∃ Z ∈ intervalProfiles I S, 0 < (pairAmp (B.test Y) (B.test Z)).im := by
  let Z : Profile := fun j => deriv (Y j)
  have hZS : chosen S Z := by
    intro j hj
    change deriv (Y j) = 0
    rw [hY.2 j hj]
    exact deriv_const' (0 : ℝ)
  have hZ := radial_derivative_smooth hY.1
  refine ⟨Z, ⟨hZ, hZS⟩, ?_⟩
  have hPair := flatCone_smoothList_pairing hY.1 hZ
  have hPos := faceSigma_derivative_pos hY.1 hne
  rw [QG.Canonical.Null.FlatInverse.test, QG.Canonical.Null.FlatInverse.test,
    B.norm _ _ hY.1 hZ, Complex.div_ofReal_im]
  exact div_pos (pos_of_mul_pos_right (hPair ▸ hPos) (by norm_num)) c.quantum

end QG.Scalar.Laboratory
