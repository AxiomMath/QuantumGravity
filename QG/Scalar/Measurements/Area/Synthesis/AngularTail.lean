import QG.Scalar.Measurements.Area.Synthesis.Projection

/-! Rapid angular tails from the polynomially weighted trace Gram. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.Scalar.Laboratory QG.Scalar.Measurements.Area.Cone
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

open private angularCoordinates angularCoordinates_apply inverseScreen inverseScreen_coordinate
  from QG.Scalar.Measurements.Area.Synthesis.Projection
open private mode_norm_sq mode_sq_summable from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum
open private radialSq line_half_pairing smoothList_line_data summable_weighted_transform_sq
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private coefficientLp rep synth synth_pair from QG.Scalar.Measurements.Area.Traces.Modes

private theorem inverseScreen_weighted_summable (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (a : ℕ) :
    Summable (fun j : ModeIndex => ((j.degree : ℝ)+1)^a *
      ‖areaEnclosureScreenCoordinates (2*I.center) (inverseScreen c hY) j‖^2) := by
  let w (j : ModeIndex) := ((j.degree : ℝ)+1)^a
  let Z := transformShape Y
  let Q (j : ModeIndex) := modeFourierPair Z Z j
  have hW (j : ModeIndex) : 0 ≤ w j := by dsimp [w]; positivity
  obtain ⟨h0, h1⟩ := summable_weighted_transform_sq hY a
  have hMaj : Summable (fun j => w j * ((2/c.hbar) *
      ((radialSq (deriv (Z j)) + radialSq (Z j)) / 2))) := by
    convert ((h1.add h0).div_const 2).mul_left (2/c.hbar) using 1
    funext j
    change w j * ((2/c.hbar) * ((radialSq (deriv (Z j)) + radialSq (Z j)) / 2)) =
      (2/c.hbar) * ((w j * radialSq (deriv (Z j)) + w j * radialSq (Z j)) / 2)
    ring
  apply hMaj.of_nonneg_of_le (fun j => mul_nonneg (hW j) (sq_nonneg _))
  intro j
  apply mul_le_mul_of_nonneg_left _ (hW j)
  rw [inverseScreen_coordinate c hY]
  let u := coefficientLp c j (Z j)
  have hg := (markedModeInverse c I).gram hY hY j j
  change pairAmp (rep (synth (2*I.center) j u)) (rep (synth (2*I.center) j u)) =
    (if j = j then 2 * Q j / c.hbar else 0) at hg
  simp only [synth_pair, ite_true] at hg
  change ‖areaEnclosureScreenCoordinates (2*I.center) (synth (2*I.center) j u) j‖^2 ≤ _
  rw [synth, LinearIsometryEquiv.apply_symm_apply, lp.single_apply_self, norm_sq_eq_re_inner (𝕜 := ℂ),
    hg]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
  calc
    _ = 2 / c.hbar * ‖Q j‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((line_half_pairing (smoothList_line_data hY j).2 (smoothList_line_data hY j).2).2)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) c.quantum.le)

private theorem angularCoordinates_error_bound (u : AreaScreenCoordinates) (k : ℕ)
    (hWeight : Summable (fun j : ModeIndex => ((j.degree : ℝ)+1)^(2*k) * ‖u j‖^2))
    {T : ℝ} (hT : 0 < T) :
    ‖u - angularCoordinates T u‖ ≤
      Real.sqrt (∑' j : ModeIndex, ((j.degree : ℝ)+1)^(2*k) * ‖u j‖^2) * T ^ (-(k : ℤ)) := by
  let w (j : ModeIndex) := ((j.degree : ℝ)+1)^(2*k) * ‖u j‖^2
  have hw (j : ModeIndex) : 0 ≤ w j := by dsimp [w]; positivity
  have hs : 0 ≤ ∑' j, w j := tsum_nonneg hw
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mode_norm_sq, mul_pow, Real.sq_sqrt hs, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
  rw [Nat.mul_comm k 2, ← tsum_mul_right]
  apply (mode_sq_summable _).tsum_le_tsum _ (hWeight.mul_right _)
  intro j
  rw [lp.coeFn_sub, Pi.sub_apply, angularCoordinates_apply]
  by_cases hj : (j.degree : ℝ) ≤ T
  · rw [ite_eq_left hj, sub_self, norm_zero, zero_pow (by decide)]
    exact mul_nonneg (hw j) (inv_nonneg.mpr (pow_nonneg hT.le _))
  · rw [ite_eq_right hj, sub_zero, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos hT _)).mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le (by linarith [lt_of_not_ge hj]) _)
      (sq_nonneg _)

theorem markedAngularCut_rapid (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ T > 0,
      ‖inverseScreen c hY - angularScreenCut (2*I.center) T (inverseScreen c hY)‖ ≤
        C * T ^ (-(k : ℤ)) := by
  let F := areaEnclosureScreenCoordinates (2*I.center)
  let u := F (inverseScreen c hY)
  refine ⟨Real.sqrt (∑' j : ModeIndex, ((j.degree : ℝ)+1)^(2*k) * ‖u j‖^2),
    Real.sqrt_nonneg _, fun T hT => ?_⟩
  rw [← F.norm_map, map_sub]
  change ‖u - F (F.symm (angularCoordinates T u))‖ ≤ _
  rw [F.apply_symm_apply]
  exact angularCoordinates_error_bound u k (inverseScreen_weighted_summable c hY (2*k)) hT

end QG.Scalar.Measurements.Area.Synthesis
