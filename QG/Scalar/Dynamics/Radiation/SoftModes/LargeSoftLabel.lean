import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Geometry.Flow.ScaleCalculus
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
import QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate
import QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

/-! Uniform positive moments of the large soft label after normalizing by its effective size. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private bracket_one_le bracket_norm_le from QG.Scalar.Geometry.Flow.ScaleCalculus
open private response_normAmp_add from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private sqAmp_weight sqAmp_nonneg sqAmp_integrable
  from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private amp_density_integral from QG.Scalar.Fields.Returns.Closing.RareReturnSingleRate

private theorem softLabel_energy_ae (c : Constants) (y : Amp) :
    toEnergy c (toAmp c y) =ᵐ[volume] y := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) 0] with k hk
  have hr : Real.sqrt (c.hbar * ‖k‖) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))).ne'
  change Real.sqrt (c.hbar * ‖k‖) • ((Real.sqrt (c.hbar * ‖k‖))⁻¹ • y k) = y k
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

private theorem softLabel_weight_ae (c : Constants) (m : ℕ) (y : Amp) :
    weightAmp (softConcentrationWeight c m) (toAmp c y) =ᵐ[volume]
      weightedAmp y (fun k => (1 + ‖k‖)^m) := by
  filter_upwards [softLabel_energy_ae c y] with k hk
  change Real.sqrt (c.hbar * ‖k‖) • toAmp c y k = y k at hk
  change (((1 + ‖k‖)^m * Real.sqrt (c.hbar * ‖k‖) : ℝ) : ℂ) • toAmp c y k =
    ((1 + ‖k‖)^m : ℝ) • y k
  change (((1 + ‖k‖)^m * Real.sqrt (c.hbar * ‖k‖) : ℝ)) • toAmp c y k = _
  rw [← smul_smul, hk]

private theorem softLabel_radial_le (m : ℕ) (k : Space3) :
    (1 + ‖k‖)^m ≤ 2^m * bracket k^m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [bracket_one_le k, bracket_norm_le k]) m

private theorem softLabel_unscaled (c : Constants) {y : Amp} (hy : SmoothEnergy y) (m : ℕ) :
    Amplitude (weightAmp (softConcentrationWeight c m) (toAmp c y)) ∧
      normAmp (weightAmp (softConcentrationWeight c m) (toAmp c y)) ≤ 2^m * xNorm m y := by
  have h := Geometry.weighted_amplitude_of_X (hy m)
    (w := fun k => (1 + ‖k‖)^m) (by fun_prop) (B := 2^m) (fun k => by
      rw [abs_of_nonneg (by positivity)]
      exact softLabel_radial_le m k)
  have he := softLabel_weight_ae c m y
  exact ⟨(amplitude_congr he).mpr h.1, (normAmp_congr he).le.trans h.2⟩

private theorem softLabel_split (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (m p : ℕ) {R : ℝ} (hR : 0 < R) :
    normAmp (weightAmp (softConcentrationWeight c m) (toAmp c y)) ≤
      (1+R)^m * normAmp y + (2^m / R^p) * xNorm (m+p) y := by
  let w (k : Space3) : ℝ := (1 + ‖k‖)^m
  let B : Set Space3 := {k | ‖k‖ ≤ R}
  have hB : MeasurableSet B := measurableSet_le measurable_norm measurable_const
  have hw : Measurable w := by dsimp only [w]; fun_prop
  obtain ⟨hl, hlNorm⟩ := Geometry.weighted_amplitude_of_X (hy 0) (hw.indicator hB)
    (B := (1+R)^m) (fun k => by
      by_cases hk : k ∈ B
      · have hk' : ‖k‖ ≤ R := hk
        rw [indicator_of_mem hk, pow_zero, mul_one, abs_of_nonneg (by dsimp [w]; positivity)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) m
      · rw [indicator_of_notMem hk, abs_zero, pow_zero, mul_one]
        positivity)
  obtain ⟨hh, hhNorm⟩ := Geometry.weighted_amplitude_of_X (hy (m+p))
    (hw.indicator hB.compl) (B := 2^m / R^p) (fun k => by
      by_cases hk : k ∈ B
      · rw [indicator_of_notMem (show k ∉ Bᶜ from fun h => h hk), abs_zero]
        exact mul_nonneg (by positivity)
          (pow_nonneg (zero_le_one.trans (bracket_one_le _)) _)
      · have hk' : R ≤ ‖k‖ := le_of_lt (lt_of_not_ge hk)
        have hp := pow_le_pow_left₀ hR.le (hk'.trans (bracket_norm_le k)) p
        rw [indicator_of_mem (show k ∈ Bᶜ from hk),
          abs_of_nonneg (by dsimp [w]; positivity), pow_add]
        calc
          w k ≤ 2^m * bracket k^m := softLabel_radial_le m k
          _ = (2^m / R^p) * (bracket k^m * R^p) := by
            field_simp [ne_of_gt (pow_pos hR p)]
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hp (pow_nonneg (zero_le_one.trans (bracket_one_le _)) _))
            (by positivity))
  have hsplit : weightedAmp y w =
      weightedAmp y (B.indicator w) + weightedAmp y (Bᶜ.indicator w) := by
    funext k
    by_cases hk : k ∈ B <;> simp [weightedAmp, hk]
  rw [normAmp_congr (softLabel_weight_ae c m y), ← show weightedAmp y w = _ from rfl, hsplit]
  rw [Geometry.Dirichlet.xNorm_zero_eq_normAmp] at hlNorm
  exact (response_normAmp_add hl hh).trans (add_le_add hlNorm hhNorm)

private theorem softLabel_size (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    {L : ℝ} (hL : 0 ≤ L) :
    let g := L • toAmp c y
    1 + (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re = 1 + L^2 * normAmp y^2 := by
  intro g
  have hpair : pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g) =
      pairAmp (toEnergy c g) (toEnergy c g) := by
    apply integral_congr_ae
    filter_upwards with k
    apply Finset.sum_congr rfl
    intro i _
    simp only [weightAmp, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm _ _ _ (g k i), ← pow_two, ← Complex.ofReal_pow,
      Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _))]
    ring
  have he : toEnergy c g =ᵐ[volume] L • y := by
    filter_upwards [softLabel_energy_ae c y] with k hk
    change Real.sqrt (c.hbar * ‖k‖) • g k = L • y k
    rw [show g k = L • toAmp c y k from rfl, smul_comm]
    exact congrArg (L • ·) hk
  have hy₀ : Amplitude y := by
    have hz : xWeight 0 y = y := by funext k; simp [xWeight, weightedAmp]
    simpa only [X, hz] using hy 0
  have hnorm : normAmp (L • y) = L * normAmp y := by
    rw [amp_real_smul, normAmp_smul_eq hy₀, Complex.norm_real, Real.norm_of_nonneg hL]
  rw [hpair, realFrame_pair_congr he he, pair_norm_sq (line_valid hy₀ L),
    ← Complex.ofReal_pow, Complex.ofReal_re, hnorm, mul_pow]

/-- The coherent square center is controlled by one physical Fourier moment. -/
theorem softLabel_squareCenter (c : Constants) {y : Amp} (hy : X 1 y) :
    responseCoherentSquareCenter (toAmp c y) ≤ (xNorm 1 y)^2 / c.hbar := by
  rw [responseCoherentSquareCenter, xNorm, ← amp_density_integral hy, ← integral_div]
  apply integral_mono_of_nonneg
    (ae_of_all _ fun k => mul_nonneg (sq_nonneg _) (sqAmp_nonneg _ _))
    ((sqAmp_integrable hy).div_const _)
  filter_upwards [softLabel_energy_ae c y] with k hk
  change ‖k‖^2 * ScalarModel.sq (toAmp c y) k ≤ ScalarModel.sq (xWeight 1 y) k / c.hbar
  have hweight : xWeight 1 (toEnergy c (toAmp c y)) k = xWeight 1 y k :=
    congrArg (bracket k ^ (1 : ℕ) • ·) hk
  have hsquare : ScalarModel.sq (xWeight 1 y) k =
      ScalarModel.sq (xWeight 1 (toEnergy c (toAmp c y))) k := by
    simp only [ScalarModel.sq, hweight]
  rw [hsquare, sqAmp_weight, Nat.mul_one]
  rw [show bracket k ^ 2 * (c.hbar * ‖k‖) * ScalarModel.sq (toAmp c y) k / c.hbar =
      (bracket k ^ 2 * ‖k‖) * ScalarModel.sq (toAmp c y) k by field_simp [c.quantum.ne']]
  apply mul_le_mul_of_nonneg_right _ (sqAmp_nonneg _ _)
  rw [bracket, Real.sq_sqrt (by positivity)]
  calc
    ‖k‖^2 = ‖k‖ * ‖k‖ := pow_two _
    _ ≤ (1 + ‖k‖^2) * ‖k‖ := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (‖k‖ - 1)]) (norm_nonneg _)

private theorem softLabel_normalized (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (m p : ℕ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) :
    normAmp (weightAmp (softConcentrationWeight c m) (L • toAmp c y)) /
        Real.sqrt (1 + L^2 * normAmp y^2) ≤
      (1+R)^m + L * (2^m / R^p) * xNorm (m+p) y := by
  let D := Real.sqrt (1 + L^2 * normAmp y^2)
  have hD : 1 ≤ D := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
  have hD' : L * normAmp y ≤ D := Real.le_sqrt_of_sq_le (by rw [mul_pow]; linarith)
  have hw := (softLabel_unscaled c hy m).1
  rw [weightAmp_real_smul, amp_real_smul, normAmp_smul_eq hw, Complex.norm_real,
    Real.norm_of_nonneg hL]
  change L * normAmp _ / D ≤ _
  refine (div_le_iff₀ (zero_lt_one.trans_le hD)).mpr ?_
  calc
    _ ≤ L * ((1+R)^m * normAmp y + (2^m / R^p) * xNorm (m+p) y) :=
      mul_le_mul_of_nonneg_left (softLabel_split c hy m p hR) hL
    _ = (1+R)^m * (L * normAmp y) + L * (2^m / R^p) * xNorm (m+p) y := by ring
    _ ≤ (1+R)^m * D + (L * (2^m / R^p) * xNorm (m+p) y) * D :=
      add_le_add (mul_le_mul_of_nonneg_left hD' (by positivity))
        (le_mul_of_one_le_right (by unfold xNorm normAmp; positivity) hD)
    _ = _ := by ring

private theorem softLabel_eventual (c : Constants) (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m)
    (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 2^m * M m ≤ L^η ∧
      ∀ y : Amp, SmoothEnergy y → (∀ n, xNorm n y ≤ M n) →
        normAmp (weightAmp (softConcentrationWeight c m) (L • toAmp c y)) /
          Real.sqrt (1 + L^2 * normAmp y^2) ≤ L^η := by
  let ε := η / (2 * (m+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨p, hp⟩ := exists_nat_ge (1 / ε)
  have hp' : 1 ≤ ε * (p : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp hp
  have hm' : ε * (m : ℝ) ≤ η / 2 := calc
    _ ≤ ε * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ = η / 2 := by dsimp only [ε]; field_simp
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (2^m * M m),
    (tendsto_rpow_atTop (show 0 < η/2 by positivity)).eventually_ge_atTop (2^m + 2^m * M (m+p))]
    with L hL hC hD
  refine ⟨hL, hC, fun y hy hyM => ?_⟩
  let R := L^ε
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hR : 0 < R := Real.rpow_pos_of_pos hL₀ _
  have hR₁ : 1 ≤ R := Real.one_le_rpow hL hε.le
  have hRp : L ≤ R^p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hp'
  have hm : (1+R)^m ≤ 2^m * L^(η/2) := calc
    _ ≤ (2*R)^m := pow_le_pow_left₀ (by positivity) (by linarith) m
    _ = 2^m * L^(ε * (m : ℝ)) := by
      rw [mul_pow, Real.rpow_mul hL₀.le, Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hm') (by positivity)
  have hHigh : L * (2^m / R^p) * xNorm (m+p) y ≤ 2^m * M (m+p) := calc
    _ ≤ L * (2^m / R^p) * M (m+p) :=
      mul_le_mul_of_nonneg_left (hyM _) (by positivity)
    _ = (L/R^p) * (2^m * M (m+p)) := by ring
    _ ≤ 1 * (2^m * M (m+p)) :=
      mul_le_mul_of_nonneg_right ((div_le_one (pow_pos hR p)).mpr hRp) (by positivity [hM (m+p)])
    _ = _ := one_mul _
  calc
    _ ≤ _ := softLabel_normalized c hy m p hL₀.le hR
    _ ≤ 2^m * L^(η/2) + 2^m * M (m+p) := add_le_add hm hHigh
    _ ≤ (2^m + 2^m * M (m+p)) * L^(η/2) := by
      rw [add_mul]
      have hC₀ : 0 ≤ 2^m * M (m+p) := by positivity [hM (m+p)]
      have hL₁ : 1 ≤ L^(η/2) := Real.one_le_rpow hL (by positivity)
      exact add_le_add_right (le_mul_of_one_le_right hC₀ hL₁) _
    _ ≤ L^(η/2) * L^(η/2) := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hL₀.le _)
    _ = L^η := by rw [← Real.rpow_add hL₀]; congr 1; ring

/-- A single subpower envelope works for all energy amplitudes with the given Fourier bounds. -/
theorem softLabel_effectiveSize (c : Constants) (M : ℕ → ℝ) (hM : ∀ m, 0 ≤ M m) :
    ∃ A : ℕ → ℝ → ℝ, (∀ m L, 0 ≤ A m L) ∧ (∀ m, subpower atTop id (A m) 0) ∧
      ∀ (L : ℝ), 1 ≤ L → ∀ y : Amp, SmoothEnergy y → (∀ m, xNorm m y ≤ M m) →
        Amplitude (toAmp c y) →
        let f := toAmp c y
        let g := L • f
        let d := 1 + (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
        d = 1 + L^2 * normAmp y^2 ∧
          (∀ m, Amplitude (weightAmp (softConcentrationWeight c m) f) ∧
            Amplitude (weightAmp (softConcentrationWeight c m) g) ∧
            normAmp (weightAmp (softConcentrationWeight c m) f) ≤ A m L ∧
            normAmp (weightAmp (softConcentrationWeight c m) g) ≤ Real.sqrt d * A m L) ∧
          responseCoherentSquareCenter f ≤ (xNorm 1 y)^2 / c.hbar := by
  let F (m : ℕ) (y : Amp) := normAmp (weightAmp (softConcentrationWeight c m) (toAmp c y))
  let G (m : ℕ) (L : ℝ) (y : Amp) :=
    normAmp (weightAmp (softConcentrationWeight c m) (L • toAmp c y)) /
      Real.sqrt (1 + L^2 * normAmp y^2)
  let T (m : ℕ) (L : ℝ) : Set ℝ := insert 0 {a | ∃ y : Amp, SmoothEnergy y ∧
    (∀ n, xNorm n y ≤ M n) ∧ Amplitude (toAmp c y) ∧ a = max (F m y) (G m L y)}
  let A (m : ℕ) (L : ℝ) := if 1 ≤ L then sSup (T m L) else 0
  have hzero (m : ℕ) (L : ℝ) : 0 ∈ T m L := mem_insert _ _
  have hF (m : ℕ) {y : Amp} (hy : SmoothEnergy y) (hyM : ∀ n, xNorm n y ≤ M n) :
      F m y ≤ 2^m * M m :=
    (softLabel_unscaled c hy m).2.trans (mul_le_mul_of_nonneg_left (hyM _) (by positivity))
  have hT (m : ℕ) {L : ℝ} (hL : 1 ≤ L) : BddAbove (T m L) := by
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    refine ⟨L * (2^m * M m), fun a ha => ?_⟩
    rcases mem_insert_iff.mp ha with rfl | ⟨y, hy, hyM, _, rfl⟩
    · positivity [hM m]
    · apply max_le
      · exact (hF m hy hyM).trans (le_mul_of_one_le_left (by positivity [hM m]) hL)
      · have hroot : 1 ≤ Real.sqrt (1 + L^2 * normAmp y^2) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
        dsimp only [G]
        rw [weightAmp_real_smul, amp_real_smul, normAmp_smul_eq (softLabel_unscaled c hy m).1,
          Complex.norm_real, Real.norm_of_nonneg hL₀]
        apply (div_le_iff₀ (zero_lt_one.trans_le hroot)).mpr
        exact (mul_le_mul_of_nonneg_left (hF m hy hyM) hL₀).trans
          (le_mul_of_one_le_right (by positivity [hM m]) hroot)
  have hA (m : ℕ) (L : ℝ) : 0 ≤ A m L := by
    by_cases hL : 1 ≤ L
    · rw [show A m L = sSup (T m L) from ite_eq_left hL]
      exact le_csSup (hT m hL) (hzero m L)
    · simp [A, hL]
  refine ⟨A, hA, ?_, ?_⟩
  · intro m η hη
    filter_upwards [softLabel_eventual c M hM m hη] with L ⟨hL, hC, hD⟩
    rw [abs_of_nonneg (hA m L), zero_add, id_eq, show A m L = sSup (T m L) from ite_eq_left hL]
    refine csSup_le ⟨0, hzero m L⟩ (fun a ha => ?_)
    rcases mem_insert_iff.mp ha with rfl | ⟨y, hy, hyM, _, rfl⟩
    · positivity
    · exact max_le ((hF m hy hyM).trans hC) (hD y hy hyM)
  · intro L hL y hy hyM hf f g d
    have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hd : d = 1 + L^2 * normAmp y^2 := softLabel_size c hy hL₀
    refine ⟨hd, fun m => ?_, softLabel_squareCenter c (hy 1)⟩
    have hu := (softLabel_unscaled c hy m).1
    have hg : Amplitude (weightAmp (softConcentrationWeight c m) g) := by
      change Amplitude (weightAmp _ (L • f))
      rw [weightAmp_real_smul]
      exact line_valid hu L
    have hmax : max (F m y) (G m L y) ≤ A m L := by
      rw [show A m L = sSup (T m L) from ite_eq_left hL]
      exact le_csSup (hT m hL) (mem_insert_of_mem _ ⟨y, hy, hyM, hf, rfl⟩)
    refine ⟨hu, hg, (le_max_left _ _).trans hmax, ?_⟩
    rw [hd, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hmax : G m L y ≤ A m L)

end QG.Scalar.Dynamics.Radiation
