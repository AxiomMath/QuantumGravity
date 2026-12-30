import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
import QG.Scalar.Geometry.CalibrationNative.NativePoissonTail
import QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorJets
import QG.Scalar.Fields.Returns.Closing.RareReturnChartTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Ordinary coherent columns on the original finite occupation cutoff. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Geometry.NativeCoherentAnalytic
open QG.Scalar.Geometry.NativeCountLaw QG.Scalar.Geometry.NativePoissonTail
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Synthesis

open private fockWeyl_eq from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private coherent_vacuum_distance from QG.Scalar.Fields.Returns.Closing.RareReturnChartTail
open private numberComplement from QG.Scalar.Geometry.CalibrationNative.NativeFractionSurvivorJets

variable {K : Hilbert} {h : ℝ}

def coherentCoefficient (f : Amp) : ℂ := Complex.exp (-pairAmp f f / 2)

def coherentTruncation (F : Fock K h) (T : ℝ) (f : Amp) : K.E :=
  coherentCoefficient f • ∑ n ∈ Finset.range (⌊T⌋₊ + 1), F.number.P {(n : ℝ)} (F.expVec f)

theorem coherentColumn_eq (F : Fock K h) {f : Amp} (hf : Amplitude f) :
    F.D f F.o = coherentCoefficient f • F.expVec f := by
  rw [Fock.o, F.ordinary f 0 hf zero_amplitude, show pairAmp f 0 = 0 by simp [pairAmp],
    sub_zero, add_zero]
  rfl

theorem coherentCoefficient_norm_le_one {f : Amp} (hf : Amplitude f) :
    ‖coherentCoefficient f‖ ≤ 1 := by
  rw [coherentCoefficient, pair_norm_sq hf, Complex.norm_exp, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  exact Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (normAmp f))) (by norm_num))

private theorem coherentColumn_lipschitz (F : Fock K h) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ‖F.D f F.o - F.D g F.o‖ ≤ (1 + normAmp g) * normAmp (f-g) := by
  let S := sectors F
  let d := f-g
  have hd : Amplitude d := amplitude_sub hf hg
  have h0 : F.o = S.vac := fock_expVec_eq F zero_amplitude
  rw [h0, fockWeyl_eq F hf, fockWeyl_eq F hg]
  change ‖S.displacement f S.vac - S.displacement g S.vac‖ ≤ (1+normAmp g) * normAmp d
  have hAdd : g + d = f := by dsimp [d]; abel
  let p := ordinaryPhase g d
  have hPhase : ‖p-1‖ ≤ normAmp g * normAmp d := by
    have he : -Complex.I * (pairAmp g d).im = Complex.I * (-((pairAmp g d).im : ℝ) : ℝ) := by
      simp only [Complex.ofReal_neg]
      ring
    have hp : ‖p-1‖ ≤ ‖(pairAmp g d).im‖ := by
      rw [show p = Complex.exp (-Complex.I * (pairAmp g d).im) from rfl, he]
      simpa only [norm_neg] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(pairAmp g d).im))
    exact (hp.trans (Complex.abs_im_le_norm _)).trans (pair_bound hg hd)
  have hProd : S.displacement g (S.displacement d S.vac) = p • S.displacement f S.vac := by
    rw [S.displacement_mul hg hd, hAdd]
  calc
    _ = ‖(1-p) • S.displacement f S.vac +
          (S.displacement g (S.displacement d S.vac) - S.displacement g S.vac)‖ := by
      rw [hProd, sub_smul, one_smul]
      abel_nf
    _ ≤ ‖1-p‖ * ‖S.displacement f S.vac‖ +
          ‖S.displacement g (S.displacement d S.vac) - S.displacement g S.vac‖ := by
      rw [← norm_smul]; exact norm_add_le _ _
    _ ≤ normAmp g * normAmp d + normAmp d := by
      rw [norm_sub_rev 1 p, (S.displacement f).norm_map, S.vac_norm, mul_one,
        ← map_sub, (S.displacement g).norm_map]
      exact add_le_add hPhase (coherent_vacuum_distance S hd)
    _ = _ := by dsimp [d]; ring

private theorem countCut_eq_sum (F : Fock K h) {T : ℝ} (hT : 0 ≤ T) (v : K.E) :
    F.number.P (Iic T) v = ∑ n ∈ Finset.range (⌊T⌋₊+1), F.number.P {(n : ℝ)} v := by
  classical
  let S := sectors F
  apply S.ext
  intro j
  have he (n : ℕ) := F.count {(n : ℝ)} (measurableSet_singleton _) j v
  filter_upwards [F.count (Iic T) measurableSet_Iic j v,
    Fields.wave_sum S (Finset.range (⌊T⌋₊+1)) (fun n => F.number.P {(n : ℝ)} v) j,
    ae_all_iff.mpr he] with k hCut hSum hEach
  change F.wave j (F.number.P (Iic T) v) k =
    S.wave j (∑ n ∈ Finset.range (⌊T⌋₊+1), F.number.P {(n : ℝ)} v) k
  rw [hCut, hSum]
  have hPoint (n : ℕ) : S.wave j (F.number.P {(n : ℝ)} v) k =
      if n = j then F.wave j v k else 0 := by
    change F.wave j (F.number.P {(n : ℝ)} v) k = _
    simpa only [mem_singleton_iff, Nat.cast_inj, eq_comm] using hEach n
  simp only [Finset.sum_apply, hPoint, Finset.sum_ite_eq', mem_Iic,
    Finset.mem_range_succ_iff, Nat.le_floor_iff hT]

theorem coherentTruncation_eq_numberCut (F : Fock K h)
    {T : ℝ} (hT : 0 ≤ T) {f : Amp} (hf : Amplitude f) :
    coherentTruncation F T f = F.number.P (Iic T) (F.D f F.o) := by
  rw [coherentTruncation, coherentColumn_eq F hf, map_smul, countCut_eq_sum F hT]

private theorem coherentTruncation_error (F : Fock K h) {T M : ℝ}
    (hT : 0 ≤ T) {f : Amp} (hf : Amplitude f) (hNorm : normAmp f ≤ M) :
    ‖F.D f F.o - coherentTruncation F T f‖ ≤ Real.exp (M^2 * (Real.exp 1 - 1)/2) *
      Real.exp (-(1/2 : ℝ)*T) := by
  rw [coherentTruncation_eq_numberCut F hT hf]
  have he : F.D f F.o - F.number.P (Iic T) (F.D f F.o) =
      F.number.P (Ioi T) (F.D f F.o) := by
    exact DFunLike.congr_fun (numberComplement F T) (F.D f F.o)
  rw [he]
  have hBound := poisson_upper_tail (countRate f) (t := 1) (a := T) zero_le_one
  have hExp : ‖F.number.P (Ioi T) (F.D f F.o)‖^2 ≤
      Real.exp (M^2 * (Real.exp 1 - 1) - T) := by
    rw [← F.number.mass _ _ measurableSet_Ioi, coherent_count_law F hf]
    refine hBound.trans (Real.exp_le_exp.mpr ?_)
    have hPow : (normAmp f)^2 ≤ M^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2
    have h := mul_le_mul_of_nonneg_right hPow
      (sub_nonneg.mpr (Real.one_le_exp zero_le_one))
    change (normAmp f)^2 * (Real.exp 1 - 1) - 1 * T ≤ M^2 * (Real.exp 1 - 1) - T
    linarith only [h]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hEq : (Real.exp (M ^ 2 * (Real.exp 1 - 1) / 2) * Real.exp (-(1 / 2) * T))^2 =
      Real.exp (M ^ 2 * (Real.exp 1 - 1) - T) := by
    rw [← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    ring
  exact hEq.symm ▸ hExp

/-- A one-particle approximation rapid at every power of the real cutoff
retains that rate after projecting the physical occupations through T. -/
theorem coherentTruncation_rapid (F : Fock K h) {f : Amp} (hf : Amplitude f)
    (fT : ℝ → Amp) (hfT : ∀ T, Amplitude (fT T)) {M : ℝ} (hM : 0 ≤ M)
    (hNorm : ∀ T ≥ 1, normAmp (fT T) ≤ M)
    (hApprox : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      normAmp (f-fT T) ≤ C * T ^ (-(k : ℤ))) :
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ‖F.D f F.o - coherentTruncation F T (fT T)‖ ≤ C * T ^ (-(k : ℤ)) := by
  intro k
  obtain ⟨A, hA, hRate⟩ := hApprox k
  let B := Real.exp (M^2 * (Real.exp 1 - 1) / 2)
  have hB : 0 < B := Real.exp_pos _
  refine ⟨(1+M)*A + B, by positivity, ?_⟩
  have hLim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ)
    (1/2 : ℝ) (by norm_num)
  filter_upwards [hRate, eventually_ge_atTop (1 : ℝ),
    (tendsto_order.1 hLim).2 (1 : ℝ) zero_lt_one] with T hT hOne hExp
  have hPos : 0 < T := zero_lt_one.trans_le hOne
  have hE : Real.exp (-(1/2 : ℝ)*T) ≤ T ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    apply (le_div_iff₀ (pow_pos hPos _)).mpr
    rw [mul_comm, ← Real.rpow_natCast]
    exact hExp.le
  have hCo := coherentColumn_lipschitz F hf (hfT T)
  have hOcc := coherentTruncation_error F hPos.le (hfT T) (hNorm T hOne)
  calc
    ‖F.D f F.o - coherentTruncation F T (fT T)‖ ≤
        ‖F.D f F.o - F.D (fT T) F.o‖ +
          ‖F.D (fT T) F.o - coherentTruncation F T (fT T)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1+M) * (A * T ^ (-(k : ℤ))) + B * T ^ (-(k : ℤ)) := by
      apply add_le_add
      · refine hCo.trans (mul_le_mul ?_ hT (Real.sqrt_nonneg _) (by positivity))
        exact add_le_add le_rfl (hNorm T hOne)
      · exact hOcc.trans (mul_le_mul_of_nonneg_left hE hB.le)
    _ = _ := by ring

end QG.Scalar.Measurements.Area.Synthesis
