import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Cosmology.Model.Parity

/-! Translation of position and velocity and regularity of the weighted Fourier orbit. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal ContDiff ComplexConjugate

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Canonical.BH.RegularFlow

private theorem translate_cis_norm (t : ℝ) : ‖cis t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem amplitude_translate {y : Amp} (hy : Amplitude y) (x : Space3) :
    Amplitude (DS.translate x y) := by
  refine ⟨fun i => ?_, ?_⟩
  · have hc : Continuous (fun k : Space3 => cis (-⟪k,x⟫_ℝ)) := by unfold cis; fun_prop
    refine (hy.1 i).congr_norm (hc.aestronglyMeasurable.mul (hy.1 i).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun k => by
      simp only [DS.translate, Pi.smul_apply, smul_eq_mul, norm_mul, translate_cis_norm, one_mul]
  · filter_upwards [hy.2] with k hk
    exact QG.Boson.screen_smul _ hk

private theorem pairAmp_translate_self (x : Space3) (y : Amp) :
    pairAmp (DS.translate x y) (DS.translate x y) = pairAmp y y := by
  apply integral_congr_ae
  exact Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
    simp only [Complex.conj_mul', DS.translate, Pi.smul_apply, smul_eq_mul, norm_mul,
      translate_cis_norm, one_mul]

private theorem xWeight_translate (m : ℕ) (x : Space3) (y : Amp) :
    xWeight m (DS.translate x y) = DS.translate x (xWeight m y) := by
  funext k i
  simp only [xWeight, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul, mul_left_comm]

theorem X_translate {m : ℕ} {y : Amp} (hy : X m y) (x : Space3) :
    X m (DS.translate x y) := by
  change Amplitude (xWeight m (DS.translate x y))
  rw [xWeight_translate]
  exact amplitude_translate hy x

theorem smoothEnergy_translate {y : Amp} (hy : SmoothEnergy y) (x : Space3) :
    SmoothEnergy (DS.translate x y) :=
  fun m => X_translate (hy m) x

theorem xNorm_translate (m : ℕ) (x : Space3) (y : Amp) :
    xNorm m (DS.translate x y) = xNorm m y := by
  simp only [xNorm, xWeight_translate, normAmp, pairAmp_translate_self]

private theorem realMate_translate (x : Space3) (y : Amp) :
    realMate (DS.translate x y) = DS.translate x (realMate y) := by
  funext k i
  simp [realMate, DS.translate, Pi.smul_apply, smul_eq_mul, inner_neg_left, cis, ← Complex.exp_conj]

private theorem translate_apply_neg (x : Space3) (y : Amp) (k : Space3) (i : Component) :
    DS.translate (-x) y k i = cis ⟪k,x⟫_ℝ * y k i := by
  simp only [DS.translate, inner_neg_right, neg_neg, Pi.smul_apply, smul_eq_mul]

private theorem inverseReal_shift (g : Space3 → ℂ) (r x : Space3) :
    inverseReal (fun k => cis ⟪k,x⟫_ℝ * g k) r = inverseReal g (r + x) := by
  unfold inverseReal
  apply congrArg (fun z : ℂ => (2 * Real.pi) ^ (-3 / 2 : ℝ) * z.re)
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    simp only [inner_add_right, cis, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring

theorem position_translate_neg (y : Amp) (i : Component) (x r : Space3) :
    position (DS.translate (-x) y) i r = position y i (r + x) := by
  unfold position
  rw [realMate_translate, ← inverseReal_shift]
  congr 1
  funext k
  simp only [translate_apply_neg, ← mul_add, mul_div_assoc]

theorem velocity_translate_neg (y : Amp) (i : Component) (x r : Space3) :
    velocity (DS.translate (-x) y) i r = velocity y i (r + x) := by
  unfold velocity
  rw [realMate_translate, ← inverseReal_shift]
  congr 1
  funext k
  simp only [translate_apply_neg, ← mul_sub, div_eq_mul_inv]
  ring

private theorem coordinates_translate_eq {m : ℕ} {y : Amp} (hy : X m y) (x : Space3)
    (i : Component) :
    coordinates m (DS.translate (-x) y) i = fourierKernel (fun k => xWeight m y k i) x := by
  have hx := X_translate hy (-x)
  apply Lp.ext
  simp only [coordinates, dite_eq_left (hx.1 i)]
  refine ((hx.1 i).coeFn_toLp).trans ?_
  filter_upwards [fourierKernel_ae (hy.1 i) x] with k hk
  rw [hk, xWeight_translate, translate_apply_neg]

private theorem weighted_moment_memLp {y : Amp} (hy : SmoothEnergy y) (m j : ℕ) (i : Component) :
    MemLp (moment j (fun k => xWeight m y k i)) 2 volume := by
  have hbr (k : Space3) : ‖k‖ ≤ bracket k :=
    (Real.le_sqrt (norm_nonneg k) (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)
  have hbr₀ (k : Space3) : 0 ≤ bracket k := Real.sqrt_nonneg _
  refine ((hy (m + j)).1 i).mono
    ((measurable_norm.pow_const j).aestronglyMeasurable.smul ((hy m).1 i).aestronglyMeasurable)
    (Eventually.of_forall fun k => ?_)
  simp only [moment, xWeight, weightedAmp, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) _),
    Real.norm_of_nonneg (pow_nonneg (hbr₀ k) _), pow_add, norm_mul]
  calc
    _ ≤ bracket k ^ j * (bracket k ^ m * ‖y k i‖) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg k) (hbr k) j)
        (mul_nonneg (pow_nonneg (hbr₀ k) m) (norm_nonneg _))
    _ = _ := by ring

/-- Every weighted Fourier coordinate of the actual spatial translation orbit is smooth. -/
theorem contDiff_coordinates_translate_neg {y : Amp} (hy : SmoothEnergy y) (m n : ℕ) :
    ContDiff ℝ n (fun x : Space3 => coordinates m (DS.translate (-x) y)) := by
  apply contDiff_pi.mpr
  intro i
  have he : (fun x : Space3 => coordinates m (DS.translate (-x) y) i) =
      fourierKernel (fun k => xWeight m y k i) :=
    funext fun x => coordinates_translate_eq (hy m) x i
  rw [he]
  exact kernel_contDiff n (fun j _ => weighted_moment_memLp hy m j i)

end QG.Scalar.Geometry
