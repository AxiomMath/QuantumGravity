import QG.Scalar.Measurements.Area.Traces.AngularNormalization
import QG.Scalar.Measurements.Area.Traces.RadialAdjoint
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact differentiated scalar plane wave on the marked cone. -/

noncomputable section
open MeasureTheory Set Filter NormedSpace
open scoped Topology

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Barriers

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private raiseKernel raiseResolvent raiseWeight_integrable from
  QG.Scalar.Measurements.Area.Traces.RadialAdjoint

local instance scalarPhaseSolid : IsFiniteMeasure solid := by unfold solid; infer_instance

private def expTerm (z : ℂ) (m : ℕ) : ℂ := z^m / (m.factorial : ℂ)

private theorem hasSum_expTerm (z : ℂ) : HasSum (expTerm z) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact expSeries_div_hasSum_exp z

private theorem expTerm_scale (z b : ℂ) (m : ℕ) : expTerm (b*z) m = b^m * expTerm z m := by
  simp only [expTerm, mul_pow, mul_div_assoc]

private theorem expTerm_norm_summable (z : ℂ) : Summable fun m => ‖expTerm z m‖ := by
  simpa [expTerm, norm_div, norm_pow] using Real.summable_pow_div_factorial ‖z‖

private theorem weighted_expTerm_hasSum (z : ℂ) :
    HasSum (fun m : ℕ => ((m : ℂ)+1) * expTerm z m) ((1+z)*Complex.exp z) := by
  let f (m : ℕ) := (m : ℂ)*expTerm z m
  have hTail : HasSum (fun m : ℕ => f (m+1)) (z*Complex.exp z) := by
    refine ((hasSum_expTerm z).mul_left z).congr_fun fun m => ?_
    have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hS : (m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [f, expTerm, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp
  have hF : HasSum f (z*Complex.exp z) := by
    simpa [f] using (hasSum_nat_add_iff (f := f) 1).mp hTail
  rw [add_mul, one_mul]
  exact ((hasSum_expTerm z).add hF).congr_fun fun m => by
    change _ = expTerm z m + (m : ℂ)*expTerm z m
    ring

private theorem weighted_expTerm_norm_summable (z : ℂ) :
    Summable (fun m : ℕ => ((m : ℝ)+1) * ‖expTerm z m‖) := by
  have h := (weighted_expTerm_hasSum (‖z‖ : ℂ)).summable.norm
  refine h.congr fun m => ?_
  have hN : ‖((m : ℂ)+1)‖ = (m : ℝ)+1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  rw [norm_mul, hN, expTerm, expTerm, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]

private theorem degreeMultiplier_norm_le (l m : ℕ) : ‖degreeMultiplier l m‖ ≤ 1 := by
  induction l with
  | zero => simp [degreeMultiplier]
  | succ l ih =>
    have hpos : 0 < (m : ℝ)+(l : ℝ)+2 := by positivity
    have hm := Nat.cast_nonneg (α := ℝ) m
    have hl := Nat.cast_nonneg (α := ℝ) l
    have h : ‖((m : ℝ)-(l : ℝ))/((m : ℝ)+(l : ℝ)+2)‖ ≤ 1 := by
      rw [norm_div, Real.norm_of_nonneg hpos.le, div_le_one hpos, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    simpa only [degreeMultiplier, norm_mul, one_mul] using
      mul_le_mul h ih (norm_nonneg _) zero_le_one

private theorem raiseWeight_power_integral (k m : ℕ) (hk : 0 < k) :
    (∫ s, Real.exp (-s-s/(k : ℝ)) * Real.exp (-(s/(k : ℝ)))^m ∂positiveTime) =
      (k : ℝ)/((m : ℝ)+(k : ℝ)+1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let a : ℝ := -(((m : ℝ)+(k : ℝ)+1)/(k : ℝ))
  have ha : a < 0 := neg_lt_zero.mpr (by positivity)
  simp_rw [← Real.exp_nat_mul, ← Real.exp_add, show ∀ s : ℝ,
    -s-s/(k : ℝ)+(m : ℝ)*(-(s/(k : ℝ))) = a*s by
      intro s
      dsimp [a]
      field_simp
      ring]
  rw [positiveTime, integral_exp_mul_Ioi ha]
  simp [a, div_div_eq_mul_div]

private theorem raiseResolvent_expTerm (k m : ℕ) (hk : 0 < k) (a B : ℂ) (r : ℝ) :
    raiseResolvent k (fun t => B * expTerm (a*(t : ℂ)) m) r =
      (B * expTerm (a*(r : ℂ)) m) * ((k : ℝ)/((m : ℝ)+(k : ℝ)+1) : ℝ) := by
  unfold raiseResolvent
  have h (s : ℝ) : raiseKernel k (fun t => B * expTerm (a*(t : ℂ)) m) s r =
      (B * expTerm (a*(r : ℂ)) m) *
        ((Real.exp (-s-s/(k : ℝ)) * Real.exp (-(s/(k : ℝ)))^m : ℝ) : ℂ) := by
    rw [raiseKernel, Complex.ofReal_mul, mul_left_comm a, expTerm_scale, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [h, integral_const_mul]
  rw [integral_complex_ofReal, raiseWeight_power_integral k m hk]

private theorem raiseAll_exp_hasSum (l : ℕ) (a : ℂ) (r : ℝ) :
    HasSum (fun m : ℕ => (degreeMultiplier l m : ℂ) * expTerm (a*(r : ℂ)) m)
      (raiseAll l (fun t => Complex.exp (a*(t : ℂ))) r) := by
  induction l generalizing r with
  | zero => simpa [degreeMultiplier, raiseAll] using hasSum_expTerm (a*(r : ℂ))
  | succ l ih =>
    let k := l+1
    have hk : 0 < k := Nat.succ_pos l
    let G := raiseAll l (fun t : ℝ => Complex.exp (a*(t : ℂ)))
    let W (s : ℝ) := Real.exp (-s-s/(k : ℝ))
    let F (m : ℕ) (s : ℝ) :=
      raiseKernel k (fun t => (degreeMultiplier l m : ℂ)*expTerm (a*(t : ℂ)) m) s r
    let B (m : ℕ) := ‖expTerm (a*(r : ℂ)) m‖
    have hB : Summable B := expTerm_norm_summable _
    have hW : Integrable W positiveTime := raiseWeight_integrable k hk
    have hDom (m : ℕ) : ∀ᵐ s ∂positiveTime, ‖F m s‖ ≤ W s * B m := by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with s hs
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have hScale : Real.exp (-(s/(k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg hs.le hk'.le))
      have hM := degreeMultiplier_norm_le l m
      have hPow : Real.exp (-(s/(k : ℝ)))^m ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le hScale
      unfold F
      rw [raiseKernel, Complex.ofReal_mul, mul_left_comm a, expTerm_scale]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← mul_assoc]
      change (‖degreeMultiplier l m‖ * Real.exp (-(s/(k : ℝ)))^m) * B m ≤ B m
      simpa using mul_le_mul_of_nonneg_right (mul_le_mul hM hPow (by positivity) zero_le_one)
        (norm_nonneg (expTerm (a*(r : ℂ)) m))
    have hInt : HasSum (fun m => ∫ s, F m s ∂positiveTime) (raiseResolvent k G r) := by
      apply hasSum_integral_of_dominated_convergence (fun m s => W s * B m)
      · intro m
        exact (show Continuous (F m) by unfold F raiseKernel expTerm; fun_prop).aestronglyMeasurable
      · exact hDom
      · exact ae_of_all _ fun s => hB.mul_left (W s)
      · simpa only [← hB.tsum_mul_left] using hW.mul_const (∑' m, B m)
      · exact ae_of_all _ fun s => (ih (Real.exp (-(s/(k : ℝ))) * r)).mul_left (W s : ℂ)
    have hSub := (ih r).sub (hInt.mul_left (2 : ℂ))
    refine hSub.congr_fun fun m => ?_
    symm
    change (degreeMultiplier l m : ℂ) * expTerm (a*(r : ℂ)) m -
      2 * raiseResolvent k (fun t => (degreeMultiplier l m : ℂ)*expTerm (a*(t : ℂ)) m) r =
      (degreeMultiplier (l+1) m : ℂ) * expTerm (a*(r : ℂ)) m
    rw [raiseResolvent_expTerm k m hk, degreeMultiplier]
    have he : (1 : ℝ) - 2 * ((k : ℝ)/((m : ℝ)+(k : ℝ)+1)) =
        ((m : ℝ)-(l : ℝ))/((m : ℝ)+(l : ℝ)+2) := by
      dsimp [k]
      push_cast
      rw [show (m : ℝ)+((l : ℝ)+1)+1 = (m : ℝ)+(l : ℝ)+2 by ring]
      field_simp
      ring
    have heC := congrArg Complex.ofReal he
    push_cast at heC ⊢
    linear_combination ((degreeMultiplier l m : ℂ) * expTerm (a*(r : ℂ)) m) * heC

/-- Angular projection of the differentiated radial master for a scalar
plane wave, before multiplication by the constant time phase at the tip. -/
theorem scalarPhase_projection (e : Angle) (l : ℕ) (i : Fin (2*l+1)) (a : ℂ) (r : ℝ) :
    (∫ n : Angle, (modes.Y l i n.val : ℂ) *
      ((1+a*(r : ℂ)*(zonalCoordinate e.val n.val : ℂ)) *
        Complex.exp (a*(r : ℂ)*(zonalCoordinate e.val n.val : ℂ))) ∂solid) =
      ((4*Real.pi : ℝ) : ℂ) * (modes.Y l i e.val : ℂ) *
        raiseAll l (fun t => Complex.exp (a*(t : ℂ))) r := by
  let Y (n : Angle) := modes.Y l i n.val
  let v (n : Angle) := zonalCoordinate e.val n.val
  let z := a*(r : ℂ)
  let F (m : ℕ) (n : Angle) := (Y n : ℂ)*(((m : ℂ)+1)*expTerm (z*(v n : ℂ)) m)
  have hY : Continuous Y := (modes.smooth l i 2).continuous.comp continuous_subtype_val
  have hv : Continuous v := by unfold v zonalCoordinate; fun_prop
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace Y).exists_bound_of_continuous hY
  have hM₀ := (norm_nonneg _).trans (hM e)
  let B (m : ℕ) := M * (((m : ℝ)+1)*‖expTerm z m‖)
  have hB : Summable B := (weighted_expTerm_norm_summable z).mul_left M
  have hInt : HasSum (fun m => ∫ n, F m n ∂solid)
      (∫ n : Angle, (Y n : ℂ)*((1+z*(v n : ℂ))*Complex.exp (z*(v n : ℂ))) ∂solid) := by
    apply hasSum_integral_of_dominated_convergence (fun m _ => B m)
    · intro m
      exact (show Continuous (F m) by unfold F expTerm; fun_prop).aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun n => ?_
      have hV := zonalCoordinate_mem e n
      have hn : ‖expTerm (z*(v n : ℂ)) m‖ ≤ ‖expTerm z m‖ := by
        rw [mul_comm z, expTerm_scale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hV.1]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hV.1 hV.2)
      have hN : ‖(m : ℂ)+1‖ = (m : ℝ)+1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real]
        exact Real.norm_of_nonneg (by positivity)
      simp only [F, norm_mul, Complex.norm_real, hN]
      exact mul_le_mul (hM n) (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity) hM₀
    · exact ae_of_all _ fun _ => hB
    · exact integrable_const _
    · exact ae_of_all _ fun n => (weighted_expTerm_hasSum (z*(v n : ℂ))).mul_left (Y n : ℂ)
  let C : ℂ := ((4*Real.pi : ℝ) : ℂ) * (Y e : ℂ)
  have hRad := (raiseAll_exp_hasSum l a r).mul_left C
  apply hInt.unique
  refine hRad.congr_fun fun m => ?_
  have hPoint (n : Angle) : F m n =
      (((m : ℂ)+1)*expTerm z m) * ((Y n * v n^m : ℝ) : ℂ) := by
    unfold F
    rw [mul_comm z, expTerm_scale, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [hPoint, integral_const_mul]
  rw [integral_complex_ofReal]
  change ((m : ℂ)+1)*expTerm z m *
    (((∫ n : Angle, modes.Y l i n.val * zonalCoordinate e.val n.val^m ∂solid) : ℝ) : ℂ) = _
  rw [zonalMoment_modes]
  have h0 : (m : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  dsimp only [C]
  push_cast
  field_simp
  dsimp [Y, z]
  ring

end QG.Scalar.Measurements.Area.Cone
