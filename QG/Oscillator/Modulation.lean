import QG.Oscillator.Basis
import QG.Oscillator.Displace
import QG.Oscillator.Field
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Characteristic functions and their one-mode Hermite estimates. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace SchwartzMap Topology

namespace QG.Oscillator
open ScalarModel

variable {H : Hilbert} (U : H.E ≃ₗᵢ[ℂ] Osc 1)

private abbrev ψ (n : ℕ) : CorePoly 1 := unitPoly one_pos U (fun _ => n)

private abbrev Q : Module.End ℂ (CorePoly 1) := polyOp 1 (.inl 0)
private abbrev P : Module.End ℂ (CorePoly 1) := polyOp 1 (.inr 0)

private def modInner (t : ℝ) (p q : CorePoly 1) : ℂ :=
  ⟪core one_pos U p, U.symm (modulation (fun x : Coord 1 => t * x 0) (by fun_prop)
    (U (core one_pos U q)))⟫_ℂ

/-- The modulated Hermite coefficient with the k-th position power on the right. -/
def charTerm (n k : ℕ) (t : ℝ) : ℂ :=
  modInner U t (ψ U n) ((Q ^ k) (ψ U n))

private def direction (t : ℝ) : Coord 1 := EuclideanSpace.single 0 t

private theorem direction_inner (t : ℝ) (x : Coord 1) :
    ⟪direction t, x⟫_ℝ = t * x 0 := by
  rw [direction, EuclideanSpace.inner_single_left]
  rfl

private theorem direction_zero : direction 0 = 0 := by simp [direction]

private theorem modulation_eq_weyl (t : ℝ) (v : Osc 1) :
    modulation (fun x : Coord 1 => t * x 0) (by fun_prop) v =
      weylCoord 1 0 (direction t) v := by
  apply Lp.ext
  filter_upwards [modulation_apply (fun x : Coord 1 => t * x 0) (by fun_prop) v,
    weylCoord_apply 1 0 (direction t) v] with x h₁ h₂
  rw [h₁, h₂]
  simp [direction_inner]

private theorem modInner_coord (t : ℝ) (p q : CorePoly 1) :
    modInner U t p q = ⟪(schwartzRealize one_pos p).toLp 2 volume,
      (schwartzDisp 1 0 (direction t) (schwartzRealize one_pos q)).toLp 2 volume⟫_ℂ := by
  rw [modInner, ← U.inner_map_map, U.apply_symm_apply, core_coord, core_coord, modulation_eq_weyl,
    schwartzDisp_toLp]
  rfl

theorem charTerm_zero (n k : ℕ) :
    charTerm U n k 0 = ⟪core one_pos U (ψ U n), core one_pos U ((Q ^ k) (ψ U n))⟫_ℂ := by
  rw [charTerm, modInner, modulation_eq_weyl, direction_zero, weylCoord_zero]
  exact congrArg (fun v : H.E => ⟪core one_pos U (ψ U n), v⟫_ℂ) (U.symm_apply_apply _)

private def conjugatePair (f g : 𝓢(Coord 1, ℂ)) : 𝓢(Coord 1, ℂ) :=
  SchwartzMap.pairing ((ContinuousLinearMap.mul ℝ ℂ).comp
    Complex.conjCLE.toContinuousLinearMap) f g

private theorem conjugatePair_apply (f g : 𝓢(Coord 1, ℂ)) (x : Coord 1) :
    conjugatePair f g x = conj (f x) * g x := by
  rw [conjugatePair, SchwartzMap.pairing_apply_apply]
  rfl

private def integrand (p q : CorePoly 1) (t : ℝ) (x : Coord 1) : ℂ :=
  Complex.exp (Complex.I * (t * x 0 : ℝ)) *
    conjugatePair (schwartzRealize one_pos p) (schwartzRealize one_pos q) x

private theorem modInner_integral (t : ℝ) (p q : CorePoly 1) :
    modInner U t p q = ∫ x, integrand p q t x := by
  rw [modInner_coord, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(schwartzRealize one_pos p).coeFn_toLp 2 volume,
    (schwartzDisp 1 0 (direction t) (schwartzRealize one_pos q)).coeFn_toLp 2 volume]
    with x hp hq
  rw [hp, hq, schwartzDisp_apply, RCLike.inner_apply, integrand, conjugatePair_apply]
  simp only [smul_zero, sub_zero, div_one, direction_inner]
  ring

private theorem integrand_deriv (p q : CorePoly 1) (t : ℝ) (x : Coord 1) :
    HasDerivAt (fun u => integrand p q u x) (Complex.I * integrand p (Q q) t x) t := by
  have he := (((hasDerivAt_id' t).mul_const (x 0)).ofReal_comp.const_mul Complex.I).cexp
  convert he.mul_const (conjugatePair (schwartzRealize one_pos p)
    (schwartzRealize one_pos q) x) using 1
  · rfl
  · unfold integrand
    rw [schwartz_polyOp one_pos (.inl 0) q, conjugatePair_apply, conjugatePair_apply,
      schwartzCanonical_apply]
    simp only [canonical, one_mul]
    ring

private theorem norm_integrand (p q : CorePoly 1) (t : ℝ) (x : Coord 1) :
    ‖integrand p q t x‖ =
      ‖conjugatePair (schwartzRealize one_pos p) (schwartzRealize one_pos q) x‖ := by
  rw [integrand, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

private theorem continuous_integrand (p q : CorePoly 1) (t : ℝ) :
    Continuous (integrand p q t) := by
  unfold integrand
  exact (by fun_prop : Continuous (fun x : Coord 1 => Complex.exp (Complex.I * (t * x 0 : ℝ)))).mul
    (conjugatePair (schwartzRealize one_pos p) (schwartzRealize one_pos q)).continuous

private theorem modInner_deriv (p q : CorePoly 1) (t : ℝ) :
    HasDerivAt (fun u => modInner U u p q) (Complex.I * modInner U t p (Q q)) t := by
  simp only [modInner_integral U, ← integral_const_mul]
  let g := conjugatePair (schwartzRealize one_pos p) (schwartzRealize one_pos (Q q))
  have hF (u : ℝ) : AEStronglyMeasurable (integrand p q u) (volume : Measure (Coord 1)) :=
    (continuous_integrand p q u).aestronglyMeasurable
  have hi : Integrable (integrand p q t) volume :=
    ((conjugatePair (schwartzRealize one_pos p) (schwartzRealize one_pos q)).integrable (μ := volume)).norm.mono'
      (hF t) (Eventually.of_forall fun x => (norm_integrand p q t x).le)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (bound := fun x => ‖g x‖) (F' := fun u x => Complex.I * integrand p (Q q) u x)
      (univ_mem : Set.univ ∈ 𝓝 t) (Eventually.of_forall hF) hi
      (continuous_const.mul (continuous_integrand p (Q q) t)).aestronglyMeasurable
      (Eventually.of_forall fun x u _ => ?_) (g.integrable (μ := volume)).norm
      (Eventually.of_forall fun x u _ => integrand_deriv p q u x)).2
  simp [g, norm_integrand]

theorem charTerm_deriv (n k : ℕ) (t : ℝ) :
    HasDerivAt (charTerm U n k) (Complex.I * charTerm U n (k + 1) t) t := by
  change HasDerivAt (fun u => modInner U u (ψ U n) ((Q ^ k) (ψ U n)))
    (Complex.I * modInner U t (ψ U n) ((Q ^ (k + 1)) (ψ U n))) t
  rw [pow_succ', Module.End.mul_apply]
  exact modInner_deriv U (ψ U n) ((Q ^ k) (ψ U n)) t

private theorem modInner_norm_le (t : ℝ) (p q : CorePoly 1) :
    ‖modInner U t p q‖ ≤ ‖core one_pos U p‖ * ‖core one_pos U q‖ := by
  unfold modInner
  simpa only [LinearIsometryEquiv.norm_map] using
    norm_inner_le_norm (core one_pos U p)
      (U.symm (modulation (fun x : Coord 1 => t * x 0) (by fun_prop) (U (core one_pos U q))))

private theorem modInner_momentum (t : ℝ) (p q : CorePoly 1) :
    (t : ℂ) * modInner U t p q = modInner U t (P p) q - modInner U t p (P q) := by
  rw [modInner_coord U t (P p) q, schwartz_polyOp one_pos (.inr 0) p,
    schwartzCanonical_symmetric, schwartzCanonical_disp one_pos, schwartzDisp_add,
    ← schwartz_polyOp one_pos (.inr 0) q]
  have hd : offset (0 : Coord 1) (direction t) (.inr 0) = t := by
    simp [offset, direction]
  rw [hd, schwartzDisp_smul]
  simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add, map_smul]
  simp only [SchwartzMap.toLpCLM_apply, inner_add_right, inner_smul_right]
  rw [← modInner_coord, ← modInner_coord]
  ring

private theorem annihilate_ψ (n : ℕ) :
    annihilate 1 0 (ψ U n) = (Real.sqrt n : ℂ) • ψ U (n - 1) := by
  have he : (fun _ : Fin 1 => n) - step 0 = (fun _ : Fin 1 => n - 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  simpa only [he] using unitPoly_annihilate one_pos U (fun _ => n) 0

private theorem create_ψ (n : ℕ) :
    create 1 0 (ψ U n) = (Real.sqrt (n + 1) : ℂ) • ψ U (n + 1) := by
  have he : (fun _ : Fin 1 => n) + step 0 = (fun _ : Fin 1 => n + 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  simpa only [he] using unitPoly_create one_pos U (fun _ => n) 0

private theorem norm_scale_one_le : ‖(scale 1 : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (scale_pos one_pos).le, scale, Real.sqrt_le_iff]
  norm_num

private theorem norm_canonical_ψ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : CorePoly 1 →ₗ[ℂ] E) (v : Variable 1) (n : ℕ) :
    ‖L (polyOp 1 v (ψ U n))‖ ≤
      Real.sqrt (n + 1) * (‖L (ψ U (n - 1))‖ + ‖L (ψ U (n + 1))‖) := by
  have ha : ‖L (annihilate 1 0 (ψ U n))‖ ≤ Real.sqrt (n + 1) * ‖L (ψ U (n - 1))‖ := by
    rw [annihilate_ψ, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (norm_nonneg _)
  have hc : ‖L (create 1 0 (ψ U n))‖ = Real.sqrt (n + 1) * ‖L (ψ U (n + 1))‖ := by
    rw [create_ψ, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  cases v with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [q_ladders one_pos, map_smul, map_add, norm_smul, mul_add]
    exact (mul_le_of_le_one_left (norm_nonneg _) norm_scale_one_le).trans
      ((norm_add_le _ _).trans (add_le_add ha hc.le))
  | inr i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [p_ladders one_pos, map_smul, map_smul, map_sub, norm_smul, norm_smul,
      Complex.norm_I, one_mul, mul_add]
    exact (mul_le_of_le_one_left (norm_nonneg _) norm_scale_one_le).trans
      ((norm_sub_le _ _).trans (by rw [add_comm]; exact add_le_add ha hc.le))

private theorem norm_canonical_pow (v : Variable 1) (R k n : ℕ) (hn : n + k ≤ R) :
    ‖core one_pos U (((polyOp 1 v) ^ k) (ψ U n))‖ ≤
      (2 * Real.sqrt (R + 1)) ^ k := by
  induction k generalizing n with
  | zero => simp [unitPoly_norm]
  | succ k ih =>
    let L := (core one_pos U).comp ((polyOp 1 v) ^ k)
    rw [pow_succ, Module.End.mul_apply]
    change ‖L (polyOp 1 v (ψ U n))‖ ≤ _
    have hdown : ‖L (ψ U (n - 1))‖ ≤ (2 * Real.sqrt (R + 1)) ^ k :=
      ih (n - 1) (by omega)
    have hup : ‖L (ψ U (n + 1))‖ ≤ (2 * Real.sqrt (R + 1)) ^ k :=
      ih (n + 1) (by omega)
    have hroot : Real.sqrt (n + 1) ≤ Real.sqrt (R + 1) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right (show n ≤ R by omega) 1)
    refine (norm_canonical_ψ U L v n).trans ?_
    calc
      _ ≤ Real.sqrt (R + 1) * ((2 * Real.sqrt (R + 1)) ^ k + (2 * Real.sqrt (R + 1)) ^ k) :=
        mul_le_mul hroot (add_le_add hdown hup) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem charTerm_le (n k : ℕ) (t : ℝ) :
    ‖charTerm U n k t‖ ≤ (4 * Real.sqrt (n + k + 1)) ^ k := by
  have h := modInner_norm_le U t (ψ U n) ((Q ^ k) (ψ U n))
  rw [unitPoly_norm, one_mul] at h
  refine h.trans ((norm_canonical_pow U (.inl 0) (n + k) k n le_rfl).trans ?_)
  push_cast
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) _

private theorem modInner_pow_shift (n : ℕ) (t : ℝ) (R : ℕ) (k a b : ℕ)
    (hR : n + a + b + k ≤ R) :
    |t| ^ k * ‖modInner U t ((P ^ a) (ψ U n)) ((P ^ b) (ψ U n))‖ ≤
      (2 : ℝ) ^ k * (2 * Real.sqrt (R + 1)) ^ (a + b + k) := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_zero, pow_add]
    exact (modInner_norm_le U t _ _).trans
      (mul_le_mul (norm_canonical_pow U (.inr 0) R a n (by omega))
        (norm_canonical_pow U (.inr 0) R b n (by omega)) (norm_nonneg _) (by positivity))
  | succ k ih =>
    have ha := ih (a + 1) b (by omega)
    have hb := ih a (b + 1) (by omega)
    rw [pow_succ', Module.End.mul_apply, show a + 1 + b + k = a + b + (k + 1) by omega] at ha
    rw [show a + (b + 1) + k = a + b + (k + 1) by omega] at hb
    rw [pow_succ' P b, Module.End.mul_apply] at hb
    have shifted := modInner_momentum U t ((P ^ a) (ψ U n)) ((P ^ b) (ψ U n))
    have hn := congrArg norm shifted
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
    rw [pow_succ, mul_assoc, hn]
    calc
      _ ≤ |t| ^ k * (‖modInner U t (P ((P ^ a) (ψ U n))) ((P ^ b) (ψ U n))‖ +
          ‖modInner U t ((P ^ a) (ψ U n)) (P ((P ^ b) (ψ U n)))‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ _ := by
        rw [mul_add]
        refine (add_le_add ha hb).trans_eq ?_
        rw [pow_succ (2 : ℝ) k]
        ring

theorem charTerm_shift (n k : ℕ) (t : ℝ) :
    |t| ^ k * ‖charTerm U n 0 t‖ ≤ (4 * Real.sqrt (n + k + 1)) ^ k := by
  have h := modInner_pow_shift U n t (n + k) k 0 0 (by omega)
  simpa only [pow_zero, Module.End.one_apply, Nat.zero_add, charTerm,
    ← mul_pow, Nat.cast_add, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h

end QG.Oscillator
