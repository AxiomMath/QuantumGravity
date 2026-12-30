import QG.Scalar.Fields.Newton.Angular.HighDirectionalComposition
import QG.Scalar.Fields.Newton.Angular.HighDirectionalLinear
import QG.Scalar.Fields.Newton.Angular.HighDirectionalProduct
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasurements
import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningProfiles
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Polynomial height prices for the ordered length, defect and slack factors. -/

noncomputable section

open Filter Set
open scoped ContDiff Polynomial Topology

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private orderedVector from QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
open private smoothTransition_deriv_bound smoothTransition_affine_deriv
  from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningProfiles

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private abbrev E := ↥freeSpace

private theorem scalarJets {k m : ℕ} {p : ℝ → ℝ} {x D : ℝ}
    (hp : ContDiff ℝ ∞ p) (h : ∀ i ≤ k + m, |iteratedDeriv i p x| ≤ D) :
    NewtonJets k x (iteratedDeriv m p) D := by
  have hSmooth : ContDiff ℝ ∞ (iteratedDeriv m p) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv m hp
  refine ⟨hSmooth, fun i hi => ?_⟩
  have hShift : iteratedDeriv i (iteratedDeriv m p) = iteratedDeriv (i + m) p := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hShift, Real.norm_eq_abs]
  exact h _ (Nat.add_le_add_right hi m)

private theorem transitionBound (s : ℕ) :
    ∃ D > (0 : ℝ), ∀ i ≤ s, ∀ x, |iteratedDeriv i Real.smoothTransition x| ≤ D := by
  choose K hK h using smoothTransition_deriv_bound
  let D := 1 + ∑ i ∈ Finset.range (s + 1), K i
  have hSum : 0 ≤ ∑ i ∈ Finset.range (s + 1), K i := Finset.sum_nonneg (fun i _ => hK i)
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro i hi x
  exact (h i x).trans
    ((Finset.single_le_sum (fun j _ => hK j) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one))

private def compositionCoefficient (k : ℕ) (B D : ℝ) : ℝ :=
  let A := max 1 B
  let U := (k.factorial : ℝ) * D * A ^ k
  U + (2 : ℝ)^k * U * A + (2 : ℝ)^k * U * ((2 : ℝ)^k * A * A)

private theorem compositionCoefficient_pos (k : ℕ) (B : ℝ) {D : ℝ} (hD : 0 < D) :
    0 < compositionCoefficient k B D := by
  have hA : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  have hFac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  dsimp [compositionCoefficient]
  positivity

private theorem comp_height {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k n m : ℕ} {u : P} {T : P →L[ℝ] E} {d B D h : ℝ} {f : E → ℝ} {p : ℝ → ℝ}
    (hh : 1 ≤ h) (hf : HighDirectionalJets k u T d f (B * h^n))
    (hp : ContDiff ℝ ∞ p)
    (hOuter : ∀ i ≤ k + 2, |iteratedDeriv i p (f (T u))| ≤ D * h^m) :
    HighDirectionalJets k u T d (p ∘ f)
      (compositionCoefficient k B D * h^(m + n*k + 2*n)) := by
  let A := max 1 B
  let U := (k.factorial : ℝ) * D * A^k
  let V := h^(m + n*k)
  let W := h^n
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hA : 1 ≤ A := le_max_left _ _
  have hW : 1 ≤ W := one_le_pow₀ hh
  have hV : 0 ≤ V := pow_nonneg hh₀.le _
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hOuter 0 (Nat.zero_le _))) (pow_pos hh₀ _)
  have hU : 0 ≤ U := by dsimp [U]; positivity [zero_le_one.trans hA]
  have hf' : HighDirectionalJets k u T d f (A * W) :=
    hf.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh₀.le _))
  have hMax : max 1 (A * W) = A * W :=
    max_eq_right (one_le_mul_of_one_le_of_one_le hA hW)
  have hComp {r : ℕ} (hr : r ≤ 2) :
      NewtonJets k u (iteratedDeriv r p ∘ f ∘ T) (U * V) := by
    have hp' := scalarJets (k := k) (m := r) hp
      (fun i hi => hOuter i (hi.trans (Nat.add_le_add_left hr k)))
    convert NewtonJets.comp (x := u) (f := f ∘ T) hp' hf'.value using 1
    rw [hMax]
    dsimp only [U, V, W]
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  have h₀ : NewtonJets k u (p ∘ f ∘ T) (U * V) := by
    simpa only [iteratedDeriv_zero] using hComp (r := 0) (by omega)
  have h₁ : NewtonJets k u (deriv p ∘ f ∘ T) (U * V) := by
    simpa only [iteratedDeriv_one] using hComp (r := 1) (by omega)
  have h₂ : NewtonJets k u (deriv (deriv p) ∘ f ∘ T) (U * V) := by
    rw [← iteratedDeriv_one (f := p), ← iteratedDeriv_succ]
    exact hComp (r := 2) le_rfl
  have hPrice : h^(m + n*k + 2*n) = V * (W * W) := by
    rw [pow_add, mul_comm 2 n, pow_mul, pow_two]
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hWW : W ≤ W * W := le_mul_of_one_le_right hW₀ hW
  have hWide : 0 ≤ V * (W * W) := by positivity
  rw [hPrice]
  apply (hf'.comp hp h₀ h₁ h₂).mono
  apply max_le
  · calc
      U * V ≤ U * (V * (W * W)) := by
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right hV (hW.trans hWW)) hU
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by
          change U ≤ U + (2 : ℝ)^k * U * A + (2 : ℝ)^k * U * ((2 : ℝ)^k * A * A)
          exact (le_add_of_nonneg_right (by positivity [zero_le_one.trans hA])).trans
            (le_add_of_nonneg_right (by positivity [zero_le_one.trans hA]))) hWide
  · calc
      _ = ((2 : ℝ)^k * U * A) * (V * W) +
          ((2 : ℝ)^k * U * ((2 : ℝ)^k * A * A)) * (V * (W * W)) := by ring
      _ ≤ ((2 : ℝ)^k * U * A) * (V * (W * W)) +
          ((2 : ℝ)^k * U * ((2 : ℝ)^k * A * A)) * (V * (W * W)) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hWW hV) (by positivity [zero_le_one.trans hA])) le_rfl
      _ ≤ _ := by
        change _ ≤ (U + (2 : ℝ)^k * U * A + (2 : ℝ)^k * U * ((2 : ℝ)^k * A * A)) * _
        rw [add_mul, add_mul]
        exact add_le_add (le_add_of_nonneg_left (mul_nonneg hU hWide)) le_rfl

private theorem directional_const {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {u : P} {T : P →L[ℝ] E} {d : ℝ} (c : ℝ) :
    HighDirectionalJets k u T d (fun _ => c) |c| := by
  have hConst (b : ℝ) : NewtonJets k u (fun _ => b) |b| := by
    refine ⟨contDiff_const, fun i _ => ?_⟩
    cases i with
    | zero => simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    | succ i => simp [iteratedFDeriv_succ_const]
  refine ⟨contDiff_const, hConst c, ?_, ?_⟩
  · intro v _
    simpa only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, zero_apply, abs_zero] using
      (hConst 0).mono (show |(0 : ℝ)| ≤ |c| by simp)
  · intro v w _ _
    simpa only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, zero_apply, abs_zero] using
      (hConst 0).mono (show |(0 : ℝ)| ≤ |c| by simp)

private def HeightJets (k : ℕ) (B : ℝ) (F : ℝ → (Fin 5 → ℝ) → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ,
    ∀ {h : ℝ}, 1 ≤ h → ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P} {T : P →L[ℝ] E} {d : ℝ} {f : Fin 5 → E → ℝ},
    (∀ i, HighDirectionalJets k u T d (f i) B) →
    HighDirectionalJets k u T d (fun y => F h (fun i => f i y)) (C * h^N)

namespace HeightJets

variable {k : ℕ} {B : ℝ} {F G : ℝ → (Fin 5 → ℝ) → ℝ}

private theorem coord (i : Fin 5) : HeightJets k B (fun _ v => v i) := by
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), 0, ?_⟩
  intro h _ P _ _ u T d f hf
  simpa only [pow_zero, mul_one] using (hf i).mono (le_max_right 1 B)

private theorem const {c : ℝ → ℝ} {C : ℝ} {N : ℕ}
    (hC : 0 < C) (hc : ∀ h ≥ 1, |c h| ≤ C * h^N) :
    HeightJets k B (fun h _ => c h) := by
  refine ⟨C, hC, N, ?_⟩
  intro h hh P _ _ u T d f _
  exact (directional_const (c h)).mono (hc h hh)

private theorem fixed (c : ℝ) : HeightJets k B (fun _ _ => c) :=
  const (C := 1 + |c|) (N := 0) (by positivity) (fun h _ => by simp)

private theorem add_price {C D h : ℝ} {n m : ℕ} (hC : 0 < C) (hD : 0 < D)
    (hh : 1 ≤ h) : C * h^n + D * h^m ≤ (C + D) * h^(max n m) := by
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (le_max_left _ _)) hC.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (le_max_right _ _)) hD.le)

private theorem add (hF : HeightJets k B F) (hG : HeightJets k B G) :
    HeightJets k B (fun h v => F h v + G h v) := by
  obtain ⟨C, hC, n, hF⟩ := hF
  obtain ⟨D, hD, m, hG⟩ := hG
  refine ⟨C + D, add_pos hC hD, max n m, ?_⟩
  intro h hh P _ _ u T d f hf
  exact ((hF hh hf).add (hG hh hf)).mono (add_price hC hD hh)

private theorem sub (hF : HeightJets k B F) (hG : HeightJets k B G) :
    HeightJets k B (fun h v => F h v - G h v) := by
  obtain ⟨C, hC, n, hF⟩ := hF
  obtain ⟨D, hD, m, hG⟩ := hG
  refine ⟨C + D, add_pos hC hD, max n m, ?_⟩
  intro h hh P _ _ u T d f hf
  exact ((hF hh hf).sub (hG hh hf)).mono (add_price hC hD hh)

private theorem mul (hF : HeightJets k B F) (hG : HeightJets k B G) :
    HeightJets k B (fun h v => F h v * G h v) := by
  obtain ⟨C, hC, n, hF⟩ := hF
  obtain ⟨D, hD, m, hG⟩ := hG
  refine ⟨4 * (2 : ℝ)^k * C * D, by positivity, n + m, ?_⟩
  intro h hh P _ _ u T d f hf
  rw [pow_add]
  exact ((hF hh hf).mul (hG hh hf)).mono (by ring_nf; exact le_rfl)

private theorem sq (hF : HeightJets k B F) :
    HeightJets k B (fun h v => F h v ^ 2) := by
  simpa only [pow_two] using hF.mul hF

private theorem comp {p : ℝ → ℝ} {D : ℝ} {m : ℕ} (hF : HeightJets k B F)
    (hp : ContDiff ℝ ∞ p) (hD : 0 < D)
    (hBound : ∀ h ≥ 1, ∀ v, ∀ i ≤ k + 2, |iteratedDeriv i p (F h v)| ≤ D * h^m) :
    HeightJets k B (fun h v => p (F h v)) := by
  obtain ⟨C, hC, n, hF⟩ := hF
  refine ⟨compositionCoefficient k C D, compositionCoefficient_pos k C hD, m+n*k+2*n, ?_⟩
  intro h hh P _ _ u T d f hf
  exact comp_height hh (hF hh hf) hp (hBound h hh (fun i => f i (T u)))

private theorem transition (hF : HeightJets k B F) :
    HeightJets k B (fun h v => Real.smoothTransition (F h v)) := by
  obtain ⟨D, hD, h⟩ := transitionBound (k + 2)
  exact hF.comp (m := 0) Real.smoothTransition.contDiff hD
    (fun s _ v i hi => by simpa only [pow_zero, mul_one] using h i hi (F s v))

end HeightJets

/-- Smoothly extend the inverse square root below the normalized floor. -/
private def inverseRootExtension (x : ℝ) : ℝ :=
  (1 + Real.smoothTransition (4*x - 1) * (x - 1)) ^ (-(1/2) : ℝ)

private theorem inverseRootExtension_smooth : ContDiff ℝ ∞ inverseRootExtension := by
  let g (x : ℝ) := 1 + Real.smoothTransition (4*x - 1) * (x - 1)
  have hg : ContDiff ℝ ∞ g := by
    dsimp [g]
    exact contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (by fun_prop))
  have hpos (x : ℝ) : 0 < g x := by
    by_cases hx : x ≤ 1/4
    · dsimp [g]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
      norm_num
    · have hx₀ : 0 < x := by linarith
      let t := Real.smoothTransition (4*x - 1)
      have ht₀ : 0 ≤ t := Real.smoothTransition.nonneg _
      have ht₁ : t ≤ 1 := Real.smoothTransition.le_one _
      change 0 < 1 + t * (x - 1)
      by_cases ht : 0 < t
      · nlinarith only [mul_pos ht hx₀, ht₁]
      · have : t = 0 := le_antisymm (le_of_not_gt ht) ht₀
        simp [this]
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (Real.contDiffAt_rpow_const_of_ne (hpos x).ne').comp x hg.contDiffAt

private theorem inverseRootExtension_eq {x : ℝ} (hx : 1/2 ≤ x) :
    inverseRootExtension x = x ^ (-(1/2) : ℝ) := by
  unfold inverseRootExtension
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul, ← add_sub_assoc, add_sub_cancel_left]

private theorem mul_inverseRootExtension {x : ℝ} (hx : 1 ≤ x) :
    x * inverseRootExtension x = Real.sqrt x := by
  rw [inverseRootExtension_eq (by linarith), Real.sqrt_eq_rpow]
  conv_lhs => enter [1]; rw [← Real.rpow_one x]
  rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
  norm_num

private def rpowCoeff (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => rpowCoeff r n * (r - n)

private theorem iteratedDeriv_rpow_pos (r : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ => y ^ r) x = rpowCoeff r n * x ^ (r - n) := by
  induction n generalizing x with
  | zero => simp [rpowCoeff]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun y : ℝ => y ^ r) =ᶠ[𝓝 x]
        (fun y => rpowCoeff r n * y ^ (r - n)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy
    rw [he.deriv_eq]
    have hder := (Real.hasDerivAt_rpow_const (p := r - n) (Or.inl hx.ne')).const_mul
      (rpowCoeff r n)
    rw [hder.deriv, rpowCoeff, Nat.cast_succ, sub_add_eq_sub_sub, mul_assoc]

private theorem inverseRootExtension_bound (s : ℕ) :
    ∃ D > (0 : ℝ), ∀ x ≥ 1, ∀ i ≤ s, |iteratedDeriv i inverseRootExtension x| ≤ D := by
  let r : ℝ := -(1/2)
  let D := 1 + ∑ i ∈ Finset.range (s + 1), |rpowCoeff r i|
  have hSum : 0 ≤ ∑ i ∈ Finset.range (s + 1), |rpowCoeff r i| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro x hx i hi
  have hx₀ := zero_lt_one.trans_le hx
  have he : inverseRootExtension =ᶠ[𝓝 x] (fun y => y ^ r) := by
    filter_upwards [Ioi_mem_nhds (show (1/2 : ℝ) < x by linarith)] with y hy
    exact inverseRootExtension_eq hy.le
  rw [he.iteratedDeriv_eq i, iteratedDeriv_rpow_pos r i hx₀, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  have hPower : x ^ (r - i) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx
    (by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) i])
  exact (mul_le_of_le_one_right (abs_nonneg _) hPower).trans
    ((Finset.single_le_sum (fun j _ => abs_nonneg (rpowCoeff r j))
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one))

private def momentumSq (v : Fin 5 → ℝ) : ℝ := v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

private theorem ordered_momentumSq (v : Fin 5 → ℝ) :
    (newtonOrderedPoint v).2.1 ^ 2 = momentumSq v := by
  change ‖orderedVector v‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- A fixed common price on the five additive readings gives a polynomial
height price for the length and defect with the same parameter map and weak slots. -/
theorem high_directional_ordered_height (k : ℕ) {a B : ℝ} (ha : 0 < a) (_hB : 0 ≤ B) :
    ∃ C > (0 : ℝ), ∃ N : ℕ,
    ∀ {h : ℝ}, 1 ≤ h → ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P} {T : P →L[ℝ] ↥freeSpace} {d : ℝ} {f : Fin 5 → ↥freeSpace → ℝ},
    (∀ i, HighDirectionalJets k u T d (f i) B) →
    let z y := newtonOrderedPoint (fun i => f i y)
    HighDirectionalJets k u T d (fun y => trialOrderedLengthSymbol a h (z y)) (C * h^N) ∧
    HighDirectionalJets k u T d (fun y => trialOrderedDefectSymbol a h (z y)) (C * h^N) := by
  have hMass : HeightJets k B (fun _ v => v 0) := HeightJets.coord 0
  have hMomentum : HeightJets k B (fun _ v => momentumSq v) :=
    (((HeightJets.coord 1).sq.add (HeightJets.coord 2).sq).add (HeightJets.coord 3).sq)
  have hHeight : HeightJets k B (fun h _ => h) :=
    HeightJets.const (C := 1) (N := 1) (by norm_num)
      (fun h hh => by simp [abs_of_nonneg (zero_le_one.trans hh)])
  let defect (h : ℝ) (v : Fin 5 → ℝ) :=
    Real.smoothTransition (h * ((v 0 ^ 2 - momentumSq v) / a^2) - 1)
  have hDefect : HeightJets k B defect := by
    simpa only [defect, div_eq_mul_inv] using
      ((hHeight.mul ((hMass.sq.sub hMomentum).mul (HeightJets.fixed (a^2)⁻¹))).sub
        (HeightJets.fixed 1)).transition
  let b (v : Fin 5 → ℝ) := 1 - Real.smoothTransition (v 0 / (4*a) - 1)
  let m (v : Fin 5 → ℝ) := b v * v 0
  have hb : HeightJets k B (fun _ v => b v) := by
    simpa only [b, div_eq_mul_inv] using
      (HeightJets.fixed 1).sub
        (((hMass.mul (HeightJets.fixed (4*a)⁻¹)).sub (HeightJets.fixed 1)).transition)
  have hm : HeightJets k B (fun _ v => m v) := hb.mul hMass
  -- Divide the square-root argument by the positive floor before composition.
  let q (h : ℝ) (v : Fin 5 → ℝ) := 1 + ((a^2)⁻¹ * h^4) * (b v ^ 2 * momentumSq v)
  have hScale : HeightJets k B (fun h _ => (a^2)⁻¹ * h^4) := by
    have ha₂ : 0 ≤ (a^2)⁻¹ := by positivity
    refine HeightJets.const (C := 1 + (a^2)⁻¹) (N := 4) (by positivity) ?_
    intro h hh
    rw [abs_of_nonneg (mul_nonneg ha₂ (pow_nonneg (zero_le_one.trans hh) _))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hq : HeightJets k B q :=
    (HeightJets.fixed 1).add (hScale.mul (hb.sq.mul hMomentum))
  have hq₁ (h : ℝ) (v : Fin 5 → ℝ) : 1 ≤ q h v := by
    apply le_add_of_nonneg_right
    unfold momentumSq
    positivity
  obtain ⟨D, hD, hInverseRoot⟩ := inverseRootExtension_bound (k + 2)
  have hInverse : HeightJets k B (fun h v => inverseRootExtension (q h v)) :=
    hq.comp (m := 0) inverseRootExtension_smooth hD (fun h _ v i hi =>
      by simpa only [pow_zero, mul_one] using hInverseRoot (q h v) (hq₁ h v) i hi)
  have hRadius : HeightJets k B (fun h _ => a / h^2) := by
    refine HeightJets.const (C := a) (N := 0) ha ?_
    intro h hh
    rw [pow_zero, mul_one, abs_of_nonneg (by positivity)]
    exact div_le_self ha.le (one_le_pow₀ hh)
  let length (h : ℝ) (v : Fin 5 → ℝ) :=
    m v ^ 2 * (m v - (a / h^2) * (q h v * inverseRootExtension (q h v)))
  have hLength : HeightJets k B length :=
    hm.sq.mul (hm.sub (hRadius.mul (hq.mul hInverse)))
  have hDefectEq (h : ℝ) (v : Fin 5 → ℝ) :
      trialOrderedDefectSymbol a h (newtonOrderedPoint v) = defect h v := by
    change Real.smoothTransition (h * ((v 0 ^ 2 - (newtonOrderedPoint v).2.1 ^ 2) / a^2) - 1)
      = _
    rw [ordered_momentumSq]
  have hLengthEq {h : ℝ} (hh : 1 ≤ h) (v : Fin 5 → ℝ) :
      trialOrderedLengthSymbol a h (newtonOrderedPoint v) = length h v := by
    have hh₀ := zero_lt_one.trans_le hh
    change m v ^ 2 * (m v - Real.sqrt ((b v * (newtonOrderedPoint v).2.1)^2 +
      (a / h^2)^2)) = _
    rw [mul_pow (b v) ((newtonOrderedPoint v).2.1), ordered_momentumSq]
    have hFactor : b v ^ 2 * momentumSq v + (a / h^2)^2 = (a / h^2)^2 * q h v := by
      dsimp only [q]
      field_simp [ha.ne', hh₀.ne']
      ring
    rw [hFactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    unfold length
    rw [mul_inverseRootExtension (hq₁ h v)]
  obtain ⟨CL, hCL, nL, hL⟩ := hLength
  obtain ⟨CD, hCD, nD, hD'⟩ := hDefect
  refine ⟨CL + CD, add_pos hCL hCD, max nL nD, ?_⟩
  intro h hh P _ _ u T d f hf
  dsimp only
  constructor
  · simp only [hLengthEq hh]
    exact (hL hh hf).mono ((le_add_of_nonneg_right (by positivity)).trans
      (HeightJets.add_price hCL hCD hh))
  · simp only [hDefectEq]
    exact (hD' hh hf).mono ((le_add_of_nonneg_left (by positivity)).trans
      (HeightJets.add_price hCL hCD hh))

/-- The stage slack approximation prices the polynomial and both weak
derivatives after composition, uniformly over the chosen stage and polynomial. -/
theorem high_directional_slack_height (k n : ℕ) {a : ℝ} (ha : 0 < a) (B C₀ : ℝ) :
    ∃ C > (0 : ℝ), ∃ N : ℕ,
    ∀ {h : ℝ}, 1 ≤ h → ∀ {j : ℕ}, k + 2 ≤ j → ∀ (H : ℝ[X]),
    (∀ i ≤ j, ∀ t ∈ Icc (-C₀) C₀,
      |iteratedDeriv i H.eval t -
        iteratedDeriv i (fun x => Real.smoothTransition (h*x/a^3 - 1)) t| ≤
        Real.exp (-8 * (j : ℝ)^4)) →
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P} {T : P →L[ℝ] ↥freeSpace} {d : ℝ} {f : ↥freeSpace → ℝ},
    HighDirectionalJets k u T d f (B * h^n) → |f (T u)| ≤ C₀ →
    HighDirectionalJets k u T d (H.eval ∘ f) (C * h^N) := by
  obtain ⟨K, hK, hTransition⟩ := transitionBound (k + 2)
  let A := max 1 (a^3)⁻¹
  let D := 1 + K * A^(k + 2)
  have hA : 1 ≤ A := le_max_left _ _
  have hD : 0 < D := by dsimp [D]; positivity [zero_le_one.trans hA]
  refine ⟨compositionCoefficient k B D, compositionCoefficient_pos k B hD,
    k + 2 + n*k + 2*n, ?_⟩
  intro h hh j hj H hSlack P _ _ u T d f hf hInside
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  let p := fun x : ℝ => Real.smoothTransition (h*x/a^3 - 1)
  have hpEq : p = fun x => Real.smoothTransition (((a^3)⁻¹*h) * x + (-1)) := by
    funext x
    unfold p
    congr 1
    ring
  have hSlope : |(a^3)⁻¹ * h| ≤ A * h := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hh₀.le
  have hTransition' (i : ℕ) (hi : i ≤ k + 2) (t : ℝ) :
      |iteratedDeriv i p t| ≤ K * A^(k + 2) * h^(k + 2) := by
    rw [hpEq, smoothTransition_affine_deriv, abs_mul, abs_pow]
    calc
      _ ≤ (A * h)^(k + 2) * K := by
        apply mul_le_mul _ (hTransition i hi _) (abs_nonneg _) (by positivity [zero_le_one.trans hA])
        exact (pow_le_pow_left₀ (abs_nonneg _) hSlope _).trans
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA hh) hi)
      _ = _ := by rw [mul_pow]; ring
  have hExp : Real.exp (-8 * (j : ℝ)^4) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _))
  have hsmooth : ContDiff ℝ ∞ H.eval := by simpa using H.contDiff_aeval (𝕜 := ℝ) ∞
  apply comp_height hh hf hsmooth
  intro i hi
  let t := f (T u)
  have hDifference := (hSlack i (hi.trans hj) t (abs_le.mp hInside)).trans hExp
  calc
    |iteratedDeriv i H.eval t| =
        |(iteratedDeriv i H.eval t - iteratedDeriv i p t) + iteratedDeriv i p t| := by
          rw [sub_add_cancel]
    _ ≤ 1 + K * A^(k + 2) * h^(k + 2) :=
      (abs_add_le _ _).trans (add_le_add hDifference (hTransition' i hi t))
    _ ≤ D * h^(k + 2) := by
      rw [show D = 1 + K * A^(k + 2) from rfl, add_mul, one_mul]
      exact add_le_add (one_le_pow₀ hh) le_rfl

end QG.Scalar.Fields
