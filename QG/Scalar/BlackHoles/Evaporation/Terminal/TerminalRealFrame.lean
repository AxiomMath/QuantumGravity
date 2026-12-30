import QG.Boson.Joint
import QG.ScalarModel.Particle
import QG.ScalarModel.Processes
import QG.ScalarModel.NullProfiles
import Mathlib.Analysis.CStarAlgebra.Matrix
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRadialPacketTail
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Matrix.Basis

/-! Volume V, `sp:V:det`. Gram bounds in the physical white coordinates. The retained
complex amplitudes and their rotated reflected-overlap bounds are explicit inputs. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Matrix Classical ComplexConjugate InnerProductSpace Topology
open QG.Boson QG.ScalarModel

namespace QG.Scalar.Evaporation.TerminalRealFrame

/-- The normalized real or imaginary white shift. The library's shift is
twice the imaginary part after the scalar rotation. -/
def whiteRow (f : Amp) (imaginary : Bool) : realFrameSpace :=
  (1 / 2 : ℝ) • shift (if imaginary then f else Complex.I • f)

/-- The corresponding amplitude for multiplication in the white variables. -/
def multiplicationLabel (f : Amp) (imaginary : Bool) : Amp :=
  configuration (whiteRow f imaginary)

private theorem rotate_smul (c : ℂ) (f : Amp) :
    rotateScalar (c • f) = c • rotateScalar f := by
  funext k i
  by_cases hi : i = sc <;> simp [rotateScalar, undoScalar, signAmp, hi, mul_left_comm]

theorem rotate_pair (f g : Amp) : pairAmp (rotateScalar f) (rotateScalar g) = pairAmp f g :=
  (sign_pair _ _).trans (undo_pair f g)

/-- Rotation changes the sign of the scalar part of the reflected mate. -/
theorem rotate_mate (f : Amp) :
    realMate (rotateScalar f) = rotateScalar (signAmp (realMate f)) := by
  funext k i
  by_cases hi : i = sc <;> simp [realMate, rotateScalar, undoScalar, signAmp, hi]

theorem whiteRow_rep {f : Amp} (hf : Amplitude f) (b : Bool) :
    frameRep (whiteRow f b) =ᵐ[volume]
      if b then imagAmplitude (rotateScalar f) else realAmplitude (rotateScalar f) := by
  have hg : Amplitude (if b then f else Complex.I • f) := by
    cases b
    · exact amplitude_smul _ hf
    · exact hf
  apply (frameRep_smul ((1 / 2 : ℝ) : ℂ) _).trans
  apply ((shift_rep hg).const_smul ((1 / 2 : ℝ) : ℂ)).trans
  apply EventuallyEq.of_eq
  cases b
  · simp only [Bool.false_eq_true, ite_false, shiftAmp, rotate_smul, mate_smul_apply,
      Complex.conj_I, realAmplitude]
    funext k i
    push_cast
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
      Complex.real_smul]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  · simp only [ite_true, shiftAmp, imagAmplitude]
    funext k i
    push_cast
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

theorem multiplicationLabel_zero_shift (f : Amp) (b : Bool) :
    shift (multiplicationLabel f b) = 0 :=
  shift_config _

theorem multiplicationLabel_pair (f g : Amp) (b c : Bool) :
    pairAmp (multiplicationLabel f b) (multiplicationLabel g c) =
      (⟪whiteRow f b, whiteRow g c⟫_ℝ : ℂ) :=
  config_pair _ _

/-- Reflected overlap measured after the physical scalar rotation. -/
def reflected (f g : Amp) : ℂ := pairAmp (rotateScalar f) (realMate (rotateScalar g))

theorem reflected_eq (f g : Amp) : reflected f g = pairAmp f (signAmp (realMate g)) := by
  rw [reflected, rotate_mate, rotate_pair]

private theorem row_pair {f : Amp} (hf : Amplitude f) (g : Amp) (b : Bool)
    (hg : Amplitude g) :
    pairAmp (multiplicationLabel f b) g =
      if b then Complex.I / 2 * (pairAmp f g - conj (reflected f g))
      else (pairAmp f g + conj (reflected f g)) / 2 := by
  have hr := rotate_valid hf
  have hs := rotate_valid hg
  have hm : pairAmp (realMate (rotateScalar f)) (rotateScalar g) =
      conj (reflected f g) := by
    rw [reflected, ← mate_pair, mate_involutive]
  have hRotate : pairAmp (multiplicationLabel f b) g =
      pairAmp (frameRep (whiteRow f b)) (rotateScalar g) := by
    calc
      _ = pairAmp (undoScalar (frameRep (whiteRow f b))) (undoScalar (rotateScalar g)) := by
        rw [undo_rotate]
        rfl
      _ = _ := undo_pair _ _
  rw [hRotate, realFrame_pair_congr (whiteRow_rep hf b) EventuallyEq.rfl]
  cases b
  · simp only [Bool.false_eq_true, ite_false, realAmplitude]
    rw [show (2 : ℝ)⁻¹ • (rotateScalar f + realMate (rotateScalar f)) =
        (2 : ℂ)⁻¹ • (rotateScalar f + realMate (rotateScalar f)) by
      funext k a
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
        Complex.ofReal_ofNat]]
    rw [pair_smul_left, pair_add_left hr (mate_valid hr) hs, rotate_pair, hm]
    norm_num [div_eq_mul_inv, mul_comm, map_ofNat]
  · simp only [ite_true, imagAmplitude, sub_eq_add_neg]
    rw [← neg_one_smul ℂ (realMate (rotateScalar f)), pair_smul_left,
      pair_add_left hr (amplitude_smul _ (mate_valid hr)) hs, pair_smul_left, rotate_pair, hm]
    norm_num
    exact Or.inl (by rw [map_ofNat])

/-- All four Gram blocks, including the mixed-block sign. The pairing is
conjugate linear in its first argument. -/
theorem whiteRow_inner {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (b c : Bool) :
    ⟪whiteRow f b, whiteRow g c⟫_ℝ =
      if b then
        if c then ((pairAmp f g).re - (reflected f g).re) / 2
        else (-(pairAmp f g).im - (reflected f g).im) / 2
      else
        if c then ((pairAmp f g).im - (reflected f g).im) / 2
        else ((pairAmp f g).re + (reflected f g).re) / 2 := by
  have hs : Amplitude (if c then g else Complex.I • g) := by
    cases c
    · exact amplitude_smul _ hg
    · exact hg
  have h : ⟪whiteRow f b, whiteRow g c⟫_ℝ =
      (pairAmp (multiplicationLabel f b) (if c then g else Complex.I • g)).im := by
    change ⟪whiteRow f b, (1 / 2 : ℝ) • shift (if c then g else Complex.I • g)⟫_ℝ = _
    calc
      _ = (1 / 2 : ℝ) * ⟪whiteRow f b, shift (if c then g else Complex.I • g)⟫_ℝ :=
        real_inner_smul_right _ _ _
      _ = _ := by
        rw [shift_inner _ hs]
        rw [multiplicationLabel]
        ring
  rw [h]
  cases b <;> cases c <;>
    simp [pair_smul_right, row_pair hf g _ hg, div_eq_mul_inv,
      Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im] <;> ring

section FiniteList

variable {ι : Type*} (f : ι → Amp)

/-- Each complex row contributes its real coordinate and its imaginary coordinate. -/
def gram : Matrix (ι × Bool) (ι × Bool) ℝ :=
  fun i j => ⟪whiteRow (f i.1) i.2, whiteRow (f j.1) j.2⟫_ℝ

/-- Deviation from the diagonal matrix with diagonal one half. -/
def gramError : Matrix (ι × Bool) (ι × Bool) ℝ :=
  fun i j => gram f i j - if i = j then 1 / 2 else 0

theorem gramError_entry (hf : ∀ i, Amplitude (f i))
    (hOrth : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0)
    {ε : ℝ} (hReflected : ∀ i j, ‖reflected (f i) (f j)‖ ≤ ε) (i j : ι × Bool) :
    |gramError f i j| ≤ ε / 2 := by
  obtain ⟨i, b⟩ := i
  obtain ⟨j, c⟩ := j
  have hRe := (Complex.abs_re_le_norm (reflected (f i) (f j))).trans (hReflected i j)
  have hIm := (Complex.abs_im_le_norm (reflected (f i) (f j))).trans (hReflected i j)
  have h (x : ℝ) (hx : |x| ≤ ε) : |x / 2| ≤ ε / 2 := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  unfold gramError gram
  rw [whiteRow_inner (hf i) (hf j), hOrth]
  have hRe' := h _ hRe
  have hIm' := h _ hIm
  cases b <;> cases c <;> by_cases hij : i = j <;>
    simp [hij, sub_div, neg_div] at hRe' hIm' ⊢ <;>
    ring_nf at hRe' hIm' ⊢ <;>
    first | simpa only [abs_neg] using hRe' | simpa only [abs_neg] using hIm'


variable [Fintype ι]

/-- The finite matrix-unit decomposition of the Gram error. -/
theorem gramError_matrix_units :
    gramError f = ∑ i, ∑ j, Matrix.single i j (gramError f i j) :=
  Matrix.matrix_eq_sum_single _

/-- Each single-entry matrix acts through the indicated coordinate line. -/
theorem matrix_unit_apply (i j : ι × Bool) (z : ℝ) (x : EuclideanSpace ℝ (ι × Bool)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j z) x =
      PiLp.single 2 i (z * x.ofLp j) := by
  apply WithLp.ofLp_injective
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.single_mulVec_eq, PiLp.ofLp_single]
  ext k
  by_cases hk : k = i <;> simp [hk]

theorem matrix_unit_norm_le (i j : ι × Bool) (z : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j z)‖ ≤ |z| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  rw [matrix_unit_apply, PiLp.norm_single, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (abs_nonneg _)

/-- The sum of coefficients in absolute value in this rank-one decomposition. -/
def gramErrorCost : ℝ := ∑ i, ∑ j, |gramError f i j|

theorem gramErrorCost_nonneg : 0 ≤ gramErrorCost f := by
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gramErrorCost_le (hf : ∀ i, Amplitude (f i))
    (hOrth : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0)
    {ε : ℝ} (hReflected : ∀ i j, ‖reflected (f i) (f j)‖ ≤ ε) :
    gramErrorCost f ≤ 2 * (Fintype.card ι : ℝ) ^ 2 * ε := by
  calc
    _ ≤ ∑ _i : ι × Bool, ∑ _j : ι × Bool, ε / 2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => gramError_entry f hf hOrth hReflected i j
    _ = _ := by
      simp [Finset.sum_const, Fintype.card_prod]
      ring

theorem gram_quadratic_error (hf : ∀ i, Amplitude (f i))
    (hOrth : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hReflected : ∀ i j, ‖reflected (f i) (f j)‖ ≤ ε)
    (a : ι × Bool → ℝ) :
    |(∑ i, ∑ j, a i * (gram f i j * a j)) - (1 / 2) * ∑ i, a i ^ 2| ≤
      (Fintype.card ι : ℝ) * ε * ∑ i, a i ^ 2 := by
  have hdiag (i : ι × Bool) :
      (∑ j, a i * ((if i = j then (1 / 2 : ℝ) else 0) * a j)) =
        (1 / 2) * a i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro j _ hij
      simp [Ne.symm hij]
    · simp
  have hsplit :
      (∑ i, ∑ j, a i * (gramError f i j * a j)) =
        (∑ i, ∑ j, a i * (gram f i j * a j)) - (1 / 2) * ∑ i, a i ^ 2 := by
    simp_rw [gramError, sub_mul, mul_sub, Finset.sum_sub_distrib, hdiag, Finset.mul_sum]
  rw [← hsplit]
  calc
    _ ≤ ∑ i, ∑ j, |a i * (gramError f i j * a j)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |a i| * ((ε / 2) * |a j|) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (gramError_entry f hf hOrth hReflected i j) (abs_nonneg _)) (abs_nonneg _)
    _ = (ε / 2) * (∑ i, |a i|) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    _ ≤ (ε / 2) * ((Fintype.card (ι × Bool) : ℝ) * ∑ i, a i ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Finset.card_univ, sq_abs] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |a i|))
    _ = _ := by
      simp [Fintype.card_prod]
      ring

theorem gram_quadratic_lower (hf : ∀ i, Amplitude (f i))
    (hOrth : ∀ i j, pairAmp (f i) (f j) = if i = j then 1 else 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hReflected : ∀ i j, ‖reflected (f i) (f j)‖ ≤ ε)
    (hSmall : (Fintype.card ι : ℝ) * ε ≤ 1 / 4) (a : ι × Bool → ℝ) :
    (1 / 4) * ∑ i, a i ^ 2 ≤ ∑ i, ∑ j, a i * (gram f i j * a j) := by
  have hError := (abs_le.mp (gram_quadratic_error f hf hOrth hε hReflected a)).1
  have hSum : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hSmall' := mul_le_mul_of_nonneg_right hSmall hSum
  linarith

theorem white_synthesis_norm_sq (a : ι × Bool → ℝ) :
    ‖∑ i, a i • whiteRow (f i.1) i.2‖ ^ 2 =
      ∑ i, ∑ j, a i * (gram f i j * a j) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = a i * ⟪whiteRow (f i.1) i.2, a j • whiteRow (f j.1) j.2⟫_ℝ :=
      real_inner_smul_left _ _ _
    _ = a i * (a j * gram f i j) := by
      exact congrArg (a i * ·)
        (real_inner_smul_right (whiteRow (f i.1) i.2) (whiteRow (f j.1) j.2) (a j))
    _ = _ := by ring

/-- The Gram operator has an inverse of norm at most four. -/
theorem gram_inverse (hLower : ∀ a : ι × Bool → ℝ,
    (1 / 4) * ∑ i, a i ^ 2 ≤ ∑ i, ∑ j, a i * (gram f i j * a j)) :
    let G := Matrix.toEuclideanCLM (𝕜 := ℝ) (gram f)
    ∃ B : EuclideanSpace ℝ (ι × Bool) →L[ℝ] EuclideanSpace ℝ (ι × Bool),
      ‖B‖ ≤ 4 ∧ (∀ x, B (G x) = x) ∧ ∀ y, G (B y) = y := by
  let G := Matrix.toEuclideanCLM (𝕜 := ℝ) (gram f)
  have hLower' (x : EuclideanSpace ℝ (ι × Bool)) :
      (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, G x⟫_ℝ := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [G, Matrix.ofLp_toEuclideanCLM, star_trivial, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]
    simpa only [Finset.mul_sum, mul_comm] using hLower (WithLp.ofLp x)
  have hBound (x : EuclideanSpace ℝ (ι × Bool)) : ‖x‖ ≤ 4 * ‖G x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h := (hLower' x).trans (real_inner_le_norm x (G x))
    apply le_of_mul_le_mul_left _ hxpos
    nlinarith only [h]
  have hInj : Function.Injective G := by
    apply G.toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hx' := hBound x
    change G x = 0 at hx
    rw [hx, norm_zero, mul_zero] at hx'
    exact norm_le_zero_iff.mp hx'
  have hSurj : Function.Surjective G :=
    (LinearMap.injective_iff_surjective (f := G.toLinearMap)).mp hInj
  let e := LinearEquiv.ofBijective G.toLinearMap ⟨hInj, hSurj⟩
  have hInv (x : EuclideanSpace ℝ (ι × Bool)) : ‖e.symm x‖ ≤ 4 * ‖x‖ := by
    have he : G (e.symm x) = x := e.apply_symm_apply x
    simpa only [he] using hBound (e.symm x)
  let B := e.symm.toLinearMap.mkContinuous 4 hInv
  refine ⟨B, LinearMap.mkContinuous_norm_le _ (by norm_num) _, ?_, ?_⟩
  · exact e.symm_apply_apply
  · exact e.apply_symm_apply

end FiniteList

section Scale

private theorem rapid_of_abs_le {f g : ℝ → ℝ} (hg : rapid atTop id g)
    (h : ∀ᶠ R : ℝ in atTop, |f R| ≤ |g R|) : rapid atTop id f := by
  intro p hp
  obtain ⟨B, hB, hBound⟩ := hg p hp
  exact ⟨B, hB, h.mp (hBound.mono fun _ h₁ h₂ => h₂.trans h₁)⟩

private theorem rapid_mul_polynomial {N ε : ℝ → ℝ} {A q : ℝ}
    (hA : 0 < A) (hq : 0 ≤ q)
    (hN : ∀ᶠ R : ℝ in atTop, |N R| ≤ A * R ^ q) (hε : rapid atTop id ε) :
    rapid atTop id (fun R => N R * ε R) := by
  intro p hp
  obtain ⟨B, hB, hDecay⟩ := hε (p + q) (by linarith)
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  filter_upwards [hN, hDecay, eventually_gt_atTop (0 : ℝ)] with R hSize hSmall hR
  have hpow : R ^ q * R ^ (-(p + q)) = R ^ (-p) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  simp only [id_eq, abs_of_nonneg (Real.rpow_nonneg hR.le _)] at hSmall ⊢
  calc
    _ = |N R| * |ε R| := abs_mul _ _
    _ ≤ (A * R ^ q) * (B * R ^ (-(p + q))) :=
      mul_le_mul hSize hSmall (abs_nonneg _) (by positivity)
    _ = _ := by
      calc
        _ = (A * B) * (R ^ q * R ^ (-(p + q))) := by ring
        _ = _ := by rw [hpow]

private theorem rapid_eventually_small {g : ℝ → ℝ} (hg : rapid atTop id g)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ R : ℝ in atTop, |g R| ≤ δ := by
  obtain ⟨B, hB, hDecay⟩ := hg 1 zero_lt_one
  have hSmall : ∀ᶠ R : ℝ in atTop, R ^ (-(1 : ℝ)) < δ / B :=
    (tendsto_rpow_neg_atTop (y := 1) zero_lt_one).eventually
      (gt_mem_nhds (div_pos hδ hB))
  filter_upwards [hDecay, hSmall, eventually_ge_atTop (0 : ℝ)] with R hR hS hPos
  rw [id_eq, abs_of_nonneg (Real.rpow_nonneg hPos _)] at hR
  exact hR.trans (by
    have ht := mul_le_mul_of_nonneg_left hS.le hB.le
    calc
      _ ≤ B * (δ / B) := ht
      _ = δ := by field_simp)

variable {n : ℝ → ℕ} (f : (R : ℝ) → Fin (n R) → Amp)

/-- The doubled list and its matrix-unit expansion have polynomial sizes. -/
theorem polynomial_list_sizes {A q : ℝ}
    (hCount : ∀ᶠ R : ℝ in atTop, (n R : ℝ) ≤ A * R ^ q) :
    ∀ᶠ R : ℝ in atTop,
      (Fintype.card (Fin (n R) × Bool) : ℝ) ≤ 2 * A * R ^ q ∧
      (Fintype.card ((Fin (n R) × Bool) × (Fin (n R) × Bool)) : ℝ) ≤
        4 * A ^ 2 * R ^ (2 * q) := by
  filter_upwards [hCount, eventually_gt_atTop (0 : ℝ)] with R hR hPos
  have hSq : (n R : ℝ) ^ 2 ≤ (A * R ^ q) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
  have hpow : R ^ (2 * q) = (R ^ q) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hPos.le, Real.rpow_two]
  constructor
  · simpa [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 2)
  · rw [hpow]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_ofNat]
    calc
      _ = 4 * (n R : ℝ) ^ 2 := by ring
      _ ≤ 4 * (A * R ^ q) ^ 2 := mul_le_mul_of_nonneg_left hSq (by norm_num)
      _ = _ := by ring

/-- Polynomially many retained complex rows preserve rapid decay of the
finite matrix-unit cost and give a uniform lower Gram bound for every
coefficient vector at every sufficiently large scale. -/
theorem detector_gram {A q : ℝ} (hA : 0 < A) (hq : 0 ≤ q)
    (hCount : ∀ᶠ R : ℝ in atTop, (n R : ℝ) ≤ A * R ^ q)
    (hf : ∀ R i, Amplitude (f R i))
    (hOrth : ∀ R i j, pairAmp (f R i) (f R j) = if i = j then 1 else 0)
    {ε : ℝ → ℝ} (hε : rapid atTop id ε)
    (hReflected : ∀ᶠ R : ℝ in atTop, ∀ i j, ‖reflected (f R i) (f R j)‖ ≤ ε R) :
    rapid atTop id (fun R => gramErrorCost (f R)) ∧
      ∀ᶠ R : ℝ in atTop, ∀ a : Fin (n R) × Bool → ℝ,
        (1 / 4) * ∑ i, a i ^ 2 ≤ ∑ i, ∑ j, a i * (gram (f R) i j * a j) := by
  have hOrth' (R : ℝ) (i j : Fin (n R)) :
      pairAmp (f R i) (f R j) = @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := by
    by_cases h : i = j <;> simpa only [h, ite_true, ite_false] using hOrth R i j
  have hCountAbs : ∀ᶠ R : ℝ in atTop, |(n R : ℝ)| ≤ A * R ^ q := by
    filter_upwards [hCount] with R hR
    rwa [abs_of_nonneg (Nat.cast_nonneg (n R))]
  have hAbs : rapid atTop id (fun R => |ε R|) := by
    intro p hp
    simpa only [big, abs_abs] using hε p hp
  have hSmall : ∀ᶠ R : ℝ in atTop, abs ((n R : ℝ) * |ε R|) ≤ 1 / 4 :=
    rapid_eventually_small (rapid_mul_polynomial hA hq hCountAbs hAbs) (by norm_num)
  have hCountSquared : ∀ᶠ R : ℝ in atTop, |2 * (n R : ℝ) ^ 2| ≤ (2 * A ^ 2) * R ^ (2 * q) := by
    filter_upwards [hCount, eventually_gt_atTop (0 : ℝ)] with R hR hPos
    have hSq := pow_le_pow_left₀ (Nat.cast_nonneg _) hR 2
    rw [abs_of_nonneg (by positivity), mul_comm (2 : ℝ) q, Real.rpow_mul hPos.le,
      Real.rpow_two]
    calc
      _ ≤ 2 * (A * R ^ q) ^ 2 := mul_le_mul_of_nonneg_left hSq (by norm_num)
      _ = _ := by rw [mul_pow, mul_assoc]
  constructor
  · apply rapid_of_abs_le (rapid_mul_polynomial (show 0 < 2 * A ^ 2 by positivity)
      (show 0 ≤ 2 * q by positivity) hCountSquared hAbs)
    filter_upwards [hReflected] with R hRef
    rw [abs_of_nonneg (gramErrorCost_nonneg _), abs_of_nonneg (by positivity)]
    simpa only [Fintype.card_fin] using
      gramErrorCost_le (f R) (hf R) (hOrth' R) (fun i j => (hRef i j).trans (le_abs_self _))
  · filter_upwards [hSmall, hReflected] with R hS hRef a
    rw [abs_of_nonneg (by positivity)] at hS
    apply gram_quadratic_lower (f R) (hf R) (hOrth' R) (abs_nonneg (ε R))
      (fun i j => (hRef i j).trans (le_abs_self _))
    simpa only [Fintype.card_fin] using hS

end Scale

section DetectorCount

open QG.ScalarModel.Null QG.Scalar.Evaporation.TerminalRadialPacketTail

private def speciesCode : Species → Fin 3
  | .scalar => 0
  | .odd => 1
  | .polar => 2

private theorem speciesCode_injective : Function.Injective speciesCode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [speciesCode] at h

private def angularAddress (L : ℕ) :
    {a : ModeIndex // a.degree ≤ L} ↪ Fin 3 × Fin (L + 1) × Fin (2 * L + 1) where
  toFun a :=
    (speciesCode a.val.type, ⟨a.val.degree, Nat.lt_succ_of_le a.property⟩,
      Fin.castLE (by omega : 2 * a.val.degree + 1 ≤ 2 * L + 1) a.val.component)
  inj' := by
    rintro ⟨⟨a, l, i, ha⟩, hl⟩ ⟨⟨b, m, j, hb⟩, hm⟩ h
    have hType : a = b := speciesCode_injective (congrArg Prod.fst h)
    have hDegree : l = m := congrArg (fun z => z.2.1.val) h
    subst b m
    have hComponent : i = j := Fin.ext (congrArg (fun z => z.2.2.val) h)
    subst j
    rfl

/-- The physical angular cut and the half-threshold radial rank bound imply
a fixed polynomial count. The row indexing and the actual rank estimate
are the only inputs about the retained rows in this bound. -/
theorem detector_list_count_of_rate {R C lo hi a : ℝ} {n L m : ℕ}
    (hR : 1 ≤ R) (hC : 0 ≤ C) (ha : 0 ≤ a) (hCut : (L : ℝ) ≤ R ^ a)
    (hBand : lo ≤ hi) (hWidth : hi - lo ≤ R)
    (hRank : (m : ℝ) ≤ (volume (detectorInterval C R)).toReal * ((hi - lo) / Real.pi))
    (address : Fin n ↪ {a : ModeIndex // a.degree ≤ L} × Fin m) :
    (n : ℝ) ≤ (18 * (C + 1) / Real.pi) * R ^ (4 + 2 * a) := by
  let encode (i : Fin n) := (angularAddress L (address i).1, (address i).2)
  have hEncode : Function.Injective encode := by
    intro i j h
    apply address.injective
    have hFirst := congrArg Prod.fst h
    have hSecond := congrArg Prod.snd h
    exact Prod.ext ((angularAddress L).injective hFirst) hSecond
  have hNat : n ≤ 3 * ((L + 1) * (2 * L + 1)) * m := by
    simpa [Fintype.card_prod, encode] using Fintype.card_le_of_injective encode hEncode
  have hWindow : (volume (detectorInterval C R)).toReal ≤ (C + 1) * R ^ 3 := by
    rw [detectorInterval, Real.volume_Icc, ENNReal.toReal_ofReal']
    exact max_le (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ R) (5 / 2 : ℝ)])
      (by positivity)
  have hm : (m : ℝ) ≤ ((C + 1) / Real.pi) * R ^ 4 := by
    calc
      _ ≤ _ := hRank
      _ ≤ ((C + 1) * R ^ 3) * (R / Real.pi) :=
        mul_le_mul hWindow (div_le_div_of_nonneg_right hWidth Real.pi_pos.le)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hPow : 1 ≤ R ^ a := Real.one_le_rpow hR ha
  have hAngular : 3 * (((L : ℝ) + 1) * (2 * L + 1)) ≤ 18 * (R ^ a) ^ 2 := by
    have hFirst : (L : ℝ) + 1 ≤ 2 * R ^ a := by linarith
    have hSecond : 2 * (L : ℝ) + 1 ≤ 3 * R ^ a := by linarith
    nlinarith only [mul_le_mul hFirst hSecond (by positivity) (by positivity)]
  calc
    _ ≤ 3 * (((L : ℝ) + 1) * (2 * L + 1)) * m := by exact_mod_cast hNat
    _ ≤ (18 * (R ^ a) ^ 2) * (((C + 1) / Real.pi) * R ^ 4) :=
      mul_le_mul hAngular hm (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_two (R ^ a), ← Real.rpow_mul (by positivity : 0 ≤ R), ← Real.rpow_natCast R 4,
        show (4 + 2 * a : ℝ) = a * 2 + (↑(4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add (zero_lt_one.trans_le hR)]
      ring

/-- The physical angular cut and the half-threshold radial rank bound imply
a fixed polynomial count. The row indexing and the actual rank estimate
are the only inputs about the retained rows in this bound. -/
theorem detector_list_count {R C lo hi : ℝ} {n L m : ℕ}
    (hR : 1 ≤ R) (hC : 0 ≤ C) (hCut : (L : ℝ) ≤ R ^ (1 / 3 : ℝ))
    (hBand : lo ≤ hi) (hWidth : hi - lo ≤ R)
    (hRank : (m : ℝ) ≤ (volume (detectorInterval C R)).toReal * ((hi - lo) / Real.pi))
    (address : Fin n ↪ {a : ModeIndex // a.degree ≤ L} × Fin m) :
    (n : ℝ) ≤ (18 * (C + 1) / Real.pi) * R ^ (5 : ℝ) := by
  exact (detector_list_count_of_rate hR hC (by norm_num : 0 ≤ (1 / 3 : ℝ))
    hCut hBand hWidth hRank address).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) (by positivity))

end DetectorCount

end QG.Scalar.Evaporation.TerminalRealFrame
