import QG.Scalar.BlackHoles.Microscopic.Residence.HaarTwoCopy

/-! The single-edge two-copy trace used for the Hilbert–Schmidt moment. -/

noncomputable section

open MeasureTheory
open scoped BigOperators Classical ComplexConjugate Kronecker Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace QG.Scalar.Microscopic
open QG.Scalar.Records

private abbrev PairMatrix (n : ℕ) := Matrix (FourierPairIndex n) (FourierPairIndex n) ℂ
private abbrev PairSpace (n : ℕ) := EuclideanSpace ℂ (FourierMomentIndex n)

private def pairSwap (n : ℕ) : PairMatrix n :=
  Matrix.of fun i j => if j = i.swap then 1 else 0

private theorem mul_pairSwap_apply {n : ℕ} (X : PairMatrix n) (i j : FourierPairIndex n) :
    (X * pairSwap n) i j = X i j.swap := by
  simp only [Matrix.mul_apply, pairSwap, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  have h (k : FourierPairIndex n) : j = k.swap ↔ k = j.swap :=
    eq_comm.trans Prod.swap_eq_iff_eq_swap
  simp_rw [h]
  simp

private theorem pairSwap_sq {n : ℕ} : pairSwap n * pairSwap n = 1 := by
  ext i j
  rw [mul_pairSwap_apply]
  simp only [pairSwap, Matrix.of_apply, Matrix.one_apply, Prod.swap_injective.eq_iff, eq_comm]

private theorem trace_tensor_pairSwap {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace ((P ⊗ₖ Q) * pairSwap n) = Matrix.trace (P * Q) := by
  simp only [Matrix.trace, Matrix.diag_apply, mul_pairSwap_apply]
  rw [Fintype.sum_prod_type]
  rfl

private def pairVec {n : ℕ} (X : PairMatrix n) : PairSpace n := WithLp.toLp 2 Xᵀ.vec

private theorem trace_pairVec_inner {n : ℕ} (X Y : PairMatrix n) :
    ⟪pairVec Xᴴ, pairVec Y⟫_ℂ = Matrix.trace (Y * X) := by
  rw [pairVec, pairVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.vec, Matrix.transpose_apply, Pi.star_apply, Matrix.conjTranspose_apply,
    star_star, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private theorem pairVec_one (n : ℕ) : pairVec (1 : PairMatrix n) = haarIdentityVector n := by
  ext i
  simp only [pairVec, haarIdentityVector, WithLp.ofLp_toLp, Matrix.vec, Matrix.transpose_apply,
    Matrix.one_apply]
  simp [eq_comm]

private theorem pairVec_swap (n : ℕ) : pairVec (pairSwap n) = haarSwapVector n := by
  ext i
  rfl

/-- The Haar average of two conjugated factors with two matrix insertions. The
swap coefficient now multiplies the product of the two input traces. -/
theorem mixerHaarMixedTraceSandwich_exact {n : ℕ} (hn : 4 < n)
    (F G ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    let d : ℂ := n
    let tr := Matrix.trace F * Matrix.trace G
    let tr₂ := Matrix.trace (F * G)
    let a := (d * tr - tr₂) / (d * (d ^ 2 - 1))
    let b := (d * tr₂ - tr) / (d * (d ^ 2 - 1))
    (∫ u : LevelMixer n,
      Matrix.trace ((u.valᴴ * F * u.val) * ρ * ((u.valᴴ * G * u.val) * σ))
      ∂levelMixerHaar n) = a * Matrix.trace (ρ * σ) + b * (Matrix.trace ρ * Matrix.trace σ) := by
  let X : PairMatrix n := (ρ ⊗ₖ σ) * pairSwap n
  let L := innerSL ℂ (pairVec Xᴴ)
  let T (H : Matrix (Fin n) (Fin n) ℂ) (u : LevelMixer n) := u.valᴴ * H * u.val
  let v (u : LevelMixer n) := pairVec (T F u ⊗ₖ T G u)
  have hT (H : Matrix (Fin n) (Fin n) ℂ) : Continuous (T H) :=
    (continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val
  have hentry (H : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : Continuous (fun u => T H u i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hT H))
  have hc : Continuous v := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    exact (hentry F i.1.1 i.2.1).mul (hentry G i.1.2 i.2.2)
  have hint : Integrable v (levelMixerHaar n) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (u : LevelMixer n) : L (v u) = Matrix.trace (T F u * ρ * (T G u * σ)) := by
    change ⟪pairVec Xᴴ, pairVec (T F u ⊗ₖ T G u)⟫_ℂ = _
    rw [trace_pairVec_inner]
    change Matrix.trace ((T F u ⊗ₖ T G u) * ((ρ ⊗ₖ σ) * pairSwap n)) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, trace_tensor_pairSwap]
  have hI : L (haarIdentityVector n) = Matrix.trace (ρ * σ) := by
    rw [← pairVec_one]
    change ⟪pairVec Xᴴ, pairVec (1 : PairMatrix n)⟫_ℂ = _
    rw [trace_pairVec_inner, one_mul]
    exact trace_tensor_pairSwap ρ σ
  have hS : L (haarSwapVector n) = Matrix.trace ρ * Matrix.trace σ := by
    rw [← pairVec_swap]
    change ⟪pairVec Xᴴ, pairVec (pairSwap n)⟫_ℂ = _
    rw [trace_pairVec_inner, Matrix.trace_mul_comm]
    change Matrix.trace (((ρ ⊗ₖ σ) * pairSwap n) * pairSwap n) = _
    rw [Matrix.mul_assoc, pairSwap_sq, mul_one, Matrix.trace_kronecker]
  change (∫ u, Matrix.trace (T F u * ρ * (T G u * σ)) ∂levelMixerHaar n) = _
  simp_rw [← he]
  rw [L.integral_comp_comm hint]
  change L (∫ u : LevelMixer n, WithLp.toLp 2
    ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * G * u.val))ᵀ.vec ∂levelMixerHaar n) = _
  rw [mixerHaarTwoCopyTensor_eq_projection (by omega : 2 ≤ n), mixerProjectedTensor_coefficients (by omega)]
  simp only [map_add, map_smul, smul_eq_mul, hI, hS]

/-- The Haar average of a squared effect with two matrix insertions. The
swap coefficient now multiplies the product of the two input traces. -/
theorem mixerHaarTraceSandwich_exact {n : ℕ} (hn : 4 < n)
    (F ρ σ : Matrix (Fin n) (Fin n) ℂ) :
    let d : ℂ := n
    let tr := Matrix.trace F
    let tr₂ := Matrix.trace (F * F)
    let a := (d * tr ^ 2 - tr₂) / (d * (d ^ 2 - 1))
    let b := (d * tr₂ - tr ^ 2) / (d * (d ^ 2 - 1))
    (∫ u : LevelMixer n,
      Matrix.trace ((u.valᴴ * F * u.val) * ρ * ((u.valᴴ * F * u.val) * σ))
      ∂levelMixerHaar n) = a * Matrix.trace (ρ * σ) + b * (Matrix.trace ρ * Matrix.trace σ) := by
  simpa only [pow_two (Matrix.trace F)] using mixerHaarMixedTraceSandwich_exact hn F F ρ σ

private theorem trace_mul_conjTranspose_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) : Matrix.trace (X * Xᴴ) = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two, Complex.ofReal_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The Hilbert–Schmidt moment after one drawn contact column, for any
incoming matrix. In particular the swap term vanishes on traceless input. -/
theorem mixerHaarContactPurity_exact {n m : ℕ} (hn : 4 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    let F := Aᴴ * A
    let d : ℂ := n
    let tr := Matrix.trace F
    let tr₂ := Matrix.trace (F * F)
    let a := (d * tr ^ 2 - tr₂) / (d * (d ^ 2 - 1))
    let b := (d * tr₂ - tr ^ 2) / (d * (d ^ 2 - 1))
    ((∫ u : LevelMixer n, ‖(A * u.val) * ρ * (A * u.val)ᴴ‖ ^ 2 ∂levelMixerHaar n : ℝ) : ℂ) =
      a * (‖ρ‖ ^ 2 : ℝ) + b * (‖Matrix.trace ρ‖ ^ 2 : ℝ) := by
  let F := Aᴴ * A
  have hpoint (u : LevelMixer n) :
      Matrix.trace (((A * u.val) * ρ * (A * u.val)ᴴ) * ((A * u.val) * ρ * (A * u.val)ᴴ)ᴴ) =
        Matrix.trace ((u.valᴴ * F * u.val) * ρ * ((u.valᴴ * F * u.val) * ρᴴ)) := by
    let B := A * u.val
    have hB : Bᴴ * B = u.valᴴ * F * u.val := by
      change (A * u.val)ᴴ * (A * u.val) = _
      simp only [Matrix.conjTranspose_mul, F, Matrix.mul_assoc]
    have hstar : (B * ρ * Bᴴ)ᴴ = B * (ρᴴ * Bᴴ) := calc
      _ = Bᴴᴴ * (B * ρ)ᴴ := Matrix.conjTranspose_mul _ _
      _ = _ := congrArg₂ (· * ·) (Matrix.conjTranspose_conjTranspose B) (Matrix.conjTranspose_mul B ρ)
    change Matrix.trace ((B * ρ * Bᴴ) * (B * ρ * Bᴴ)ᴴ) = _
    rw [← hB, hstar,
      show B * ρ * Bᴴ * (B * (ρᴴ * Bᴴ)) = B * (ρ * Bᴴ * B * ρᴴ * Bᴴ)
        by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    rw [show ρ * Bᴴ * B * ρᴴ * Bᴴ * B = (ρ * (Bᴴ * B) * ρᴴ) * (Bᴴ * B)
      by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have htrace : ((‖Matrix.trace ρ‖ ^ 2 : ℝ) : ℂ) = Matrix.trace ρ * Matrix.trace ρᴴ := by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← integral_complex_ofReal]
  simp_rw [← trace_mul_conjTranspose_eq_norm_sq, hpoint, htrace]
  exact mixerHaarTraceSandwich_exact hn F ρ ρᴴ

/-- Correlated contact columns at a common source use the same Haar draw.
The scalar trace of the centered input removes the swap term. -/
theorem mixerHaarCenteredContactCross_exact {n m : ℕ} (hn : 4 < n)
    (A B : Matrix (Fin m) (Fin n) ℂ) (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : Matrix.trace ρ = 0) :
    let d : ℂ := n
    let cross := Matrix.trace (Bᴴ * A) * Matrix.trace (Aᴴ * B)
    let overlap := Matrix.trace ((A * Aᴴ) * (B * Bᴴ))
    let Z (u : LevelMixer n) := (A * u.val) * ρ * (A * u.val)ᴴ
    let W (u : LevelMixer n) := (B * u.val) * σ * (B * u.val)ᴴ
    (∫ u : LevelMixer n, Matrix.trace (Z u * (W u)ᴴ) ∂levelMixerHaar n) =
      ((cross - overlap / d) / (d ^ 2 - 1)) * Matrix.trace (ρ * σᴴ) := by
  let F := Bᴴ * A
  let G := Aᴴ * B
  have hpoint (u : LevelMixer n) :
      Matrix.trace (((A * u.val) * ρ * (A * u.val)ᴴ) * ((B * u.val) * σ * (B * u.val)ᴴ)ᴴ) =
        Matrix.trace ((u.valᴴ * F * u.val) * ρ * ((u.valᴴ * G * u.val) * σᴴ)) := by
    let V := A * u.val
    let W := B * u.val
    have hV : Wᴴ * V = u.valᴴ * F * u.val := by
      change (B * u.val)ᴴ * (A * u.val) = _
      simp only [Matrix.conjTranspose_mul, F, Matrix.mul_assoc]
    have hW : Vᴴ * W = u.valᴴ * G * u.val := by
      change (A * u.val)ᴴ * (B * u.val) = _
      simp only [Matrix.conjTranspose_mul, G, Matrix.mul_assoc]
    have hstar : (W * σ * Wᴴ)ᴴ = W * (σᴴ * Wᴴ) := calc
      _ = Wᴴᴴ * (W * σ)ᴴ := Matrix.conjTranspose_mul _ _
      _ = _ := congrArg₂ (· * ·) (Matrix.conjTranspose_conjTranspose W) (Matrix.conjTranspose_mul W σ)
    change Matrix.trace ((V * ρ * Vᴴ) * (W * σ * Wᴴ)ᴴ) = _
    rw [← hV, ← hW, hstar,
      show V * ρ * Vᴴ * (W * (σᴴ * Wᴴ)) = V * (ρ * Vᴴ * W * σᴴ * Wᴴ)
        by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    rw [show ρ * Vᴴ * W * σᴴ * Wᴴ * V = (ρ * (Vᴴ * W) * σᴴ) * (Wᴴ * V)
      by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hoverlap : Matrix.trace (F * G) = Matrix.trace ((A * Aᴴ) * (B * Bᴴ)) := by
    change Matrix.trace ((Bᴴ * A) * (Aᴴ * B)) = _
    rw [show Bᴴ * A * (Aᴴ * B) = Bᴴ * ((A * Aᴴ) * B) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp_rw [hpoint]
  rw [mixerHaarMixedTraceSandwich_exact hn F G ρ σᴴ, hρ, zero_mul, mul_zero, add_zero, hoverlap]
  have hd : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₂ : (n : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith))
  apply congrArg (fun c : ℂ => c * Matrix.trace (ρ * σᴴ))
  field_simp [hd, hd₂]
  rfl

private theorem trace_sum_pairs {r : Type*} [Fintype r] {E : Type*} [Fintype E]
    (X : E → Matrix r r ℂ) :
    Matrix.trace ((∑ e, X e) * (∑ e, X e)ᴴ) =
      ∑ e, ∑ f, Matrix.trace (X e * (X f)ᴴ) := by
  simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_comm

/-- The centered sum at one source has a diagonal Hilbert–Schmidt
contribution and subtracts a nonnegative tensor norm. This identity
keeps the correlations caused by reusing the mixer across its edges. -/
theorem mixerHaarCenteredContactSum_exact {n m : ℕ} (hn : 4 < n)
    {E : Type*} [Fintype E]
    (A : E → Matrix (Fin m) (Fin n) ℂ) (Y : E → Matrix (Fin n) (Fin n) ℂ)
    (hcenter : ∀ e, Matrix.trace (Y e) = 0)
    (horth : ∀ e f, e ≠ f → Matrix.trace ((A f)ᴴ * A e) = 0) :
    let d : ℂ := n
    let Z (e : E) (u : LevelMixer n) := (A e * u.val) * Y e * (A e * u.val)ᴴ
    let R (e : E) := A e * (A e)ᴴ
    ((∫ u : LevelMixer n, ‖∑ e, Z e u‖ ^ 2 ∂levelMixerHaar n : ℝ) : ℂ) =
      ((∑ e, ((‖Matrix.trace ((A e)ᴴ * A e)‖ ^ 2 : ℝ) : ℂ) * (‖Y e‖ ^ 2 : ℝ)) -
        ((‖∑ e, Y e ⊗ₖ R e‖ ^ 2 : ℝ) : ℂ) / d) / (d ^ 2 - 1) := by
  let d : ℂ := n
  let Z (e : E) (u : LevelMixer n) := (A e * u.val) * Y e * (A e * u.val)ᴴ
  let R (e : E) := A e * (A e)ᴴ
  let C (e f : E) := Matrix.trace ((A f)ᴴ * A e) * Matrix.trace ((A e)ᴴ * A f)
  let g (e f : E) := Matrix.trace (Y e * (Y f)ᴴ)
  let overlap (e f : E) := Matrix.trace (R e * R f)
  have hcont (e : E) : Continuous (Z e) := by
    let B (u : LevelMixer n) := A e * u.val
    have hB : Continuous B := continuous_const.matrix_mul continuous_subtype_val
    exact (hB.matrix_mul continuous_const).matrix_mul hB.matrix_conjTranspose
  have hint (e f : E) : Integrable (fun u => Matrix.trace (Z e u * (Z f u)ᴴ)) (levelMixerHaar n) :=
    ((hcont e).matrix_mul (hcont f).matrix_conjTranspose).matrix_trace.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hdiag : (∑ e, ∑ f, C e f * g e f) =
      ∑ e, ((‖Matrix.trace ((A e)ᴴ * A e)‖ ^ 2 : ℝ) : ℂ) * (‖Y e‖ ^ 2 : ℝ) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e (fun f _ hfe => by
      change Matrix.trace ((A f)ᴴ * A e) * Matrix.trace ((A e)ᴴ * A f) * g e f = 0
      rw [horth e f hfe.symm, zero_mul, zero_mul]) (fun he => (he (Finset.mem_univ _)).elim)]
    apply congrArg₂ (· * ·) _ (trace_mul_conjTranspose_eq_norm_sq (Y e))
    have hF : (((A e)ᴴ * A e)ᴴ) = (A e)ᴴ * A e := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    change Matrix.trace ((A e)ᴴ * A e) * Matrix.trace ((A e)ᴴ * A e) = _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      ← Matrix.trace_conjTranspose, hF]
  have hgram : (∑ e, ∑ f, g e f * overlap e f) = ((‖∑ e, Y e ⊗ₖ R e‖ ^ 2 : ℝ) : ℂ) := by
    rw [← trace_mul_conjTranspose_eq_norm_sq, trace_sum_pairs]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => ?_))
    have hR : (R f)ᴴ = R f := by
      change (A f * (A f)ᴴ)ᴴ = A f * (A f)ᴴ
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hR]
  change ((∫ u : LevelMixer n, ‖∑ e, Z e u‖ ^ 2 ∂levelMixerHaar n : ℝ) : ℂ) =
    ((∑ e, ((‖Matrix.trace ((A e)ᴴ * A e)‖ ^ 2 : ℝ) : ℂ) * (‖Y e‖ ^ 2 : ℝ)) -
      ((‖∑ e, Y e ⊗ₖ R e‖ ^ 2 : ℝ) : ℂ) / d) / (d ^ 2 - 1)
  rw [← hdiag, ← hgram, ← integral_complex_ofReal]
  calc
    _ = ∫ u : LevelMixer n, ∑ e, ∑ f, Matrix.trace (Z e u * (Z f u)ᴴ) ∂levelMixerHaar n := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      change ((‖∑ e, Z e u‖ ^ 2 : ℝ) : ℂ) = ∑ e, ∑ f, Matrix.trace (Z e u * (Z f u)ᴴ)
      rw [← trace_mul_conjTranspose_eq_norm_sq, trace_sum_pairs]
    _ = ∑ e, ∑ f, ∫ u : LevelMixer n, Matrix.trace (Z e u * (Z f u)ᴴ) ∂levelMixerHaar n := by
      rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun f _ => hint e f))]
      exact Finset.sum_congr rfl (fun e _ => integral_finsetSum _ (fun f _ => hint e f))
    _ = ∑ e, ∑ f, (C e f * g e f - g e f * overlap e f / d) / (d ^ 2 - 1) := by
      refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun f _ => ?_))
      have h := mixerHaarCenteredContactCross_exact hn (A e) (A f) (Y e) (Y f) (hcenter e)
      change (∫ u : LevelMixer n, Matrix.trace (Z e u * (Z f u)ᴴ) ∂levelMixerHaar n) =
        (C e f - overlap e f / d) / (d ^ 2 - 1) * g e f at h
      rw [h]
      ring
    _ = _ := by simp only [← Finset.sum_div, Finset.sum_sub_distrib]

/-- The conditional centered second moment at one source in Volume V.
The diagonal coefficient is expressed in terms of the actual numerical
word probabilities `p`. -/
theorem mixerHaarCenteredContactSum_le {n m : ℕ} (hn : 4 < n)
    {E : Type*} [Fintype E]
    (A : E → Matrix (Fin m) (Fin n) ℂ) (Y : E → Matrix (Fin n) (Fin n) ℂ)
    (hcenter : ∀ e, Matrix.trace (Y e) = 0)
    (horth : ∀ e f, e ≠ f → Matrix.trace ((A f)ᴴ * A e) = 0) :
    let d : ℝ := n
    let Z (e : E) (u : LevelMixer n) := (A e * u.val) * Y e * (A e * u.val)ᴴ
    let p (e : E) := (Matrix.trace ((A e)ᴴ * A e)).re / d
    (∫ u : LevelMixer n, ‖∑ e, Z e u‖ ^ 2 ∂levelMixerHaar n) ≤
      d ^ 2 / (d ^ 2 - 1) * ∑ e, p e ^ 2 * ‖Y e‖ ^ 2 := by
  let d : ℝ := n
  let Z (e : E) (u : LevelMixer n) := (A e * u.val) * Y e * (A e * u.val)ᴴ
  let R (e : E) := A e * (A e)ᴴ
  let p (e : E) := (Matrix.trace ((A e)ᴴ * A e)).re / d
  have hd : 1 < d := by
    change 1 < (n : ℝ)
    exact_mod_cast (show 1 < n by omega)
  have hden : 0 < d ^ 2 - 1 := by nlinarith
  have hexact : (∫ u : LevelMixer n, ‖∑ e, Z e u‖ ^ 2 ∂levelMixerHaar n) =
      ((∑ e, ‖Matrix.trace ((A e)ᴴ * A e)‖ ^ 2 * ‖Y e‖ ^ 2) -
        ‖∑ e, Y e ⊗ₖ R e‖ ^ 2 / d) / (d ^ 2 - 1) := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [Complex.ofReal_pow, Complex.ofReal_natCast, d] using
      mixerHaarCenteredContactSum_exact hn A Y hcenter horth
  change (∫ u : LevelMixer n, ‖∑ e, Z e u‖ ^ 2 ∂levelMixerHaar n) ≤
    d ^ 2 / (d ^ 2 - 1) * ∑ e, p e ^ 2 * ‖Y e‖ ^ 2
  rw [hexact]
  refine (div_le_div_of_nonneg_right (sub_le_self _ (div_nonneg (sq_nonneg _) (by linarith)))
    hden.le).trans_eq ?_
  rw [div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have htrace : ‖Matrix.trace ((A e)ᴴ * A e)‖ = (Matrix.trace ((A e)ᴴ * A e)).re := by
    rw [Matrix.trace_mul_comm, trace_mul_conjTranspose_eq_norm_sq, Complex.norm_real,
      Complex.ofReal_re, Real.norm_of_nonneg (sq_nonneg _)]
  rw [htrace]
  dsimp only [p]
  field_simp [show d ≠ 0 by linarith]

end QG.Scalar.Microscopic
