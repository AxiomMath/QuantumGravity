import QG.Scalar.BlackHoles.Records.Memory.Schmidt

/-! Entropy of a binary mixture on a finite-dimensional carrier. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.Witness QG.Recognition

variable {H : Hilbert}

private theorem weightedNorm (x : H.E) {t : ℝ} (ht : 0 ≤ t) :
    ‖(Real.sqrt t : ℂ) • x‖ ^ 2 = t * ‖x‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt ht]

private theorem weightedEv (x : H.E) (T : Op H) {t : ℝ} (ht : 0 ≤ t) :
    ev ((Real.sqrt t : ℂ) • x) T = (t : ℂ) * ev x T := by
  unfold ev
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]

/-- Reading the purifying label in its basis has entropy at least that of the ensemble state. -/
theorem entropy_le_squares [FiniteDimensional ℂ H.E] {ι : Type} [Fintype ι]
    (τ : State H) (w : ι → H.E)
    (hw : ∀ T : Op H, τ.read T = ∑ i, ev (w i) T) :
    entropy τ ≤ ∑ i, entropyWeight (‖w i‖ ^ 2) := by
  let b : OrthonormalBasis ι ℂ (Register ι).E := EuclideanSpace.basisFun ι ℂ
  let : FiniteDimensional ℂ (Register ι).E := b.toBasis.finiteDimensional_of_finite
  obtain ⟨L, ⟨J⟩⟩ := hasSplit (Register ι) H
  let v : L.E := ∑ i, J.pair (b i) (w i)
  have hslice (i : ι) : schmidtSlice J v (b i) = w i := by
    simp only [schmidtSlice, v, map_sum]
    change (∑ j, (pairWith (swapLegs J) (b i)).adjoint ((swapLegs J).pair (w j) (b j))) = w i
    simp only [pairWith_adjoint, b.inner_eq_ite, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hvread (T : Op H) : ev v (J.right.pull T) = τ.read T := by
    rw [schmidtSlice_read J b v, hw]
    simp only [hslice]
  have hv : ‖v‖ = 1 := by
    have hsq : ((‖v‖ ^ 2 : ℝ) : ℂ) = 1 := by
      simpa only [J.right.total, ev, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, readOne] using hvread (1 : Op H)
    have hsq' : ‖v‖ ^ 2 = (1 : ℝ) := by exact_mod_cast hsq
    nlinarith [norm_nonneg v]
  let ω : State L := Density.pure v hv
  have hω (T : Op L) : ω.read T = ev v T := pureRead (H := L) v hv T
  obtain ⟨a, ha⟩ := channelState J.left ω
  have hra : Reduced J.left.pull ω a := fun T => (ha T).symm
  have hrt : Reduced J.right.pull ω τ := fun T => (hvread T).symm.trans (hω _).symm
  have hprob (i : ι) : basisProb a b i = ‖w i‖ ^ 2 := by
    rw [basisProb, hra, hω, ← schmidtSlice_inner, hslice, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← pure_entropy_eq J ⟨v, hv, hω⟩ hra hrt]
  simpa only [hprob] using entropy_le_measurement (finiteEntropy a) b

variable [FiniteDimensional ℂ H.E]

/-- The weighted spectral squares, indexed separately by the two mixture branches. -/
theorem finiteBinarySquares (ρ σ : State H) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : Sum (Fin (Module.finrank ℂ H.E)) (Fin (Module.finrank ℂ H.E)) → H.E,
      (∑ i, ‖w i‖ ^ 2) = 1 ∧
      (∀ T : Op H, (∑ i, ev (w i) T) = ((1 - p : ℝ) : ℂ) * ρ.read T + (p : ℂ) * σ.read T) ∧
      ((∑ i, entropyWeight (‖w i‖ ^ 2)) =
        p * entropy σ + (1 - p) * entropy ρ + (entropyWeight p + entropyWeight (1 - p))) ∧
      (∀ T : Op H, (∑ i, ev (w (.inl i)) T) = ((1 - p : ℝ) : ℂ) * ρ.read T ∧
        (∑ i, ev (w (.inr i)) T) = (p : ℂ) * σ.read T) ∧
      (∀ i j, i ≠ j → ⟪w (.inl i), w (.inl j)⟫_ℂ = 0 ∧ ⟪w (.inr i), w (.inr j)⟫_ℂ = 0) := by
  obtain ⟨a, r, hr, hrm, hrr⟩ := finiteSpectral ρ
  obtain ⟨b, s, hs, hsm, hsr⟩ := finiteSpectral σ
  let q := 1 - p
  have hq : 0 ≤ q := sub_nonneg.mpr hp.2
  let w : Sum (Fin (Module.finrank ℂ H.E)) (Fin (Module.finrank ℂ H.E)) → H.E :=
    Sum.elim (fun i => (Real.sqrt (q * r i) : ℂ) • a i)
      (fun i => (Real.sqrt (p * s i) : ℂ) • b i)
  have hw₀ (i : Fin (Module.finrank ℂ H.E)) : ‖w (.inl i)‖ ^ 2 = q * r i := by
    change ‖(Real.sqrt (q * r i) : ℂ) • a i‖ ^ 2 = q * r i
    rw [weightedNorm (a i) (mul_nonneg hq (hr i)), a.norm_eq_one, one_pow, mul_one]
  have hw₁ (i : Fin (Module.finrank ℂ H.E)) : ‖w (.inr i)‖ ^ 2 = p * s i := by
    change ‖(Real.sqrt (p * s i) : ℂ) • b i‖ ^ 2 = p * s i
    rw [weightedNorm (b i) (mul_nonneg hp.1 (hs i)), b.norm_eq_one, one_pow, mul_one]
  have hbranches (T : Op H) : (∑ i, ev (w (.inl i)) T) = (q : ℂ) * ρ.read T ∧
      (∑ i, ev (w (.inr i)) T) = (p : ℂ) * σ.read T := by
    rw [hrr T, hsr T, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_congr rfl fun i _ => ?_
      change ev ((Real.sqrt (q * r i) : ℂ) • a i) T =
        (q : ℂ) * ((r i : ℂ) * ev (a i) T)
      rw [weightedEv (a i) T (mul_nonneg hq (hr i)), Complex.ofReal_mul, mul_assoc]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change ev ((Real.sqrt (p * s i) : ℂ) • b i) T =
        (p : ℂ) * ((s i : ℂ) * ev (b i) T)
      rw [weightedEv (b i) T (mul_nonneg hp.1 (hs i)), Complex.ofReal_mul, mul_assoc]
  refine ⟨w, ?_, ?_, ?_, hbranches, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [hw₀, hw₁, ← Finset.mul_sum, hrm, hsm, mul_one]
    exact sub_add_cancel 1 p
  · intro T
    rw [Fintype.sum_sum_type, (hbranches T).1, (hbranches T).2]
  · rw [Fintype.sum_sum_type]
    simp only [hw₀, hw₁]
    rw [entropyRead_unique (finiteEntropy ρ) (entropy_spectral ρ a r hr hrm hrr),
      entropyRead_unique (finiteEntropy σ) (entropy_spectral σ b s hs hsm hsr)]
    simp only [show entropyWeight = Real.negMulLog from rfl, Real.negMulLog_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hrm, hsm, one_mul]
    change _ = p * _ + q * _ + (_ + _)
    ring
  · intro i j hij
    simp only [w, Sum.elim_inl, Sum.elim_inr, inner_smul_left, inner_smul_right,
      a.inner_eq_zero hij, b.inner_eq_zero hij, mul_zero, and_self]

/-- A binary convex combination of normal state readings is a normal state. -/
theorem binary_mixture (ρ σ : State H) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ τ : State H, ∀ T, τ.read T = ((1 - p : ℝ) : ℂ) * ρ.read T + (p : ℂ) * σ.read T := by
  obtain ⟨w, hm, hw, _⟩ := finiteBinarySquares ρ σ hp
  obtain ⟨v, hv, hread⟩ := countSquares (K := H) (v := w) Summable.of_finite
  rw [tsum_fintype, hm] at hv
  exact ⟨⟨v, hv⟩, fun T => (hread T).tsum_eq.trans ((tsum_fintype _).trans (hw T))⟩

/-- The entropy of a binary mixture exceeds the mean entropy by at most the label entropy. -/
theorem entropy_mixture {ρ σ τ : State H} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ T, τ.read T = ((1 - p : ℝ) : ℂ) * ρ.read T + (p : ℂ) * σ.read T) :
    p * entropy σ + (1 - p) * entropy ρ ≤ entropy τ ∧
    entropy τ ≤ p * entropy σ + (1 - p) * entropy ρ +
      (entropyWeight p + entropyWeight (1 - p)) := by
  constructor
  · obtain ⟨b, t, ht, htm, htr⟩ := finiteSpectral τ
    have hprob (i : Fin (Module.finrank ℂ H.E)) :
        basisProb τ b i = (1 - p) * basisProb ρ b i + p * basisProb σ b i := by
      simp only [basisProb, h, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hpoint (i : Fin (Module.finrank ℂ H.E)) :
        (1 - p) * entropyWeight (basisProb ρ b i) + p * entropyWeight (basisProb σ b i) ≤
          entropyWeight (basisProb τ b i) := by
      rw [hprob]
      exact Real.concaveOn_negMulLog.2 (basisProb_nonneg ρ b i) (basisProb_nonneg σ b i)
        (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel 1 p)
    calc
      _ ≤ p * (∑ i, entropyWeight (basisProb σ b i)) +
          (1 - p) * (∑ i, entropyWeight (basisProb ρ b i)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (entropy_le_measurement (finiteEntropy σ) b) hp.1)
          (mul_le_mul_of_nonneg_left (entropy_le_measurement (finiteEntropy ρ) b) (sub_nonneg.mpr hp.2))
      _ ≤ ∑ i, entropyWeight (basisProb τ b i) := by
        rw [add_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hpoint i
      _ = entropy τ := by
        simp only [basisProb_of_read τ b t htr]
        exact (entropyRead_unique (finiteEntropy τ) (entropy_spectral τ b t ht htm htr)).symm
  · obtain ⟨w, _, hw, he, _⟩ := finiteBinarySquares ρ σ hp
    exact (entropy_le_squares τ w (fun T => (h T).trans (hw T).symm)).trans_eq he

end QG.Scalar.Records
