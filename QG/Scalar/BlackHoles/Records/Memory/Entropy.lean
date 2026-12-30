import QG.Scalar.BlackHoles.Records.Memory.Measurement
import QG.Scalar.BlackHoles.Records.Memory.ClassicalEntropy

/-! The supremum over all orthogonal presentations equals the entropy of the
spectral weights. A common basis measurement then controls entropy differences. -/

noncomputable section
open scoped Classical InnerProductSpace ENNReal
namespace QG.Scalar.Records
open ScalarModel Witness Recognition

variable {H : Hilbert} {ι : Type} [Fintype ι]

private theorem entropyRow (c w : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, 0 < w i)
    (hs : ∑ i, c i ≤ 1) :
    ∑ i, c i * entropyWeight (w i) ≤ entropyWeight (∑ i, c i * w i) := by
  let p := ∑ i, c i * w i
  have hp : 0 ≤ p := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hw i).le
  rcases hp.eq_or_lt with he | ht
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hc i) (hw i).le)).mp he.symm
    have hc0 (i) : c i = 0 :=
      (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_right (hw i).ne'
    simp [hc0, entropyWeight]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (add_entropyWeight_le (hw i).le ht) (hc i)
  simp only [mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  change p + _ ≤ _ * p - p * Real.log p at h
  change _ ≤ entropyWeight p
  unfold entropyWeight at h ⊢
  linarith [mul_le_mul_of_nonneg_right hs hp]

private abbrev Active (σ : State H) := {j : ℕ // σ.vec j ≠ 0}

private def direction (σ : State H) (j : Active σ) : H.E :=
  NormedSpace.normalize (σ.vec j)

private theorem orthogonalDirections {ρ σ : State H} (h : Diagonalizes ρ σ) :
    Orthonormal ℂ (direction σ) := by
  refine ⟨fun j => NormedSpace.norm_normalize j.property, fun i j hij => ?_⟩
  have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  simp only [direction, NormedSpace.normalize, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, h.2 _ _ hne, mul_zero]

private theorem sum_active (σ : State H) [Fintype (Active σ)]
    {M : Type} [AddCommMonoid M] [TopologicalSpace M] [T2Space M]
    (f : H.E → M) (hf : f 0 = 0) :
    ∑' j, f (σ.vec j) = ∑ j : Active σ, f (σ.vec j) := by
  apply HasSum.tsum_eq
  apply (Subtype.val_injective (p := fun j => σ.vec j ≠ 0)).hasSum_iff ?_ |>.mp
  · exact hasSum_fintype _
  · intro j hj
    have hz : σ.vec j = 0 := by
      by_contra hn
      exact hj ⟨⟨j,hn⟩,rfl⟩
    exact (congrArg f hz).trans hf

theorem basisProb_mem (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) (i : ι) :
    basisProb ρ b i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨basisProb_nonneg _ _ _, ?_⟩
  exact (Finset.single_le_sum (fun j _ => basisProb_nonneg ρ b j)
    (Finset.mem_univ i)).trans_eq (basisProb_sum ρ b)

/-- Measuring in a complete orthonormal basis can only increase entropy. -/
theorem entropy_measurement (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) :
    vonNeumann ρ ≤ ENNReal.ofReal (∑ i, entropyWeight (basisProb ρ b i)) := by
  let : FiniteDimensional ℂ H.E := b.toBasis.finiteDimensional_of_finite
  apply iSup_le
  rintro ⟨σ,h⟩
  have ho := orthogonalDirections h
  let := ho.linearIndependent.finite
  let := Fintype.ofFinite (Active σ)
  let c (i : ι) (j : Active σ) := ‖⟪direction σ j,b i⟫_ℂ‖ ^ 2
  let w (j : Active σ) := wt σ j
  have hw (j) : 0 < w j := sq_pos_of_pos (norm_pos_iff.mpr j.property)
  have hle (j) : w j ≤ 1 :=
    (σ.trace_one.summable.le_tsum j.val (fun _ _ => sq_nonneg _)).trans_eq σ.trace_one.tsum_eq
  have he (i) : basisProb ρ b i = ∑ j, c i j * w j := by
    rw [basisProb, h.1, Density.read, sum_active σ (fun x => ⟪x,outer (b i) (b i) x⟫_ℂ)
      (by simp), Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hn : σ.vec j = (‖σ.vec j‖ : ℂ) • direction σ j := by
      rw [Complex.coe_smul, direction, NormedSpace.norm_smul_normalize]
    rw [outer, diagonalSquares, Complex.ofReal_re, norm_inner_symm]
    change _ = _ * ‖σ.vec j‖ ^ 2
    conv_lhs => rw [hn, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), mul_pow, mul_comm]
  have ht (i) : ∑ j, c i j * entropyWeight (w j) ≤ entropyWeight (basisProb ρ b i) := by
    rw [he]
    apply entropyRow _ _ (fun _ => sq_nonneg _) hw
    simpa only [b.norm_eq_one, one_pow] using ho.sum_inner_products_le (s := Finset.univ) (b i)
  have hmass (j) : ∑ i, c i j = 1 := by
    change (∑ i, ‖⟪direction σ j,b i⟫_ℂ‖ ^ 2) = _
    rw [b.sum_sq_norm_inner_left, ho.1, one_pow]
  change (∑' j, ENNReal.ofReal (entropyWeight (‖σ.vec j‖ ^ 2))) ≤ _
  rw [sum_active σ (fun x => ENNReal.ofReal (entropyWeight (‖x‖ ^ 2)))
    (by simp [entropyWeight])]
  change (∑ j, ENNReal.ofReal (entropyWeight (w j))) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => show 0 ≤ entropyWeight (w j) from
    Real.negMulLog_nonneg (hw j).le (hle j))]
  apply ENNReal.ofReal_le_ofReal
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [Finset.sum_comm] at hs
  simpa only [← Finset.sum_mul, hmass, one_mul] using hs

theorem entropy_spectral {n : ℕ} (ρ : State H)
    (b : OrthonormalBasis (Fin n) ℂ H.E) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1)
    (hr : ∀ T : Op H, ρ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ) :
    EntropyRead ρ (∑ i, entropyWeight (p i)) := by
  obtain ⟨σ,_,hσ,he⟩ := diagonalizes_of_basis ρ b p hp ht hr
  have hprob := basisProb_of_read ρ b p hr
  refine ⟨⟨σ,hσ⟩, Finset.sum_nonneg (fun i _ => ?_), le_antisymm ?_ ?_⟩
  · rw [← hprob]
    exact Real.negMulLog_nonneg (basisProb_mem ρ b i).1 (basisProb_mem ρ b i).2
  · simpa only [hprob] using entropy_measurement ρ b
  · rw [← he]
    exact le_iSup (fun s : {s // Diagonalizes ρ s} =>
      ∑' i, ENNReal.ofReal (entropyWeight (wt s.val i))) ⟨σ,hσ⟩

theorem entropyRead_unique {ρ : State H} {s t : ℝ} (hs : EntropyRead ρ s)
    (ht : EntropyRead ρ t) : s = t :=
  (ENNReal.ofReal_eq_ofReal_iff hs.2.1 ht.2.1).mp (hs.2.2.symm.trans ht.2.2)

theorem entropy_le_measurement {ρ : State H} {s : ℝ} (hs : EntropyRead ρ s)
    (b : OrthonormalBasis ι ℂ H.E) :
    s ≤ ∑ i, entropyWeight (basisProb ρ b i) := by
  have hn : 0 ≤ ∑ i, entropyWeight (basisProb ρ b i) :=
    Finset.sum_nonneg fun i _ =>
      Real.negMulLog_nonneg (basisProb_mem ρ b i).1 (basisProb_mem ρ b i).2
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp (hs.2.2.ge.trans (entropy_measurement ρ b))

variable [FiniteDimensional ℂ H.E]

theorem finiteEntropy (ρ : State H) : EntropyRead ρ (entropy ρ) := by
  obtain ⟨b,p,hp,ht,hr⟩ := finiteSpectral ρ
  have h := entropy_spectral ρ b p hp ht hr
  rw [entropy, h.2.2, ENNReal.toReal_ofReal h.2.1]
  exact h

omit [FiniteDimensional ℂ H.E] in
private theorem index_nonempty (ρ : State H) (b : OrthonormalBasis ι ℂ H.E) : Nonempty ι := by
  by_contra! hempty
  have := basisProb_sum ρ b
  simp at this

theorem entropy_le_log_rank {ρ : State H} {s : ℝ} (hs : EntropyRead ρ s) :
    s ≤ Real.log (Module.finrank ℂ H.E) := by
  obtain ⟨b,_⟩ := finiteSpectral ρ
  let := index_nonempty ρ b
  have h := entropy_le_log_card (basisProb ρ b) (basisProb_nonneg ρ b) (basisProb_sum ρ b)
  rw [Fintype.card_fin] at h
  exact (entropy_le_measurement hs b).trans h

private theorem entropy_difference {ρ σ : State H} {s t ε : ℝ}
    (hs : EntropyRead ρ s) (ht : EntropyRead σ t) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hd : ∀ b : OrthonormalBasis (Fin (Module.finrank ℂ H.E)) ℂ H.E,
      ∑ i, |basisProb ρ b i - basisProb σ b i| ≤ ε) :
    s - t ≤ ε * (2 + Real.log (Module.finrank ℂ H.E) - Real.log ε) := by
  obtain ⟨b,p,hp,hn,hr⟩ := finiteSpectral σ
  let := index_nonempty σ b
  have h := classicalEntropyContinuity _ _ (basisProb_mem ρ b) (basisProb_mem σ b) he he1 (hd b)
  simp only [basisProb_of_read σ b p hr, Fintype.card_fin] at h
  rw [entropyRead_unique ht (entropy_spectral σ b p hp hn hr)]
  exact (sub_le_sub (entropy_le_measurement hs b) le_rfl).trans ((le_abs_self _).trans h)

/-- Unhalved distance, natural logarithms and the actual finite carrier. -/
theorem entropy_continuity {ρ σ : State H} {s t ε : ℝ}
    (hs : EntropyRead ρ s) (ht : EntropyRead σ t) (hd : predual ρ σ ≤ ε) (he1 : ε ≤ 1) :
    |s - t| ≤ ε * (2 + Real.log (Module.finrank ℂ H.E) - Real.log ε) := by
  have he := (predualPos ρ σ).trans hd
  apply abs_sub_le_iff.mpr
  exact ⟨entropy_difference hs ht he he1 fun b => (basisProb_dist ρ σ b).trans hd,
    entropy_difference ht hs he he1 fun b => by
      simp_rw [abs_sub_comm (basisProb σ b _) (basisProb ρ b _)]
      exact (basisProb_dist ρ σ b).trans hd⟩

end QG.Scalar.Records
