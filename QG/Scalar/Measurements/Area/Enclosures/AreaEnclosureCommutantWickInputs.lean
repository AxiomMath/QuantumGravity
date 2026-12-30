import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantTensorBounds
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickSector

/-! The contraction estimates in the original ordered Wick input coordinates. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private screenAmp screenAmp_valid screenAmp_pair from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock
open private AmbientSector sectorRep sectorInner_rep from QG.Boson.Completion
open private orderedPoint orderedPoint_inner ambientWave_rep sectorRep_sum sectorRep_smul
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private integralNorm from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickPairing
open private waveMemLp_of_spin from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickCoefficients

variable {ι : Type} [Fintype ι] {K : Hilbert} {hbar : ℝ}

private theorem orderedSum_modeNorm {n : ℕ} (c : ι → ℂ) (a : ι → Fin n → Amp)
    (ha : ∀ i j, Amplitude (a i j)) :
    enclosureModeNorm (fun p σ => ∑ i, c i * productSector (a i) p σ) =
      ‖∑ i, c i • orderedPoint (a i) (ha i)‖ := by
  let W : Sector n := fun p σ => ∑ i, c i * productSector (a i) p σ
  let v : AmbientSector n := ∑ i, c i • orderedPoint (a i) (ha i)
  have hv : sectorRep v =ᵐ[volume] W := by
    refine (sectorRep_sum _ _).trans ?_
    have he (i : ι) : sectorRep (c i • orderedPoint (a i) (ha i)) =ᵐ[volume]
        (c i • productSector (a i)) := by
      refine (sectorRep_smul _ _).trans ?_
      exact (ambientWave_rep _ _).mono fun p hp => by
        change c i • sectorRep (orderedPoint (a i) (ha i)) p = c i • productSector (a i) p
        exact congrArg (c i • ·) hp
    filter_upwards [ae_all_iff.mpr he] with p hp
    funext σ
    simp only [Pi.smul_apply, Finset.sum_apply, W, hp, smul_eq_mul]
  have hW : MemLp (fun x : Modes n => W x.1 x.2) 2 (dm n) :=
    waveMemLp_of_spin fun σ => memLp_finsetSum _ fun i _ => (product_mem (ha i) σ).const_mul _
  change Real.sqrt (∫ p : Modes n, ‖W p.1 p.2‖ ^ 2 ∂dm n) = ‖v‖
  rw [dm, integral_prod _ (hW.integrable_norm_pow (by decide))]
  have hE : (sectorInner W W).re = ∫ p : Shell n, ∑ σ, ‖W p σ‖ ^ 2 := by
    simp only [sectorInner, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_sum, integral_complex_ofReal, Complex.ofReal_re]
  simp only [integral_count]
  rw [← hE, ← sectorInner_congr hv hv, sectorInner_rep]
  change Real.sqrt (RCLike.re ⟪v,v⟫_ℂ) = ‖v‖
  rw [inner_self_eq_norm_sq (𝕜 := ℂ),
    Real.sqrt_sq (norm_nonneg _)]

private theorem orderedSum_eq_tensorNorm {n : ℕ} (c : ι → ℂ) (a : ι → Fin n → Amp)
    (ha : ∀ i j, Amplitude (a i j)) (v : ι → Fin n → dialScreen)
    (hGram : ∀ i i' j, pairAmp (a i j) (a i' j) = ⟪v i j,v i' j⟫_ℂ) :
    enclosureModeNorm (fun p σ => ∑ i, c i * productSector (a i) p σ) =
      ‖∑ i, c i • dialTensorPoint n (v i)‖ := by
  rw [orderedSum_modeNorm c a ha]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  congr 1
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    orderedPoint_inner, dialTensorPoint_inner, hGram]

private theorem pureTensor_sum_eq_FockNorm (F : Fock K hbar) (n : ℕ)
    (c : ι → ℂ) (r : ι → dialScreen) :
    ‖∑ i, (c i / (Real.sqrt n.factorial : ℂ)) • dialTensorPoint n (fun _ => r i)‖ =
      ‖∑ i, c i • screenExpOccupation F n (r i)‖ := by
  have hD : (Real.sqrt n.factorial : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n)).ne'
  have hSq : (Real.sqrt n.factorial : ℂ) ^ 2 = (n.factorial : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  congr 1
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    screenExpOccupation_inner, dialTensorPoint_inner, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, map_div₀, Complex.conj_ofReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hSq]
  field_simp

/-- A pair of contractions gives the split-input bound on the exact
product-mode measure of the ordinary physical Fock space. The retained
amplitude may be replaced by any representative family with the same
one-particle Gram, including the conjugated left family. -/
theorem coherentWick_split_input (F : Fock K hbar) (u m : ℕ)
    (c : ι → ℂ) (a q r : ι → dialScreen) (l : ι → Amp)
    (hl : ∀ i, Amplitude (l i)) (hGram : ∀ i j, pairAmp (l i) (l j) = ⟪q i,q j⟫_ℂ)
    (P T : dialScreen →L[ℂ] dialScreen) (hP : ‖P‖ ≤ 1) (hT : ‖T‖ ≤ 1)
    (ha : ∀ i, P (r i) = a i) (hq : ∀ i, T (r i) = q i) :
    enclosureModeNorm (enclosureWickMixed u m Finset.univ c l (screenAmp ∘ a)) ≤
      ‖∑ i, c i • screenExpOccupation F (u+m) (r i)‖ := by
  let g (i : ι) := Fin.append (fun _ : Fin u => l i) (fun _ : Fin m => screenAmp (a i))
  let A : Fin (u+m) → dialScreen →L[ℂ] dialScreen :=
    Fin.append (fun _ : Fin u => T) (fun _ : Fin m => P)
  have hA (j : Fin (u+m)) : ‖A j‖ ≤ 1 :=
    Fin.addCases (motive := fun j => ‖A j‖ ≤ 1)
      (fun j => by simpa only [A, Fin.append_left] using hT)
      (fun j => by simpa only [A, Fin.append_right] using hP) j
  have hg (i : ι) (j : Fin (u+m)) : Amplitude (g i j) :=
    Fin.addCases (motive := fun j => Amplitude (g i j))
      (fun j => by simpa only [g, Fin.append_left] using hl i)
      (fun j => by simpa only [g, Fin.append_right] using screenAmp_valid (a i)) j
  have hG (i i' : ι) (j : Fin (u+m)) :
      pairAmp (g i j) (g i' j) = ⟪A j (r i), A j (r i')⟫_ℂ :=
    Fin.addCases (motive := fun j => pairAmp (g i j) (g i' j) = ⟪A j (r i), A j (r i')⟫_ℂ)
      (fun j => by simpa only [g, A, Fin.append_left, hq] using hGram i i')
      (fun j => by simpa only [g, A, Fin.append_right, ha] using screenAmp_pair (a i) (a i')) j
  change enclosureModeNorm (fun p σ =>
    ∑ i, (c i / (Real.sqrt (u+m).factorial : ℂ)) * productSector (g i) p σ) ≤ _
  rw [orderedSum_eq_tensorNorm _ g hg _ hG, ← pureTensor_sum_eq_FockNorm]
  exact dialTensorPoint_sum_contract (u+m) A hA (fun i _ => r i) _

end QG.Scalar.Laboratory.Enlargement
