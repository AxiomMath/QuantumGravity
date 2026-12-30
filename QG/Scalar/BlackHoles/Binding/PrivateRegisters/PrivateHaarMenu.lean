import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateHaarTail
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateModeNet

/-! A simultaneous Haar compression for a finite menu of positive contractions. -/

noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators Classical ENNReal ComplexConjugate ComplexOrder InnerProductSpace

namespace QG.Scalar.Binding.PrivateHaarMenu

open QG.Scalar.Microscopic
open private residenceAction residenceEnergy from QG.Scalar.BlackHoles.Microscopic.Residence.HaarBasisResidence
open private haarLogicalEffect_eq_energy from QG.Scalar.BlackHoles.Microscopic.Residence.HaarLogicalResidence

private def coordinateInclusion {d D : ℕ} (hD : d ≤ D) :
    EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D) := by
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  let B := EuclideanSpace.basisFun (Fin D) ℂ
  let e := Fin.castLEEmb hD
  let f := b.toBasis.constr ℂ (B ∘ e)
  have he : f ∘ b.toBasis = B ∘ e := by
    funext j
    exact b.toBasis.constr_basis ℂ (B ∘ e) j
  have hf : Orthonormal ℂ (f ∘ b.toBasis) := by
    rw [he]
    exact B.orthonormal.comp e e.injective
  exact f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal hf

/-- One Haar compression controls all the effects on all unit inputs at the stated budget. -/
theorem exists_iso {d D : ℕ} (hd : 0 < d) (hD : d ≤ D) {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin D) (Fin D) ℂ) (hA : ∀ i, (A i).PosSemidef)
    (hI : ∀ i, (1 - A i).PosSemidef) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hbudget : (Fintype.card ι : ℝ) * 9 ^ (2 * d) *
      (2 * Real.exp (-(D : ℝ) * ε ^ 2 / 256)) < 1) :
    ∃ V : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D),
      ∀ i v, ‖v‖ = 1 →
        |(⟪V v, Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (A i) (V v)⟫_ℂ).re -
          (A i).trace.re / (D : ℝ)| ≤ ε := by
  let E := EuclideanSpace ℂ (Fin d)
  let J := coordinateInclusion hD
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : Module.finrank ℝ E = 2 * d := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    simp [E]
  obtain ⟨S, hcard, hnorm, hnet⟩ := PrivateModeNet.exists_net E 4 (by norm_num)
  have hcard' : S.card ≤ 9 ^ (2 * d) := by simpa only [hdim] using hcard
  let μ (i : ι) := (A i).trace.re / (D : ℝ)
  let p := 2 * Real.exp (-(D : ℝ) * ε ^ 2 / 256)
  let bad (j : ι × ↥S) : Set (LevelMixer D) :=
    {u | ε / 2 < |haarLogicalEffect (A j.1) u (J j.2.val) - μ j.1|}
  have hbad (j : ι × ↥S) : levelMixerHaar D (bad j) ≤ ENNReal.ofReal p := by
    have hz : ‖J j.2.val‖ = 1 := (J.norm_map _).trans (hnorm _ j.2.property)
    have h := PrivateHaarTail.tail (A j.1) (hA j.1) (hI j.1) (J j.2.val) hz
      (ε := ε / 2) (by positivity) (by linarith)
    rw [show -(D : ℝ) * (ε / 2) ^ 2 / 64 = -(D : ℝ) * ε ^ 2 / 256 by ring] at h
    exact h
  have hindex : Fintype.card (ι × ↥S) ≤ Fintype.card ι * 9 ^ (2 * d) := by
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul_left _ hcard'
  have hbudget' : (Fintype.card (ι × ↥S) : ℝ) * p < 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hindex) (by positivity : 0 ≤ p)).trans_lt hbudget
  have hsmall : levelMixerHaar D (⋃ j, bad j) < 1 := by
    calc
      _ ≤ ∑' j, levelMixerHaar D (bad j) := measure_iUnion_le _
      _ ≤ ∑' _ : ι × ↥S, ENNReal.ofReal p := ENNReal.tsum_le_tsum hbad
      _ = (Fintype.card (ι × ↥S) : ℝ≥0∞) * ENNReal.ofReal p := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal ((Fintype.card (ι × ↥S) : ℝ) * p) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hbudget'
  obtain ⟨u, hu⟩ : ∃ u : LevelMixer D, u ∉ ⋃ j, bad j := by
    by_contra! h
    rw [Set.eq_univ_of_forall h, measure_univ] at hsmall
    exact (lt_irrefl _ hsmall)
  let V := (residenceAction u).toLinearIsometry.comp J
  let W := V.toContinuousLinearMap
  refine ⟨V, ?_⟩
  intro i
  let M := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (A i)
  let C := W.adjoint ∘L (M ∘L W)
  let T : E →L[ℂ] E := C - (μ i : ℂ) • 1
  have hM : M.adjoint = M := by
    change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin D) (A i)) = _
    rw [← map_star, (hA i).1.star_eq]
  have hC : IsSelfAdjoint C := ContinuousLinearMap.isSelfAdjoint_iff'.2 (by
    simp only [C, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hM,
      ContinuousLinearMap.comp_assoc])
  have hT : IsSelfAdjoint T := hC.sub (by
    change star ((μ i : ℂ) • (1 : E →L[ℂ] E)) = _
    rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal])
  have hvalue (v : E) (hv : ‖v‖ = 1) :
      (⟪v, T v⟫_ℂ).re = (⟪V v, M (V v)⟫_ℂ).re - μ i := by
    change (⟪v, (C - (μ i : ℂ) • 1) v⟫_ℂ).re = _
    rw [_root_.sub_apply, inner_sub_right, Complex.sub_re]
    congr 1
    · change (⟪v, W.adjoint (M (W v))⟫_ℂ).re = _
      rw [W.adjoint_inner_right]
      rfl
    · rw [_root_.smul_apply, one_apply_eq_self, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hv]
      simp
  have hcost (v : E) (hv : v ∈ S) : |(⟪v, T v⟫_ℂ).re| ≤ ε / 2 := by
    rw [hvalue v (hnorm v hv)]
    apply le_of_not_gt
    intro h
    apply hu
    refine mem_iUnion.mpr ⟨(i, ⟨v, hv⟩), ?_⟩
    change ε / 2 < |haarLogicalEffect (A i) u (J v) - μ i|
    rw [haarLogicalEffect_eq_energy]
    exact h
  have hnormT : ‖T‖ ≤ ε := by
    have hbound := PrivateModeNet.bound T hT hnorm hnet hcost
    linarith
  intro v hv
  change |(⟪V v, M (V v)⟫_ℂ).re - μ i| ≤ ε
  rw [← hvalue v hv]
  calc
    _ ≤ ‖v‖ * ‖T v‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖T‖ := by
      rw [hv, one_mul]
      simpa only [hv, mul_one] using T.le_opNorm v
    _ ≤ _ := hnormT

end QG.Scalar.Binding.PrivateHaarMenu
