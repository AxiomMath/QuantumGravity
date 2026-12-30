import QG.Scalar.BlackHoles.Microscopic.Residence.HaarTwoCopy

/-! Mixed Haar covariance for a scalar measurement with a retained
spectator. The two measurement entries use the same contact mixer. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace Kronecker Matrix

namespace QG.Scalar.Evaporation.ScalarContactMoments

open QG.Scalar.Microscopic
open private mixerPairVectorize mixerPairVectorize_inner mixerPairInner_tensor_identity
  mixerPairInner_tensor_swap mixerTensorApply mixerTensorApply_effect mixerTwoCopyTensor_continuous
  from QG.Scalar.BlackHoles.Microscopic.Residence.HaarTwoCopy

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The unreduced scalar matrix entry at one level. `ρ` may be an
off-diagonal block of a state with a retained spectator. -/
def entry (F ρ : Mat n) (u : LevelMixer n) : ℂ :=
  Matrix.trace (u.valᴴ * F * u.val * ρ)

theorem entry_continuous (F ρ : Mat n) : Continuous (entry F ρ) :=
  (((continuous_subtype_val.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val).matrix_mul continuous_const).matrix_trace

/-- The two-copy Haar formula for two different fixed effect entries and
two different fixed density entries. No independence between the entries
is assumed. -/
theorem integral_entry_mul (hn : 2 ≤ n) (F G ρ σ : Mat n) :
    let d : ℂ := n
    let X := Matrix.trace F * Matrix.trace G
    let Y := Matrix.trace (F * G)
    (∫ u, entry F ρ u * entry G σ u ∂levelMixerHaar n) =
      ((d * X - Y) / (d * (d ^ 2 - 1))) * (Matrix.trace ρ * Matrix.trace σ) +
      ((d * Y - X) / (d * (d ^ 2 - 1))) * Matrix.trace (ρ * σ) := by
  let L := innerSL ℂ (mixerPairVectorize (ρ ⊗ₖ σ)ᴴ)
  let v (u : LevelMixer n) :=
    mixerPairVectorize ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * G * u.val))
  have hv (u : LevelMixer n) : v u =
      mixerTensorApply (WithLp.toLp 2 (F ⊗ₖ G)ᵀ.vec) (mixerTwoCopyTensor (u⁻¹).val) :=
    (mixerTensorApply_effect F G u).symm
  have hc : Continuous v := by
    rw [funext hv]
    exact (mixerTensorApply _).continuous.comp
      ((mixerTwoCopyTensor_continuous n).comp continuous_inv)
  have hint : Integrable v (levelMixerHaar n) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (u) : L (v u) = entry F ρ u * entry G σ u := by
    change ⟪mixerPairVectorize (ρ ⊗ₖ σ)ᴴ,
      mixerPairVectorize ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * G * u.val))⟫_ℂ = _
    rw [mixerPairVectorize_inner, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    rfl
  have hId : ⟪mixerPairVectorize (ρ ⊗ₖ σ)ᴴ, QG.Scalar.Records.haarIdentityVector n⟫_ℂ =
      Matrix.trace ρ * Matrix.trace σ := by
    rw [← inner_conj_symm]
    change star ⟪QG.Scalar.Records.haarIdentityVector n,
      WithLp.toLp 2 ((ρ ⊗ₖ σ)ᴴ)ᵀ.vec⟫_ℂ = _
    rw [Matrix.conjTranspose_kronecker, mixerPairInner_tensor_identity]
    simp [Matrix.trace_conjTranspose]
  have hSwap : ⟪mixerPairVectorize (ρ ⊗ₖ σ)ᴴ, QG.Scalar.Records.haarSwapVector n⟫_ℂ =
      Matrix.trace (ρ * σ) := by
    rw [← inner_conj_symm]
    change star ⟪QG.Scalar.Records.haarSwapVector n,
      WithLp.toLp 2 ((ρ ⊗ₖ σ)ᴴ)ᵀ.vec⟫_ℂ = _
    rw [Matrix.conjTranspose_kronecker, mixerPairInner_tensor_swap,
      ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]
    simpa only [star_star] using Matrix.trace_mul_comm σ ρ
  simp_rw [← he]
  rw [L.integral_comp_comm hint]
  change L (∫ u : LevelMixer n,
    WithLp.toLp 2 ((u.valᴴ * F * u.val) ⊗ₖ (u.valᴴ * G * u.val))ᵀ.vec ∂levelMixerHaar n) = _
  rw [mixerHaarTwoCopyTensor_eq_projection hn, mixerProjectedTensor_coefficients hn]
  simp only [L, innerSL_apply_apply, inner_add_right, inner_smul_right, hId, hSwap]

/-- After separating the scalar trace from each effect and density
block, the mixed moment is the product of their original trace
pairings divided by the exact adjoint dimension. -/
theorem integral_entry_mul_of_traceless (hn : 2 ≤ n) {F G ρ σ : Mat n}
    (hF : Matrix.trace F = 0) (hG : Matrix.trace G = 0)
    (hρ : Matrix.trace ρ = 0) (hσ : Matrix.trace σ = 0) :
    (∫ u, entry F ρ u * entry G σ u ∂levelMixerHaar n) =
      Matrix.trace (F * G) * Matrix.trace (ρ * σ) / ((n : ℂ) ^ 2 - 1) := by
  have hd : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₂ : (n : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith))
  rw [integral_entry_mul hn, hF, hG, hρ, hσ]
  field_simp
  ring


/-- The scalar trace contribution of an effect on the live body. -/
def centered (F : Mat n) : Mat n := F - (Matrix.trace F / (n : ℂ)) • 1

theorem trace_centered (hn : n ≠ 0) (F : Mat n) : Matrix.trace (centered F) = 0 := by
  have hd : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold centered
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hd, sub_self]

theorem entry_centered (F ρ : Mat n) (u : LevelMixer n) :
    entry (centered F) ρ u = entry F ρ u -
      (Matrix.trace F / (n : ℂ)) * Matrix.trace ρ := by
  have hu : u.valᴴ * u.val = 1 := by
    have h := (Unitary.star_mul_self_of_mem u.property)
    simpa only [Matrix.star_eq_conjTranspose] using h
  unfold centered entry
  rw [Matrix.mul_sub, Matrix.mul_smul, mul_one, Matrix.sub_mul, Matrix.smul_mul, hu,
    Matrix.sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

theorem integral_entry_centered (F ρ : Mat n) :
    (∫ u, entry (centered F) ρ u ∂levelMixerHaar n) = 0 := by
  have hi : Integrable (entry F ρ) (levelMixerHaar n) :=
    (entry_continuous F ρ).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [entry_centered]
  rw [integral_sub hi (integrable_const _), integral_const]
  simpa [entry] using sub_eq_zero.mpr (mixerHaarTrace_mean F ρ)

theorem entry_conjTranspose (F ρ : Mat n) (u : LevelMixer n) :
    star (entry F ρ u) = entry Fᴴ ρᴴ u := by
  unfold entry
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm ρᴴ]
  simp only [Matrix.mul_assoc]

/-- Exact covariance for arbitrary retained density blocks. The second
term removes the scalar identity component of the density pairing. -/
theorem integral_entry_mul_conj_of_traceless (hn : 2 ≤ n) {F G : Mat n}
    (hF : Matrix.trace F = 0) (hG : Matrix.trace G = 0) (ρ σ : Mat n) :
    (∫ u, entry F ρ u * star (entry G σ u) ∂levelMixerHaar n) =
      Matrix.trace (F * Gᴴ) / ((n : ℂ) ^ 2 - 1) *
        (Matrix.trace (ρ * σᴴ) - Matrix.trace ρ * star (Matrix.trace σ) / (n : ℂ)) := by
  have hd : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₂ : (n : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ n ^ 2 by nlinarith)]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt (by nlinarith))
  simp_rw [entry_conjTranspose]
  rw [integral_entry_mul hn, hF, Matrix.trace_conjTranspose, hG, star_zero, Matrix.trace_conjTranspose]
  field_simp
  ring

/-- Centering takes place separately for every spectator entry on the
same Haar draw. In particular, arbitrarily correlated fixed input
blocks may enter this formula. -/
theorem integral_centered_covariance (hn : 2 ≤ n) (F G ρ σ : Mat n) :
    (∫ u, entry (centered F) ρ u * star (entry (centered G) σ u) ∂levelMixerHaar n) =
      Matrix.trace (centered F * (centered G)ᴴ) / ((n : ℂ) ^ 2 - 1) *
        (Matrix.trace (ρ * σᴴ) - Matrix.trace ρ * star (Matrix.trace σ) / (n : ℂ)) :=
  integral_entry_mul_conj_of_traceless hn (trace_centered (by omega) _)
    (trace_centered (by omega) _) ρ σ

end QG.Scalar.Evaporation.ScalarContactMoments
