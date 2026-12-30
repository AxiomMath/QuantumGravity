import QG.Scalar.Scattering.Products.FieldProductLower
import QG.Scalar.Scattering.Products.OrderedAssociate
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationLadder

/-! Physical removal and creation on the finite product domain. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition

open private config_total from QG.Boson.Removal.Extension
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private single_coherent_pair from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

/-- Annihilate the given mode and retain output counts through the cutoff. -/
def fieldRemove {H : Hilbert} (S : Sectors H) (R : ℕ) {f : Amp} (hf : Amplitude f) : Op H :=
  ∑ n ∈ Finset.range (R+1), relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf 0)

variable {H : Hilbert} (S : Sectors H)

private theorem fieldRemove_coherent (R : ℕ) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    fieldRemove S R hf (S.expVec g) =
      pairAmp f g • ∑ n ∈ Finset.range (R+1), orderedCount S n (S.expVec g) := by
  simp only [fieldRemove, sum_apply, relativeEntry_wickAnnihilation_coherent S _ hf hg,
    Finset.smul_sum, countNumberSector, orderedCount]

private theorem fieldRemove_lower (R : ℕ) {f : Amp} (hf : Amplitude f) :
    fieldRemove S R hf =
      ((1 / 2 : ℝ) : ℂ) • orderedLower S R (shift (Complex.I • f)) -
        (((1 / 2 : ℝ) : ℂ) * Complex.I) • orderedLower S R (shift f) := by
  apply onTotal (config_total S)
  intro z
  have hLower (h : realFrameSpace) : orderedLower S R h (S.expVec (configuration z)) =
      (⟪h,z⟫_ℝ : ℂ) • ∑ n ∈ Finset.range (R+1), orderedCount S n (S.expVec (configuration z)) := by
    change _ = (⟪h,z⟫_ℝ : ℂ) • ∑ n ∈ Finset.range (R+1), orderedPower S n z
    simp only [orderedLower, sum_apply, ContinuousLinearMap.comp_apply, orderedSplit_exp,
      orderedInsert_adjoint, orderedPower_inner, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, Finset.smul_sum]
  have hPair : pairAmp f (configuration z) =
      ((1 / 2 : ℝ) : ℂ) * (⟪shift (Complex.I • f),z⟫_ℝ : ℂ) -
        (((1 / 2 : ℝ) : ℂ) * Complex.I) * (⟪shift f,z⟫_ℝ : ℂ) := by
    rw [real_inner_comm z (shift (Complex.I • f)), real_inner_comm z (shift f),
      shift_inner z (amplitude_smul _ hf), shift_inner z hf, pair_smul_right, ← pair_conj]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im]
  rw [fieldRemove_coherent S R hf (config_valid z), sub_apply,
    smul_apply, smul_apply, hLower, hLower,
    smul_smul, smul_smul, ← sub_smul, hPair]

private theorem fieldRemove_count_sum (R m : ℕ) (u : H.E) :
    orderedCount S m (∑ n ∈ Finset.range (R+1), orderedCount S n u) =
      if m ≤ R then orderedCount S m u else 0 := by
  rw [map_sum]
  by_cases hm : m ≤ R
  · rw [ite_eq_left hm, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
    · rw [orderedCount_count, ite_eq_left rfl]
    · intro n _ hn
      rw [orderedCount_count, ite_eq_right hn.symm]
  · rw [ite_eq_right hm]
    apply Finset.sum_eq_zero
    intro n hn
    rw [orderedCount_count, ite_eq_right (by
      rintro rfl
      exact hm (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))]

/-- Removal preserves the input occupation bound, including when the operator
has a smaller cutoff. -/
theorem fieldRemove_low (R : ℕ) {f : Amp} (hf : Amplitude f)
    {r : ℕ} {u : H.E} (hu : u ∈ orderedLow S r) :
    fieldRemove S R hf u ∈ orderedLow S r := by
  by_cases hr : r ≤ R
  · rw [fieldRemove_lower S R hf]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (fieldProductLower_preserves_low S hr _ hu))
      (Submodule.smul_mem _ _ (fieldProductLower_preserves_low S hr _ hu))
  · intro m hm
    have hOp : (orderedCount S m).comp (fieldRemove S R hf) = 0 := by
      apply onTotal (config_total S)
      intro z
      rw [ContinuousLinearMap.comp_apply, fieldRemove_coherent S R hf (config_valid z),
        map_smul, fieldRemove_count_sum, ite_eq_right (by omega : ¬ m ≤ R), smul_zero, zero_apply]
    exact DFunLike.congr_fun hOp u

/-- On the common finite count domain, physical removal differentiates each
factor of the Fock product. -/
theorem fieldRemove_join {R r s : ℕ} {f : Amp} (hf : Amplitude f)
    {u v : H.E} (hu : u ∈ orderedLow S r) (hv : v ∈ orderedLow S s) (hR : r+s ≤ R) :
    fieldRemove S R hf (fieldJoin S r s (orderedPure u v)) =
      fieldJoin S r s (orderedPure (fieldRemove S R hf u) v) +
        fieldJoin S r s (orderedPure u (fieldRemove S R hf v)) := by
  let L : Op H := (fieldJoin S r s).comp (orderedSwap.comp (orderedInsert v))
  let J : Op H := (fieldJoin S r s).comp (orderedInsert u)
  have hL (w : H.E) : L w = fieldJoin S r s (orderedPure w v) := by
    simp only [L, ContinuousLinearMap.comp_apply, orderedInsert_apply, orderedSwap_pure]
  have hJ (w : H.E) : J w = fieldJoin S r s (orderedPure u w) := rfl
  have hDeriv (h : realFrameSpace) :
      orderedLower S R h (fieldJoin S r s (orderedPure u v)) =
        L (orderedLower S R h u) + J (orderedLower S R h v) := by
    rw [hL, hJ, fieldJoin_lower S hR h hu hv]
  rw [← hL (fieldRemove S R hf u), ← hJ (fieldRemove S R hf v), fieldRemove_lower S R hf]
  simp only [sub_apply, smul_apply,
    map_sub, map_smul, hDeriv, smul_add]
  abel

private theorem fieldRemove_adjoint_cutoff {R r : ℕ} {f : Amp} (hf : Amplitude f)
    {u : H.E} (hu : u ∈ orderedLow S r) :
    (fieldRemove S R hf).adjoint u =
      fieldJoin S 1 (min r R) (orderedPure (orderedCount S 1 (S.expVec f))
        (∑ n ∈ Finset.range (R+1), orderedCount S n u)) := by
  let w := orderedCount S 1 (S.expVec f)
  let P := ∑ n ∈ Finset.range (R+1), orderedCount S n u
  have hw : w ∈ orderedLow S 1 := orderedLow_of_count S le_rfl (by
    change orderedCount S 1 (orderedCount S 1 (S.expVec f)) = _
    rw [orderedCount_count, ite_eq_left rfl])
  have hP : P ∈ orderedLow S (min r R) := by
    intro m hm
    dsimp only [P]
    rw [fieldRemove_count_sum]
    split_ifs with h
    · exact hu m (by omega)
    · rfl
  change (fieldRemove S R hf).adjoint u = fieldJoin S 1 (min r R) (orderedPure w P)
  apply eqByTotal (config_total S)
  intro z
  have hSingle : ⟪S.expVec (configuration z), w⟫_ℂ = pairAmp (configuration z) f := by
    apply single_coherent_pair S (config_valid z)
    · rw [rareSingleSector_exponential]
      exact (orderedCount_wave_same S 1 _).trans (S.exponential hf 1)
    · intro n hn
      exact orderedCount_wave_other S hn _
  rw [ContinuousLinearMap.adjoint_inner_right, fieldRemove_coherent S R hf (config_valid z),
    inner_smul_left, starRingEnd_apply, Complex.star_def, pair_conj,
    fieldJoin_pair S hw hP z, hSingle]
  congr 1
  simp only [sum_inner, ← ContinuousLinearMap.adjoint_inner_right, orderedCount_adjoint,
    ← inner_sum, P]

/-- The adjoint multiplies by the single-particle input when the whole
initial state lies within the cutoff. -/
theorem fieldRemove_adjoint {R r : ℕ} {f : Amp} (hf : Amplitude f)
    {u : H.E} (hu : u ∈ orderedLow S r) (hr : r ≤ R) :
    (fieldRemove S R hf).adjoint u =
      fieldJoin S 1 r (orderedPure (orderedCount S 1 (S.expVec f)) u) := by
  rw [fieldRemove_adjoint_cutoff S hf hu, min_eq_left hr,
    orderedLow_sum S (orderedLow_mono S hr hu)]

/-- The adjoint adds at most one to the input occupation bound. -/
theorem fieldRemove_adjoint_low {R r : ℕ} {f : Amp} (hf : Amplitude f)
    {u : H.E} (hu : u ∈ orderedLow S r) :
    (fieldRemove S R hf).adjoint u ∈ orderedLow S (r+1) := by
  rw [fieldRemove_adjoint_cutoff S hf hu]
  exact orderedLow_mono S (by omega : 1 + min r R ≤ r+1) (fieldJoin_low S 1 (min r R) _)

end QG.Scalar.Scattering
