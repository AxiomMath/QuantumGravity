import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockMate
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Matrix coefficients of the actual proper rotation action. We use
the conjugate representation on the positive magnetic columns, as in
the recoiling attachment. Haar measure has total mass one. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Matrix Classical

namespace QG.Scalar.Binding.OccupiedMagnetic

open MovingSpin (Weight)
open MovingSpinCover (descended descended_mul descended_one continuous_descended)
open private action_unitary from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinOrthogonality
open private vacancyFrameHaar_right_preserving from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockMate

private theorem haar_inv : vacancySO3Haar.IsInvInvariant := by
  let _ : vacancySO3Haar.IsMulRightInvariant :=
    ⟨fun g => (vacancyFrameHaar_right_preserving g).map_eq⟩
  let _ : IsFiniteMeasure vacancySO3Haar.inv := vacancySO3Haar.isFiniteMeasure_map _
  let K : TopologicalSpace.PositiveCompacts VacancySO3 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have he := Measure.haarMeasure_unique vacancySO3Haar.inv K
  change vacancySO3Haar.inv = vacancySO3Haar.inv Set.univ • vacancySO3Haar at he
  exact ⟨by simpa [Measure.inv, Measure.map_apply measurable_inv MeasurableSet.univ] using he⟩

abbrev Magnetic (l : ℕ) := Weight (2 * l)

theorem descended_inv (l : ℕ) (g : VacancySO3) :
    descended l g⁻¹ = (descended l g)ᴴ := by
  have hu : (descended l g)ᴴ * descended l g = 1 := action_unitary _ _
  calc
    _ = ((descended l g)ᴴ * descended l g) * descended l g⁻¹ := by rw [hu, Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc, ← descended_mul, mul_inv_cancel, descended_one, Matrix.mul_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : VacancySO3 →* (V ≃ₗᵢ[ℂ] V))
    (hc : ∀ v, Continuous (fun g => ρ g v))

/-- The action on one copy, in the same convention as internalRotate. -/
def Transforms {l : ℕ} (v : Magnetic l → V) : Prop :=
  ∀ g : VacancySO3, ∀ i, ρ g (v i) =
    ∑ k, conj (descended l g k i) • v k

omit [CompleteSpace V] in
include hc in
theorem integrable (l : ℕ) (i k : Magnetic l) (v : V) :
    Integrable (fun g => descended l g i k • ρ g v) vacancySO3Haar :=
  (((continuous_descended l).matrix_elem i k).smul (hc v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Magnetic matrix unit in the given strongly continuous representation. -/
def entry (l : ℕ) (i k : Magnetic l) : V →L[ℂ] V := by
  let U : V →ₗ[ℂ] V :=
    { toFun := fun v => ∫ g, descended l g i k • ρ g v ∂vacancySO3Haar
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (integrable ρ hc l i k v) (integrable ρ hc l i k w)
      map_smul' := fun a v => by
        simp only [map_smul, RingHom.id_apply, smul_comm (descended l _ i k) a, integral_smul] }
  refine (2 * l + 1 : ℂ) • U.mkContinuous (∫ g, ‖descended l g i k‖ ∂vacancySO3Haar) ?_
  intro v
  change ‖∫ g, descended l g i k • ρ g v ∂vacancySO3Haar‖ ≤ _
  simpa only [norm_smul, LinearIsometryEquiv.norm_map, integral_mul_const] using
    norm_integral_le_integral_norm (μ := vacancySO3Haar) (fun g => descended l g i k • ρ g v)

omit [CompleteSpace V] in
theorem entry_apply (l : ℕ) (i k : Magnetic l) (v : V) :
    entry ρ hc l i k v = (2 * l + 1 : ℂ) •
      ∫ g, descended l g i k • ρ g v ∂vacancySO3Haar := rfl

/-- Moving the left action under the integral produces the magnetic sum. -/
theorem column (l : ℕ) (k : Magnetic l) (v : V) :
    Transforms ρ (fun i => entry ρ hc l i k v) := by
  intro g i
  let φ := fun h => descended l h i k • ρ h v
  have hshift : ρ g (∫ h, φ h ∂vacancySO3Haar) =
      ∫ h, (descended l g⁻¹ * descended l h) i k • ρ h v ∂vacancySO3Haar := by
    change (ρ g).toLinearIsometry (∫ h, φ h ∂vacancySO3Haar) = _
    rw [← (ρ g).toLinearIsometry.integral_comp_comm]
    rw [← integral_mul_left_eq_self (fun h => (ρ g).toLinearIsometry (φ h)) g⁻¹]
    apply integral_congr_ae
    exact ae_of_all _ fun h => by
      change ρ g (descended l (g⁻¹ * h) i k • ρ (g⁻¹ * h) v) = _
      rw [map_smul, descended_mul]
      have hh : ρ g (ρ (g⁻¹ * h) v) = ρ h v := by
        change (ρ g * ρ (g⁻¹ * h)) v = _
        rw [← map_mul, mul_inv_cancel_left]
      rw [hh]
  simp only [entry_apply, map_smul]
  rw [show ρ g (∫ h, descended l h i k • ρ h v ∂vacancySO3Haar) = _ from hshift, descended_inv]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, starRingEnd_apply, Finset.sum_smul,
    mul_smul]
  have hint (j : Magnetic l) : Integrable
      (fun h => star (descended l g j i) • descended l h j k • ρ h v) vacancySO3Haar :=
    (integrable ρ hc l j k v).smul (star (descended l g j i))
  rw [integral_finsetSum Finset.univ (fun j _ => hint j), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul, smul_comm]

theorem entry_on_column {l : ℕ} {v : Magnetic l → V} (hv : Transforms ρ v)
    (i k m : Magnetic l) :
    entry ρ hc l i k (v m) = if k = m then v i else 0 := by
  unfold Transforms at hv
  rw [entry_apply]
  simp only [hv, Finset.smul_sum, smul_smul, starRingEnd_apply]
  have hint (j : Magnetic l) :
      Integrable (fun g => (descended l g i k * star (descended l g j m)) • v j)
        vacancySO3Haar :=
    ((((continuous_descended l).matrix_elem i k).mul
      ((continuous_descended l).matrix_elem j m).star).smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
  simp only [integral_smul_const, MovingSpinCover.haar_frame_equal]
  by_cases h : k = m
  · have hd : (2 * l + 1 : ℂ) ≠ 0 := by
      exact_mod_cast (show 2 * l + 1 ≠ 0 by omega)
    simp only [h, and_true, ite_true, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, one_div, smul_inv_smul₀ hd]
  · simp [h]

theorem entry_on_other {l l' : ℕ} (h : l ≠ l') {v : Magnetic l' → V}
    (hv : Transforms ρ v) (i k : Magnetic l) (m : Magnetic l') :
    entry ρ hc l i k (v m) = 0 := by
  unfold Transforms at hv
  rw [entry_apply]
  simp only [hv, Finset.smul_sum, smul_smul, starRingEnd_apply]
  have hint (j : Magnetic l') :
      Integrable (fun g => (descended l g i k * star (descended l' g j m)) • v j)
        vacancySO3Haar :=
    ((((continuous_descended l).matrix_elem i k).mul
      ((continuous_descended l').matrix_elem j m).star).smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
  simp only [integral_smul_const, MovingSpinCover.haar_frame_ne h, zero_smul, Finset.sum_const_zero,
    smul_zero]

theorem inner_entry (l : ℕ) (i k : Magnetic l) (v w : V) :
    ⟪entry ρ hc l i k v, w⟫_ℂ = ⟪v, entry ρ hc l k i w⟫_ℂ := by
  let _ := haar_inv
  rw [entry_apply, entry_apply, inner_smul_left, inner_smul_right]
  simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
  congr 1
  rw [← inner_conj_symm, ← integral_inner (integrable ρ hc l i k v),
    ← integral_conj, ← integral_inner (integrable ρ hc l k i w)]
  rw [← integral_inv_eq_self (fun g => ⟪v, descended l g k i • ρ g w⟫_ℂ) vacancySO3Haar]
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  dsimp only
  rw [inner_smul_right, map_mul, inner_conj_symm, inner_smul_right, descended_inv,
    Matrix.conjTranspose_apply, starRingEnd_apply]
  have hu : ρ g (ρ g⁻¹ w) = w := by
    change (ρ g * ρ g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← (ρ g).inner_map_map v (ρ g⁻¹ w), hu]

end QG.Scalar.Binding.OccupiedMagnetic
