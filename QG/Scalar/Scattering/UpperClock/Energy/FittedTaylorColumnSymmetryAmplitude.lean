import QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetry
import QG.Scalar.Scattering.Trees.Vertices.Multilinearity

/-! Physical amplitudes representing the original localized Hilbert columns. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.TensorTests QG.Canonical
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
namespace FittedTaylorWickSymmetry

open QG.Scalar.Binding FittedGramSymmetry BH.RegularFlow
open BindingSourceRotation (spinEntry)
open BindingInternalRotation (spatial)
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (c : Constants)

/-- Physical amplitudes supported on one ball on which the polarized
Taylor form is tested using the original unweighted coordinates. -/
structure FormLaws {n : ℕ} (R : ℝ) (A : TrialTaylorForm n) : Prop where
  rotation : ∀ (y : Fin n → Amp), (∀ i, X 2 (y i)) →
    (∀ i, ∀ᵐ p ∂(volume : Measure Space3), p ∉ Metric.closedBall (0 : Space3) R → y i p = 0) →
    ∀ G : VacancySO3, A (fun i => coordinates 0 (transformAmp (physicalRotationLorentz G) (y i))) =
      A (fun i => coordinates 0 (y i))
  sign : ∀ (y : Fin n → Amp), (∀ i, X 2 (y i)) →
    (∀ i, ∀ᵐ p ∂(volume : Measure Space3), p ∉ Metric.closedBall (0 : Space3) R → y i p = 0) →
    A (fun i => coordinates 0 (signAmp (y i))) = A (fun i => coordinates 0 (y i))
  mate : ∀ (y : Fin n → Amp), (∀ i, X 2 (y i)) →
    (∀ i, ∀ᵐ p ∂(volume : Measure Space3), p ∉ Metric.closedBall (0 : Space3) R → y i p = 0) →
    A (fun i => coordinates 0 (realMate (y i))) = conj (A (fun i => coordinates 0 (y i)))

/-- The original Fourier column, with its one-leg energy conversion. -/
def columnAmplitude (g θ θ' : Space3 → ℝ) (c : Constants) (d : Component) (k : Space3) : Amp :=
  fun p a => (Real.sqrt (c.hbar * ‖k‖) : ℂ) * trialLocalizedColumn g θ θ' a d p k

local notation "Y" => columnAmplitude g θ θ' c

theorem columnAmplitude_support {R : ℝ}
    (hSupp : Function.support θ' ⊆ Metric.closedBall (0 : Space3) R)
    (d : Component) (k : Space3) {p : Space3} (hp : p ∉ Metric.closedBall (0 : Space3) R) :
    Y d k p = 0 := by
  have hz : θ' p = 0 := by
    by_contra hn
    exact hp (hSupp hn)
  funext a
  simp [columnAmplitude, trialLocalizedColumn_output_support g θ θ' a d hz]

theorem columnAmplitude_screen (d : Component) (k p : Space3) : Screen p (Y d k p) := by
  have hY : Y d k p =
      ((Real.sqrt (c.hbar * ‖k‖) : ℂ) * (θ' p : ℂ) *
        (trialWindowKernel g 0 p k * (θ k : ℂ))) • screenCoordinate d p := by
    funext a
    simp only [columnAmplitude, trialLocalizedColumn, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hY]
  exact screen_smul _ (screenCoordinate_screen d p)

include hg hθm hθ'm hθ hθ' in
theorem columnAmplitude_X {R : ℝ}
    (hSupp : Function.support θ' ⊆ Metric.closedBall (0 : Space3) R)
    (m : ℕ) (d : Component) (k : Space3) : X m (Y d k) := by
  have hWeight : Continuous (fun p : Space3 => bracket p ^ m) := by unfold bracket; fun_prop
  refine ⟨fun a => ?_, Eventually.of_forall fun p => ?_⟩
  · have hMeas : Measurable (fun p : Space3 => xWeight m (Y d k) p a) := by
      have hColumn := (trialLocalizedColumn_measurable hg hθm hθ'm a d).comp
        (measurable_id.prodMk (measurable_const (a := k)))
      exact (Complex.continuous_ofReal.measurable.comp hWeight.measurable).mul
        (measurable_const.mul hColumn)
    have hSupp' : HasCompactSupport (fun p => xWeight m (Y d k) p a) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun p hp => by
        by_contra hn
        apply hp
        change ((bracket p ^ m) • Y d k p) a = 0
        rw [columnAmplitude_support c hSupp d k hn, smul_zero, Pi.zero_apply]
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn hWeight.continuousOn
    refine hSupp'.memLp_of_bound hMeas.aestronglyMeasurable
      (max C 0 * ‖(Real.sqrt (c.hbar * ‖k‖) : ℂ)‖ * (6 * trialFourierScale^2 * ∫ y, ‖g y‖)) ?_
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ Metric.closedBall (0 : Space3) R
    · change ‖(bracket p ^ m : ℝ) • ((Real.sqrt (c.hbar * ‖k‖) : ℂ) *
        trialLocalizedColumn g θ θ' a d p k)‖ ≤ _
      rw [norm_smul, norm_mul, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right ((hC p hp).trans (le_max_left _ _)) (norm_nonneg _))
        (trialLocalizedColumn_norm_le g hθ hθ' d a p k) (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    · change ‖((bracket p ^ m) • Y d k p) a‖ ≤ _
      rw [columnAmplitude_support c hSupp d k hp, smul_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg _))
        ((norm_nonneg _).trans (trialLocalizedColumn_norm_le g hθ hθ' d a p k))
  · simpa only [xWeight, weightedAmp, Complex.coe_smul] using
      screen_smul (bracket p ^ m : ℝ) (columnAmplitude_screen c d k p)

private theorem coordinates_zero_of_ae (y : Amp) (v : TrialColumnSpace)
    (h : ∀ a, (v a : Space3 → ℂ) =ᵐ[volume] fun p => y p a) :
    coordinates 0 y = v := by
  funext a
  have ha : MemLp (fun p => xWeight 0 y p a) 2 volume := by
    have hv : MemLp (v a : Space3 → ℂ) 2 volume := Lp.memLp (v a)
    exact MemLp.ae_eq (by simpa only [xWeight, weightedAmp, pow_zero, one_smul] using h a) hv
  rw [coordinates, dite_eq_left ha]
  apply Lp.ext
  exact ha.coeFn_toLp.trans (by simpa only [xWeight, weightedAmp, pow_zero, one_smul] using (h a).symm)

local notation "T" => trialTaylorColumn hg hθm hθ'm hθ hθ' hS c

theorem trialTaylorColumn_ae (d a : Component) (k : Space3) :
    (T d k a : Space3 → ℂ) =ᵐ[volume] fun p => Y d k p a := by
  unfold trialTaylorColumn
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [trialLocalizedLpColumn_ae_eq hg hθm hθ'm hθ hθ' hS a d k] with p hp
  simp only [Pi.smul_apply, smul_eq_mul, hp, columnAmplitude]

theorem coordinates_columnAmplitude (d : Component) (k : Space3) :
    coordinates 0 (Y d k) = T d k :=
  coordinates_zero_of_ae _ _ (fun a => trialTaylorColumn_ae hg hθm hθ'm hθ hθ' hS c d a k)

private theorem columnAmplitude_rotate_apply (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (G : VacancySO3) (d a : Component) (k p : Space3) (hp : p ≠ 0) :
    transformAmp (physicalRotationLorentz G) (Y d k) p a =
      ∑ b, spinEntry (spatial G) b d * Y b (spatial G k) p a := by
  let Q := spatial G
  have hR := physicalRotationLorentz_spatial G
  have hs : Screen ((vacancyLorentzRotation (physicalRotationLorentz G) (physicalRotationLorentz_rest G)).val.symm p)
      (Y d k ((vacancyLorentzRotation (physicalRotationLorentz G) (physicalRotationLorentz_rest G)).val.symm p)) := by
    rw [hR]
    exact columnAmplitude_screen c d k (Q.symm p)
  rw [BindingSourceRotation.transformAmp_rest _ (physicalRotationLorentz_rest G) _ hp hs, hR]
  have hW := trialWindowKernel_rotation hgQ Q (Q.symm p) k
  rw [Q.apply_symm_apply] at hW
  have hθp : θ' (Q.symm p) = θ' p := hθ'Q Q.symm p
  have h := screenCoordinate_rotation G (Q.symm p) a d
  change (∑ b, screenCoordinate b (Q (Q.symm p)) a * spinEntry Q b d) =
    ∑ b, spinEntry Q a b * screenCoordinate d (Q.symm p) b at h
  rw [Q.apply_symm_apply] at h
  let w := (Real.sqrt (c.hbar * ‖k‖) : ℂ) * (θ' p : ℂ) *
    (trialWindowKernel g 0 (Q.symm p) k * (θ k : ℂ))
  have hLeft (b : Component) : spinEntry Q a b * Y d k (Q.symm p) b =
      w * (spinEntry Q a b * screenCoordinate d (Q.symm p) b) := by
    simp only [w, columnAmplitude, trialLocalizedColumn, hθp]
    ring
  have hRight (b : Component) : spinEntry Q b d * Y b (Q k) p a =
      w * (screenCoordinate b p a * spinEntry Q b d) := by
    simp only [w, columnAmplitude, trialLocalizedColumn, Q.norm_map, hθQ Q, hW]
    ring
  change (∑ b, spinEntry Q a b * Y d k (Q.symm p) b) = ∑ b, spinEntry Q b d * Y b (Q k) p a
  simp_rw [hLeft, hRight]
  rw [← Finset.mul_sum, ← Finset.mul_sum, h]

theorem coordinates_columnAmplitude_rotate (hgQ : Radial g) (hθQ : Radial θ) (hθ'Q : Radial θ')
    (G : VacancySO3) (d : Component) (k : Space3) :
    coordinates 0 (transformAmp (physicalRotationLorentz G) (Y d k)) =
      ∑ b, spinEntry (spatial G) b d • T b (spatial G k) := by
  apply coordinates_zero_of_ae
  intro a
  rw [Finset.sum_apply]
  let U (b : Component) (p : Space3) := spinEntry (spatial G) b d * Y b (spatial G k) p a
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum (g := U) fun b _ => ?_).trans ?_)
  · exact (Lp.coeFn_smul _ _).trans
      ((trialTaylorColumn_ae hg hθm hθ'm hθ hθ' hS c b a (spatial G k)).const_smul _)
  · filter_upwards [show ∀ᵐ p : Space3 ∂volume, p ≠ 0 from ae_iff.mpr (by simp)] with p hp
    simpa only [Finset.sum_apply, U] using
      (columnAmplitude_rotate_apply c hgQ hθQ hθ'Q G d a k p hp).symm

private theorem columnAmplitude_sign_apply (d a : Component) (k p : Space3) :
    signAmp (Y d k) p a = scalarSign d * Y d k p a := by
  rcases d with d | ⟨⟩ <;> rcases a with a | ⟨⟩ <;>
    simp [columnAmplitude, signAmp, scalarSign, sc, trialLocalizedColumn, screenCoordinate]

theorem coordinates_columnAmplitude_sign (d : Component) (k : Space3) :
    coordinates 0 (signAmp (Y d k)) = scalarSign d • T d k := by
  apply coordinates_zero_of_ae
  intro a
  refine (Lp.coeFn_smul _ _).trans
    (((trialTaylorColumn_ae hg hθm hθ'm hθ hθ' hS c d a k).const_smul (scalarSign d)).trans ?_)
  exact Eventually.of_forall fun p => (columnAmplitude_sign_apply c d a k p).symm

theorem coordinates_columnAmplitude_mate (hθQ : Radial θ) (hθ'Q : Radial θ')
    (d : Component) (k : Space3) : coordinates 0 (realMate (Y d k)) = T d (-k) := by
  have hY : realMate (Y d k) = Y d (-k) := by
    funext p a
    change conj ((Real.sqrt (c.hbar * ‖k‖) : ℂ) * trialLocalizedColumn g θ θ' a d (-p) k) =
      (Real.sqrt (c.hbar * ‖-k‖) : ℂ) * trialLocalizedColumn g θ θ' a d p (-k)
    simp only [map_mul, Complex.conj_ofReal, norm_neg, ← localizedColumn_mate hθQ hθ'Q, neg_neg]
  rw [hY, coordinates_columnAmplitude]

end FittedTaylorWickSymmetry
end QG.Scalar.Scattering
