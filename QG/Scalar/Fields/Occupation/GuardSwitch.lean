import QG.Scalar.Fields.Occupation.Selector
import QG.Scalar.Fields.Occupation.SmoothMask
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Compatibility and order of the sharp and smooth triple switches. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexOrder InnerProductSpace ComplexConjugate
namespace QG.Scalar.Fields
open ScalarModel BH Boson Recognition

variable {H : Hilbert} (c : Constants) (s : Schedule) (base J : ℝ)
  (b : Guard.Steps) (S : Sectors H)

theorem sharp_joint : jointMultiplier c s S (sharpProjection c s base J S) := by
  intro n
  refine ⟨fun p _ _ _ => if p ∈ sharpRegion base J then 1 else 0, fun v => ?_⟩
  filter_upwards [sharpProjection_wave c s base J S v n] with k hk
  rw [hk]
  funext l
  change (if Guard.sharp c s base J k then S.wave n v k else 0) l =
    (if Guard.sharp c s base J k then 1 else 0) * S.wave n v k l
  split <;> simp

theorem smooth_joint : jointMultiplier c s S (smoothMask c s base J b S) := by
  intro n
  refine ⟨fun p _ _ _ => (smoothSymbol base J b p : ℂ), fun v => ?_⟩
  filter_upwards [smoothMask_wave c s base J b S v n] with k hk
  rw [hk]
  funext l
  exact Complex.real_smul

theorem count_joint : jointMultiplier c s S (numberCountProjection c S) := by
  intro n
  refine ⟨fun p t _ _ => if t ≤ 2*(1+p.1)^6 then 1 else 0, fun v => ?_⟩
  filter_upwards [numberCountProjection_wave c S n v] with k hk
  rw [hk]
  funext l
  change (if Guard.inCount c k then S.wave n v k else 0) l =
    (if Guard.inCount c k then 1 else 0) * S.wave n v k l
  split <;> simp

theorem first_joint : jointMultiplier c s S (numberMultiplier c b S 0) := by
  intro n
  refine ⟨fun p t _ _ => (Real.cos (Real.pi*b.number (t/(1+p.1)^6)/2) : ℂ), fun v => ?_⟩
  filter_upwards [numberMultiplier_wave c b S 0 n v] with k hk
  rw [hk]
  funext l
  exact Complex.real_smul

theorem spectral_switch {X : Type} [MeasurableSpace X] (A : Spectral H X)
    {f : X → ℝ} (hf : IsBoundedBorel (fun x => (f x : ℂ))) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ A.bounded (fun x => (f x : ℂ)) ∧ ‖A.bounded (fun x => (f x : ℂ))‖ ≤ 1 := by
  constructor
  · rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro v
    rw [← inner_conj_symm, boundedDiag A hf, integral_complex_ofReal, Complex.conj_ofReal]
    simpa using (integral_nonneg (μ := A.law v) fun x => (hb x).1)
  exact boundedNorm A hf zero_le_one fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb x).1]
    exact (hb x).2

theorem triple_borel : IsBoundedBorel (fun t => (b.triple t : ℂ)) := by
  have ht := b.support.2.2.2.2.1
  refine ⟨(ht.2.1 0).continuous.measurable.complex_ofReal, 1, fun x => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (step_bounds ht x).1]
  exact (step_bounds ht x).2

variable (M : Spectrum H)

def tripleGate : Op H := M.P (Set.Ici 1)
def tripleSwitch : Op H := M.bounded (fun t => (b.triple t : ℂ))

theorem tripleGate_spec : IsSelfAdjoint (tripleGate M) ∧ tripleGate M * tripleGate M = tripleGate M := by
  refine ⟨M.symm _ measurableSet_Ici, ?_⟩
  rw [tripleGate, ← M.inter _ _ measurableSet_Ici measurableSet_Ici, Set.inter_self]

theorem tripleGate_mul_switch : tripleGate M * tripleSwitch b M = tripleSwitch b M := by
  have he : ind (Set.Ici (1 : ℝ)) * (fun t => (b.triple t : ℂ)) = fun t => (b.triple t : ℂ) := by
    funext t
    by_cases ht : 1 ≤ t
    · simp [ind,ht]
    simp [b.support.2.2.2.2.1.2.2.2.1 t (le_of_not_ge ht)]
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, tripleGate, ← boundedInd M measurableSet_Ici, tripleSwitch,
    boundedMul M (indBB measurableSet_Ici) (triple_borel b), he]

theorem commuting_projection {P Q : Op H} (hp : IsSelfAdjoint P ∧ P * P = P)
    (hq : IsSelfAdjoint Q ∧ Q * Q = Q) (h : Commute P Q) :
    IsSelfAdjoint (P * Q) ∧ P * Q * (P * Q) = P * Q := by
  constructor
  · change star (P * Q) = _
    rw [star_mul, hp.1.star_eq, hq.1.star_eq, h.eq]
  rw [mul_assoc, ← mul_assoc Q, ← h.eq, mul_assoc P Q, hq.2, ← mul_assoc, hp.2]

theorem supported_le_projection {P T : Op H} (hP : IsSelfAdjoint P ∧ P*P = P)
    (hs : P * T = T) (ht : 0 ≤ T) (hn : ‖T‖ ≤ 1) : T ≤ P := by
  have hu := (CStarAlgebra.norm_le_one_iff_of_nonneg T ht).mp hn
  have hright : T * P = T := by
    have h := congrArg star hs
    rwa [star_mul, hP.1.star_eq, (IsSelfAdjoint.of_nonneg ht).star_eq] at h
  have h := star_left_conjugate_le_conjugate hu P
  rwa [hP.1.star_eq, hs, hright, mul_one, hP.2] at h

end QG.Scalar.Fields
