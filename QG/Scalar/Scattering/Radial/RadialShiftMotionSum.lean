import QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear

/-! Finite unitary change of spin labels for the hard-shift pairing. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel QG.Scalar.Binding
open QG.Canonical

private theorem onSector_weightedSum (S : RadialMotion) (c : Constants)
    {I : Type*} [Fintype I] {n : ℕ} (w : I → ℂ) (u : I → Sector n) :
    S.onSector c (∑ i, S.scalar (w i) • u i) = ∑ i, w i • S.onSector c (u i) := by
  funext k a
  cases S with
  | sign =>
    simp only [onSector, scalar, RingHom.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  | mate =>
    simp only [onSector, scalar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      starRingEnd_self_apply]
  | spatial y =>
    simp only [onSector, scalar, RingHom.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  | rotate A hA =>
    simp only [onSector, scalar, RingHom.id_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      BindingSourceRotation.spinMix, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

private theorem scalar_conj (S : RadialMotion) (z : ℂ) :
    conj (S.scalar z) = S.scalar (conj z) := by cases S <;> rfl

private theorem sum_weighted_diagonal (S : RadialMotion) {I : Type*} [Fintype I] [DecidableEq I]
    (W : I → I → ℂ) (hW : ∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0)
    (F : I → I → ℂ) :
    (∑ a, ∑ j, ∑ i, (conj (S.scalar (W a j)) * S.scalar (W a i)) * F i j) =
      ∑ i, F i i := by
  have h (j i : I) :
      (∑ a, conj (S.scalar (W a j)) * S.scalar (W a i)) = if j = i then 1 else 0 := by
    simp_rw [scalar_conj, ← map_mul, ← map_sum, hW]
    split_ifs <;> simp
  calc
    _ = ∑ j, ∑ i, (∑ a, conj (S.scalar (W a j)) * S.scalar (W a i)) * F i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
    _ = _ := by simp [h, ite_mul]

set_option linter.unusedVariables false in
/-- A simultaneous finite unitary mixing of the transformed input and output
sections preserves the summed hard-shift pairing up to the action on scalars. -/
theorem shiftPair_sum (S : RadialMotion) {c : Constants} {B : ℝ} (d : HardShift.Data c B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (W : ι → ι → ℂ)
    (hW : ∀ i j, (∑ a, conj (W a i) * W a j) = if i = j then 1 else 0)
    (u u' : ι → Sector 2) (v v' : ι → Sector 3)
    (hu : ∀ i, HardShift.Domain d (u i)) (hv : ∀ i, SymmetricSector (cartesian c (v i)))
    (hu' : ∀ i, HardShift.Domain d (u' i)) (hv' : ∀ i, SymmetricSector (cartesian c (v' i)))
    (heu : ∀ a, u' a =ᵐ[volume] ∑ i, W a i • S.onSector c (u i))
    (hev : ∀ a, v' a =ᵐ[volume] ∑ i, W a i • S.onSector c (v i)) :
    (∑ i, LowerClock.shiftPair d (u' i) (v' i)) =
      S.scalar (∑ i, LowerClock.shiftPair d (u i) (v i)) := by
  let U (a : ι) : Sector 2 := ∑ i, S.scalar (W a i) • u i
  let V (a : ι) : Sector 3 := ∑ i, S.scalar (W a i) • v i
  have hU (a : ι) : HardShift.Domain d (U a) :=
    shiftDomain_weightedSum d u hu (fun i => S.scalar (W a i))
  calc
    _ = ∑ a, LowerClock.shiftPair d (S.onSector c (U a)) (S.onSector c (V a)) := by
      refine Finset.sum_congr rfl fun a _ => lowerClock_shiftPair_congr d ?_ ?_
      · exact (heu a).trans (EventuallyEq.of_eq (onSector_weightedSum S c (W a) u).symm)
      · exact (hev a).trans (EventuallyEq.of_eq (onSector_weightedSum S c (W a) v).symm)
    _ = S.scalar (∑ a, LowerClock.shiftPair d (U a) (V a)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => shiftPair_motion S d (hU a) (V a)
    _ = _ := by
      congr 1
      simp only [U, V, shiftPair_weightedSum d u v hu hv]
      exact sum_weighted_diagonal S W hW (fun i j => LowerClock.shiftPair d (u i) (v j))

end QG.Scalar.Scattering.RadialMotion
