import QG.Scalar.Scattering.PairComparison.PairShiftBlock
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

/-! Physical gate and occupation support of the fixed-occupation pair shift. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LowerClock

open private lowerClock_cut_gate from QG.Scalar.Scattering.Shifts.HardShiftGatedSupport
open private spectator_ae_of_wave_eq from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem pairShiftSupport_count (T : Op x.H) {i j : ℕ}
    (hT : x.F.number.P {(j : ℝ)} * T * x.F.number.P {(i : ℝ)} = T)
    (hji : j ≤ i + 1) (N : ℕ) (u : x.H.E) (hu : finiteCount x N u) :
    finiteCount x (N+1) (T u) := by
  let I := x.F.number.P {(i : ℝ)}
  let J := x.F.number.P {(j : ℝ)}
  let P := x.F.number.P (Iic (N : ℝ))
  let S := x.F.number.P (Iic ((N+1 : ℕ) : ℝ))
  have hf : T u = J (T (I u)) := (DFunLike.congr_fun hT u).symm
  change P u = u at hu
  change S (T u) = T u
  by_cases hi : i ≤ N
  · have hj : j ≤ N+1 := hji.trans (Nat.succ_le_succ hi)
    have hsub : ({(j : ℝ)} : Set ℝ) ⊆ Iic ((N+1 : ℕ) : ℝ) :=
      singleton_subset_iff.mpr (mem_Iic.mpr (Nat.cast_le.mpr hj))
    have hSJ : S * J = J := by
      dsimp only [S, J]
      rw [← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _), inter_eq_right.mpr hsub]
    rw [hf]
    exact DFunLike.congr_fun hSJ (T (I u))
  · have hdis : ({(i : ℝ)} : Set ℝ) ∩ Iic (N : ℝ) = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr fun h => hi (Nat.cast_le.mp (mem_Iic.mp h)))
    have hIP : I * P = 0 := by
      dsimp only [I, P]
      rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Iic, hdis, jointEvent_empty]
    have hI : I u = 0 := by
      rw [← hu]
      exact DFunLike.congr_fun hIP u
    rw [hf, hI, map_zero, map_zero, map_zero]

/-- The skew part of a represented pair shift is supported in the lower gate
and raises occupation by at most one. -/
theorem pairShiftBlock_support (hB : 0 < B) (hb : B ≤ c.mass/2)
    (Q : ∀ n, Spins n → Op x.H) (hs : ∀ n b, IsStarProjection (Q n b))
    (hc : ∀ n b v, x.F.number.P {((2+n : ℕ) : ℝ)} (Q n b v) = Q n b v)
    (hcut : ∀ n b N v, Q n b (cut x B N v) = cut x B N (Q n b v))
    (n : ℕ) (R : Op x.H) (he : ∀ u v, ⟪v, R u⟫_ℂ = pairShiftBlock hB hb Q n u v) :
    gate x B * (R - R.adjoint) = R - R.adjoint ∧
      ∀ N u, finiteCount x N u → finiteCount x (N+1) ((R - R.adjoint) u) := by
  let G := gate x B
  let I := x.F.number.P {((2+n : ℕ) : ℝ)}
  let J := x.F.number.P {((3+n : ℕ) : ℝ)}
  have hG : IsSelfAdjoint G := gate_isSelfAdjoint x B
  have hI : IsSelfAdjoint I := x.F.number.symm _ (measurableSet_singleton _)
  have hJ : IsSelfAdjoint J := x.F.number.symm _ (measurableSet_singleton _)
  have hGR : G * R = R := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [mul_apply_eq_comp, ← G.adjoint_inner_left, hG.adjoint_eq]
    change ⟪gate x B v, R u⟫_ℂ = _
    simp only [he, pairShiftBlock, lowerClock_cut_gate]
  have hRG : R * G = R := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    change ⟪v, R (gate x B u)⟫_ℂ = _
    simp only [he, pairShiftBlock, lowerClock_cut_gate]
  have hGRa : G * R.adjoint = R.adjoint := by
    simpa only [star_mul, hG.star_eq, star_eq_adjoint] using congrArg star hRG
  refine ⟨by rw [mul_sub, hGR, hGRa], ?_⟩
  have hQI (b : Spins n) : Q n b * I = Q n b := by
    have hi : I * Q n b = Q n b := ContinuousLinearMap.ext (hc n b)
    simpa only [star_mul, hI.star_eq, (hs n b).isSelfAdjoint.star_eq] using congrArg star hi
  have hIn (v : x.H.E) (b : Spins n) :
      Q n b (cut x B (n+3) (I v)) = Q n b (cut x B (n+3) v) := by
    simp only [hcut, show Q n b (I v) = Q n b v from DFunLike.congr_fun (hQI b) v]
  have hRI : R * I = R := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    change ⟪v, R (I u)⟫_ℂ = _
    simp only [he, pairShiftBlock, hIn]
  have hOut (v : x.H.E) :
      x.F.wave (3+n) (cut x B (n+3) (J v)) =ᵐ[volume] x.F.wave (3+n) (cut x B (n+3) v) := by
    filter_upwards [cut_wave x B (n+3) (3+n) (J v), cut_wave x B (n+3) (3+n) v,
      x.F.count {((3+n : ℕ) : ℝ)} (measurableSet_singleton _) (3+n) v] with k h₁ h₂ h₃
    have hw : x.F.wave (3+n) (J v) k = x.F.wave (3+n) v k := by
      simpa [J] using h₃
    rw [h₁, h₂, hw]
  have hJR : J * R = R := by
    ext u : 1
    apply ext_inner_left ℂ
    intro v
    rw [mul_apply_eq_comp, ← J.adjoint_inner_left, hJ.adjoint_eq, he, he]
    simp only [pairShiftBlock]
    apply congrArg ((Canonical.RadialForms.coefficient 2 3 n : ℂ) * ·)
    refine Finset.sum_congr rfl fun b _ => integral_congr_ae ?_
    filter_upwards [spectator_ae_of_wave_eq (r := 3) (n := n) (hOut v) b] with k hk
    exact lowerClock_shiftPair_congr _ EventuallyEq.rfl hk
  have hR : J * R * I = R := by rw [hJR, hRI]
  have hRa : I * R.adjoint * J = R.adjoint := by
    simpa only [star_mul, hI.star_eq, hJ.star_eq, ← mul_assoc, star_eq_adjoint] using congrArg star hR
  intro N u hu
  have h₁ := pairShiftSupport_count R hR (show 3+n ≤ (2+n)+1 by omega) N u hu
  have h₂ := pairShiftSupport_count R.adjoint hRa (show 2+n ≤ (3+n)+1 by omega) N u hu
  simpa only [finiteCount, sub_apply, map_sub] using congrArg₂ (· - ·) h₁ h₂

end QG.Scalar.Scattering
