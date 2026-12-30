import QG.Scalar.Measurements.Stations.QuantumFields.StationChoi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! A finite-output dilation preserving every commuting bounded operator. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Witness QG.Recognition QG.Scalar.Records

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000

variable {α : Type} [Fintype α] {K R Z : Hilbert}

private theorem stationChoi_commute (J : Split (Register α) K R)
    (D : Channel K (Register α)) (Y : Op K) (hY : ∀ A, Commute Y (D.pull A)) :
    Commute (stationChoi J D) (J.right.pull Y) := by
  unfold stationChoi
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  refine (split_commute J (mu i j) Y).mul_left ?_
  apply onTotal (pairTotal J)
  rintro ⟨a, b⟩
  simp only [mul_apply_eq_comp, J.second]
  exact congrArg (J.pair a) (DFunLike.congr_fun (hY (mu i j)).eq.symm b)

private def stationDilationMap (J : Split (Register α) K R) (S : Split (Register α) R Z)
    (D : Channel K (Register α)) : Between K Z :=
  ∑ i : α, (pairWith (swapLegs S) (ket i)).comp
    ((CFC.sqrt (stationChoi J D)).comp (pairWith (swapLegs J) (ket i)))

private theorem stationDilationMap_apply (J : Split (Register α) K R)
    (S : Split (Register α) R Z) (D : Channel K (Register α)) (v : K.E) :
    stationDilationMap J S D v =
      ∑ i : α, S.pair (ket i) (CFC.sqrt (stationChoi J D) (J.pair (ket i) v)) := by
  simp only [stationDilationMap, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

private theorem stationChoi_root_entry (J : Split (Register α) K R)
    (D : Channel K (Register α)) (Y : Op K) (hY : ∀ A, Commute Y (D.pull A))
    (i j : α) (u v : K.E) :
    ⟪CFC.sqrt (stationChoi J D) (J.pair (ket i) u),
      J.right.pull Y (CFC.sqrt (stationChoi J D) (J.pair (ket j) v))⟫_ℂ =
      ⟪u, (D.pull (mu i j) * Y) v⟫_ℂ := by
  let Q := CFC.sqrt (stationChoi J D)
  let T := J.right.pull Y
  have hcomm : Commute Q T :=
    (stationChoi_commute J D Y hY).cfcₙ_nnreal NNReal.sqrt
  have hsq : Q * Q = stationChoi J D :=
    CFC.sqrt_mul_sqrt_self _ (stationChoi_nonneg J D)
  have hsymm : Q.IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (stationChoi J D))).isSymmetric
  have hprod : Q * (T * Q) = stationChoi J D * T := calc
    _ = Q * (Q * T) := congrArg (fun B : Op R => Q * B) hcomm.eq.symm
    _ = _ := by rw [← mul_assoc, hsq]
  calc
    _ = ⟪J.pair (ket i) u, (Q * (T * Q)) (J.pair (ket j) v)⟫_ℂ :=
      hsymm (J.pair (ket i) u) (T (Q (J.pair (ket j) v)))
    _ = ⟪J.pair (ket i) u, stationChoi J D (J.pair (ket j) (Y v))⟫_ℂ := by
      rw [hprod, mul_apply_eq_comp]
      exact congrArg (fun w : R.E => ⟪J.pair (ket i) u, stationChoi J D w⟫_ℂ)
        (J.second Y (ket j) v)
    _ = _ := stationChoi_entry J D i j u (Y v)

private theorem stationDilationMap_entry (J : Split (Register α) K R)
    (S : Split (Register α) R Z) (D : Channel K (Register α))
    (X : Op (Register α)) (Y : Op K) (hY : ∀ A, Commute Y (D.pull A)) (u v : K.E) :
    ⟪stationDilationMap J S D u,
      (S.left.pull X * S.right.pull (J.right.pull Y)) (stationDilationMap J S D v)⟫_ℂ =
      ⟪u, (D.pull X * Y) v⟫_ℂ := by
  simp only [stationDilationMap_apply, map_sum, sum_inner, inner_sum,
    mul_apply_eq_comp, S.second, S.first, S.inner]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : α, ∑ j : α, ⟪ket i, X (ket j)⟫_ℂ * ⟪u, (D.pull (mu i j) * Y) v⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [stationChoi_root_entry J D Y hY]
    _ = ⟪u, D.pull X (Y v)⟫_ℂ := by
      conv_rhs => rw [expand_mu X]
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, inner_sum, inner_smul_right,
        mul_apply_eq_comp]

/-- A single dilation realizes the channel jointly with its full commutant. -/
theorem stationCommutingDilation_exists (D : Channel K (Register α)) :
    ∃ (R Z : Hilbert) (J : Split (Register α) K R)
      (S : Split (Register α) R Z) (V : Iso K Z),
      ∀ X Y, (∀ A, Commute Y (D.pull A)) →
        isometry V (S.left.pull X * S.right.pull (J.right.pull Y)) = D.pull X * Y := by
  obtain ⟨R, ⟨J⟩⟩ := hasSplit (Register α) K
  obtain ⟨Z, ⟨S⟩⟩ := hasSplit (Register α) R
  let W := stationDilationMap J S D
  have hW (v : K.E) : ‖W v‖ = ‖v‖ := by
    have h := stationDilationMap_entry J S D 1 1 (fun A => Commute.one_left (D.pull A)) v v
    rw [J.right.total, S.right.total, S.left.total, D.total, one_mul, one_mul,
      one_apply_eq_self, one_apply_eq_self] at h
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h
  let V : Iso K Z := ⟨W.toLinearMap, hW⟩
  refine ⟨R, Z, J, S, V, fun X Y hY => operatorDiag fun v => ?_⟩
  change ⟪v, sandwich V.toContinuousLinearMap (S.left.pull X * S.right.pull (J.right.pull Y)) v⟫_ℂ = _
  rw [sandwichEntry]
  exact stationDilationMap_entry J S D X Y hY v v

end QG.Scalar.Measurements.Stations
