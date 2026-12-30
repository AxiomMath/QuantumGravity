import QG.Scalar.BlackHoles.Records.Memory.JoinSpectralGibbs
import QG.Scalar.BlackHoles.Records.Memory.JoinFixedNumberPrice
import QG.Scalar.BlackHoles.Records.Memory.JoinPromptSchur

/-! The second-quantized heat-form order on the finite count cutoff. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.RecordTape Witness Recognition

variable {ι : Type} [Fintype ι]

/-- Vacuum carries zero occupation price. Every other number sector uses
the first-leg compression with its particle-number multiplicity. -/
def numberSectorPrice : (m : ℕ) → Op (Register ι) →L[ℂ] Op (Register (FixedNumberString ι m))
  | 0 => 0
  | n + 1 => fixedNumberPrice n

theorem numberSectorPrice_mono (m : ℕ) {T U : Op (Register ι)} (h : T ≤ U) :
    numberSectorPrice m T ≤ numberSectorPrice m U := by
  cases m with
  | zero => simp [numberSectorPrice]
  | succ n => exact fixedNumberPrice_mono n h

theorem numberSectorPrice_pull (m : ℕ) (T : Op (Register ι))
    (U : Unitary (Register ι) (Register ι)) :
    isometry (fixedNumberUnitary_exists m U).choose.toLinearIsometry (numberSectorPrice m T) =
      numberSectorPrice m (isometry U.toLinearIsometry T) := by
  cases m with
  | zero => change sandwich _ 0 = 0; rw [map_zero]
  | succ n => exact fixedNumberPrice_pull n T U _ (fixedNumberUnitary_exists (n + 1) U).choose_spec

theorem numberSectorPrice_diagonal (m : ℕ) (T : Op (Register ι)) (price : ι → ℂ)
    (hT : ∀ w j, (T w).ofLp j = price j * w.ofLp j) :
    numberSectorPrice m T =
      ∑ a : FixedNumberString ι m, (∑ j, (a.val j : ℂ) * price j) • diag a := by
  cases m with
  | zero =>
    change (0 : Op (Register (FixedNumberString ι 0))) = _
    symm
    apply Finset.sum_eq_zero
    intro a _
    have htotal : (∑ j, a.val j) = 0 := (Finset.mem_piAntidiag.mp a.property).1
    have hz (j : ι) : a.val j = 0 :=
      Nat.le_zero.mp ((Finset.single_le_sum (fun k _ => Nat.zero_le (a.val k))
        (Finset.mem_univ j)).trans_eq htotal)
    simp [hz]
  | succ n => exact fixedNumberPrice_diagonal n T price hT

private def cappedSectorEmbedding (N : ℕ) (m : Fin (N + 1)) :
    FixedNumberString ι m.val ↪ CappedNumberString ι N :=
  ⟨fun a => (cappedNumberDegreeEquiv N).symm ⟨m, a⟩,
    fun _ _ h => by simpa using (cappedNumberDegreeEquiv (ι := ι) N).symm.injective h⟩

private def cappedSectorRead (N : ℕ) (m : Fin (N + 1)) :
    Between (Register (CappedNumberString ι N)) (Register (FixedNumberString ι m.val)) :=
  (labelIso (cappedSectorEmbedding N m)).toContinuousLinearMap.adjoint

private theorem cappedSectorRead_apply (N : ℕ) (m : Fin (N + 1)) (v : (Register (CappedNumberString ι N)).E) :
    cappedSectorRead N m v = cappedNumberSector N m v := by
  let S := registerNumberRelabel (cappedNumberDegreeEquiv (ι := ι) N)
  apply eqByTotal (ket_total (FixedNumberString ι m.val))
  intro a
  rw [cappedSectorRead, ContinuousLinearMap.adjoint_inner_right]
  change ⟪labelIso (cappedSectorEmbedding N m) (ket a), v⟫_ℂ = _
  rw [labelIso_ket]
  have he : S (ket (cappedSectorEmbedding N m a)) = ket ⟨m, a⟩ := by
    change registerNumberRelabel _ (ket _) = _
    rw [registerNumberRelabel_ket]
    exact congrArg ket ((cappedNumberDegreeEquiv (ι := ι) N).apply_symm_apply ⟨m, a⟩)
  rw [← S.inner_map_map, he]
  change ⟪ket ⟨m, a⟩, S v⟫_ℂ = ⟪ket a, WithLp.toLp 2 (fun j => (S v).ofLp ⟨m, j⟩)⟫_ℂ
  simp only [ket, EuclideanSpace.basisFun_inner]

private theorem cappedSectorRead_diag (N : ℕ) (m : Fin (N + 1)) (a : FixedNumberString ι m.val) :
    sandwich (cappedSectorRead N m) (diag a) = diag (cappedSectorEmbedding N m a) := by
  let E := labelIso (cappedSectorEmbedding (ι := ι) N m)
  apply ContinuousLinearMap.ext
  intro v
  change E.toContinuousLinearMap.adjoint.adjoint (diag a (E.toContinuousLinearMap.adjoint v)) =
    diag (cappedSectorEmbedding N m a) v
  rw [ContinuousLinearMap.adjoint_adjoint]
  simp only [diag, mu, ScalarModel.outer, InnerProductSpace.rankOne_apply, map_smul,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪E (ket a), v⟫_ℂ • E (ket a) = _
  rw [labelIso_ket]

/-- Block-diagonal second quantization, acting on every sector through
the same finite total-number cap. -/
def cappedNumberPrice (N : ℕ) (T : Op (Register ι)) :
    Op (Register (CappedNumberString ι N)) :=
  ∑ m : Fin (N + 1), sandwich (cappedSectorRead N m) (numberSectorPrice m.val T)

theorem cappedNumberPrice_smul (N : ℕ) (a : ℂ) (T : Op (Register ι)) :
    cappedNumberPrice N (a • T) = a • cappedNumberPrice N T := by
  simp only [cappedNumberPrice, Finset.smul_sum, map_smul]

/-- The finite-cap price is exactly the literal digit-diagonal occupation
quote in a one-particle eigenbasis. -/
theorem cappedNumberPrice_diagonal (N : ℕ) (T : Op (Register ι)) (price : ι → ℂ)
    (hT : ∀ w j, (T w).ofLp j = price j * w.ofLp j) :
    cappedNumberPrice N T =
      ∑ a : CappedNumberString ι N, (∑ j, ((a.val j).val : ℂ) * price j) • diag a := by
  simp only [cappedNumberPrice, numberSectorPrice_diagonal _ T price hT, map_sum, map_smul,
    cappedSectorRead_diag]
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (cappedNumberDegreeEquiv (ι := ι) N).symm _ _ fun a => rfl

/-- Domination of the full heat operator is preserved on the whole
capped register with every coherence allowed. -/
theorem cappedNumberPrice_mono (N : ℕ) {T U : Op (Register ι)} (h : T ≤ U) :
    cappedNumberPrice N T ≤ cappedNumberPrice N U := by
  apply Finset.sum_le_sum
  intro m _
  rw [← sub_nonneg, ← map_sub]
  exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp
      (sub_nonneg.mpr (numberSectorPrice_mono m.val h))).adjoint_conj (cappedSectorRead N m))

/-- Rotating the entire capped occupation carrier intertwines its price
with the one-particle change of basis. -/
theorem cappedNumberPrice_pull (N : ℕ) (T : Op (Register ι))
    (U : Unitary (Register ι) (Register ι)) :
    isometry (cappedNumberUnitary N U).toLinearIsometry (cappedNumberPrice N T) =
      cappedNumberPrice N (isometry U.toLinearIsometry T) := by
  apply operatorDiag
  intro v
  change ⟪v, sandwich (cappedNumberUnitary N U).toLinearIsometry.toContinuousLinearMap
    (cappedNumberPrice N T) v⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪cappedNumberUnitary N U v, cappedNumberPrice N T (cappedNumberUnitary N U v)⟫_ℂ = _
  simp only [cappedNumberPrice, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sandwichEntry (cappedSectorRead N m) (numberSectorPrice m.val T)
      (cappedNumberUnitary N U v) (cappedNumberUnitary N U v),
    sandwichEntry (cappedSectorRead N m)
      (numberSectorPrice m.val (isometry U.toLinearIsometry T)) v v]
  have hL := cappedSectorRead_apply N m (cappedNumberUnitary N U v)
  have hR := cappedSectorRead_apply N m v
  let V := (fixedNumberUnitary_exists m.val U).choose
  let y := cappedNumberSector N m v
  calc
    _ = ⟪V y, numberSectorPrice m.val T (V y)⟫_ℂ := by
      exact congrArg (fun z => ⟪z, numberSectorPrice m.val T z⟫_ℂ)
        (hL.trans (cappedNumberUnitary_sector_apply N m U v))
    _ = ⟪y, numberSectorPrice m.val (isometry U.toLinearIsometry T) y⟫_ℂ := by
      rw [← numberSectorPrice_pull]
      change ⟪V y, numberSectorPrice m.val T (V y)⟫_ℂ =
        ⟪y, sandwich V.toLinearIsometry.toContinuousLinearMap (numberSectorPrice m.val T) y⟫_ℂ
      exact (sandwichEntry V.toLinearIsometry.toContinuousLinearMap (numberSectorPrice m.val T) y y).symm
    _ = _ := (congrArg (fun z =>
      ⟪z, numberSectorPrice m.val (isometry U.toLinearIsometry T) z⟫_ℂ) hR).symm

/-- The prompt-free quote on the same capped register is controlled by
the original transported heat price. -/
theorem cappedNumberPrice_prompt_le (N : ℕ) (P : Submodule ℂ (Register ι).E)
    (W : Op (Register ι)) (hW : 1 ≤ W) :
    cappedNumberPrice N (promptSchurPrice P (CFC.sqrt W)) ≤ cappedNumberPrice N W := by
  apply cappedNumberPrice_mono
  exact (promptSchurPrice_le P (CFC.sqrt W)).trans_eq (promptHeatFactor W hW).1

/-- The factor-four price used in the heat trace remains bounded by four
times the original heat price on the whole ordinary carrier. -/
theorem cappedNumberPrice_prompt_four_le (N : ℕ) (P : Submodule ℂ (Register ι).E)
    (W : Op (Register ι)) (hW : 1 ≤ W) :
    cappedNumberPrice N ((4 : ℂ) • promptSchurPrice P (CFC.sqrt W)) ≤
      (4 : ℝ) • cappedNumberPrice N W := by
  rw [cappedNumberPrice_smul]
  change (4 : ℝ) • cappedNumberPrice N (promptSchurPrice P (CFC.sqrt W)) ≤ _
  exact smul_le_smul_of_nonneg_left (cappedNumberPrice_prompt_le N P W hW) (by norm_num)

end QG.Scalar.Records
