import QG.Scalar.BlackHoles.Records.Memory.JoinPromptGibbs

/-! The ordinary rotated price has a bound independent of the carrier rank. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Scalar.Binding (occupationPrice)

private theorem spectralPrice_norm {H : Hilbert} {I : Type} [Fintype I]
    (b : OrthonormalBasis I ℂ H.E) (price : I → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ a, |price a| ≤ K) :
    ‖(∑ a, (price a : ℂ) • outer (b a) (b a) : Op H)‖ ≤ K := by
  let T : Op H := ∑ a, (price a : ℂ) • outer (b a) (b a)
  apply ContinuousLinearMap.opNorm_le_bound T hK
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [mul_pow, ← b.repr.norm_map (T v), ← b.repr.norm_map v, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hentry (j : I) : (b.repr (T v)).ofLp j = (price j : ℂ) * (b.repr v).ofLp j := by
    change b.repr (T v) j = _ * b.repr v j
    simp only [b.repr_apply_apply, T, sum_apply, smul_apply, ScalarModel.outer,
      InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single j]
    · simp
    · intro a _ hne
      simp [b.inner_eq_ite, Ne.symm hne]
    · simp
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hentry, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hp j) 2) (sq_nonneg _)

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

private theorem mountedSpectralPrice_norm (V : Run Q r)
    (basis : OrthonormalBasis ↥(centralFinalCutLabels V (joinOnlyPart Q)) ℂ
      (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))).E)
    (price : ↥(centralFinalCutLabels V (joinOnlyPart Q)) → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hp : ∀ a, |price a| ≤ K) :
    ‖joinGibbsMountedPrice V basis price‖ ≤ K := by
  let I := occupiedIso V.occupiedRead.coords (centralFinalCutLabels V (joinOnlyPart Q))
  let T : Op (Register ↥(centralFinalCutLabels V (joinOnlyPart Q))) :=
    ∑ a, (price a : ℂ) • outer (basis a) (basis a)
  let E := I.toContinuousLinearMap
  have hE : ‖E‖ ≤ 1 := I.norm_toContinuousLinearMap_le
  have hD : ‖E.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hE
  have hT : ‖T‖ ≤ K := spectralPrice_norm basis price hK hp
  change ‖E.adjoint.adjoint.comp (T.comp E.adjoint)‖ ≤ K
  rw [ContinuousLinearMap.adjoint_adjoint]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ 1 * (‖T‖ * 1) := mul_le_mul hE
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ ≤ K := by simpa only [one_mul, mul_one] using hT

set_option maxHeartbeats 700000 in
/-- The number cap times the largest absolute one-particle price bounds
the ordinary mounted test uniformly over rotations and all overflow labels. -/
theorem joinRotatedOrdinaryPrice_norm_le (V : Run Q r)
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q)))
    {ι κ : Type} [Fintype ι] (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    (price : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) (hp : ∀ j, |price j| ≤ L) :
    ‖joinGibbsMountedPrice V (joinSpectralBasis V U)
      (joinGibbsPrice (joinGibbsDigitChart V axes) price (fun _ => 0))‖ ≤
      L * (V.oldReceipt.cap : ℝ) := by
  apply mountedSpectralPrice_norm V _ _ (mul_nonneg hL (Nat.cast_nonneg _))
  intro a
  by_cases ha : V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val
  · rw [joinGibbsDigitChart_price_gt_cap V axes price _ a ha, abs_zero]
    exact mul_nonneg hL (Nat.cast_nonneg _)
  · have hn : cutNumber (joinOnlyPart Q) a.val ≤ V.oldReceipt.cap := le_of_not_gt ha
    have hsum : (∑ j, (a.val (axes (Sum.inl j))).val) ≤ V.oldReceipt.cap := by
      refine le_trans ?_ hn
      unfold cutNumber
      exact Finset.sum_le_sum_of_injOn (fun j => axes (Sum.inl j))
        (axes.injective.comp Sum.inl_injective).injOn (Finset.subset_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    simp only [joinGibbsPrice, joinGibbsDigitChart, Function.Embedding.coeFn_mk,
      dite_eq_left hn, Sum.elim_inl, occupationPrice]
    calc
      _ ≤ ∑ j, |price j * ((a.val (axes (Sum.inl j))).val : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, L * ((a.val (axes (Sum.inl j))).val : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have hocc : 0 ≤ ((a.val (axes (Sum.inl j))).val : ℝ) := Nat.cast_nonneg _
        rw [abs_mul, abs_of_nonneg hocc]
        exact mul_le_mul_of_nonneg_right (hp j) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum) hL

end QG.Scalar.Records
