import QG.Scalar.Laboratory.Controls.LabOpeningFlagChannel
import QG.Scalar.Laboratory.Controls.LabOpeningSupply

/-! Complete output comparison on the given mixed-stock columns. The
same read can include both the report and every retained flag. -/

noncomputable section

open ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Witness Recognition QG.Scalar.Records
open private labFlagChannel_exists from QG.Scalar.Laboratory.Controls.LabOpeningFlagChannel
open private labSupplyIso labSupplyColumn labSupplyColumn_apply labSupply_orthogonal_sum_sq from QG.Scalar.Laboratory.Controls.LabOpeningSupply

variable {I : Type} [Fintype I] {H K E : Hilbert}

private theorem labRegisterColumnNorm_le {K : Hilbert} (A : Between (Register I) K) :
    ‖A‖ ≤ Real.sqrt (∑ i : I, ‖A (ket i)‖ ^ 2) := by
  let b := EuclideanSpace.basisFun I ℂ
  have hb (i : I) : b i = ket i := rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  calc
    ‖A z‖ = ‖∑ i : I, b.repr z i • A (b i)‖ := by
      conv_lhs => rw [← b.sum_repr z, map_sum]
      simp only [map_smul]
    _ ≤ ∑ i : I, ‖A (b i)‖ * ‖b.repr z i‖ := by
      simpa only [norm_smul, mul_comm] using norm_sum_le Finset.univ (fun i => b.repr z i • A (b i))
    _ ≤ _ := by
      simpa only [← EuclideanSpace.norm_eq, b.repr.norm_map, hb] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : I => ‖A (b i)‖) (fun i : I => ‖b.repr z i‖)

/-- A comparison of the stacked physical columns controls complete error
on every retained reference after any common normal read. -/
theorem labProcessedDistance_of_columnSquares (P : Channel (joint K ℕ) E)
    (V W : Iso (Register I) (joint K ℕ)) (S : Set (State (Register I))) :
    completeError (process P V) (process P W) S ≤
      2 * Real.sqrt (∑ i : I, ∑' n, ‖V (ket i) n - W (ket i) n‖ ^ 2) := by
  apply (processedDistance P V W S).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (labRegisterColumnNorm_le (V.toContinuousLinearMap - W.toContinuousLinearMap)).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (idleSquare (V (ket i) - W (ket i))).tsum_eq.symm

private theorem labSupplyCanonical_output (U : Supply I H K) :
    U.output = (labSupply_of_orthogonal U.enter U.distinct U.stock).output := by
  apply channel_eq_of_pull_eq
  intro B
  let b := EuclideanSpace.basisFun I ℂ
  have hb : Total b := (totalSpan b).mpr (by
    rw [show Submodule.span ℂ (Set.range b) = ⊤ from b.toBasis.span_eq]
    exact dense_univ)
  apply onTotal hb
  intro j
  apply eqByTotal hb
  intro i
  change ⟪ket i, U.output.pull B (ket j)⟫_ℂ =
    ⟪ket i, (labSupply_of_orthogonal U.enter U.distinct U.stock).output.pull B (ket j)⟫_ℂ
  rw [U.independent, (labSupply_of_orthogonal U.enter U.distinct U.stock).independent]
  rfl

/-- Compare two actual openings and their entire retained outputs on the
original stock columns, with the same physical operation after entry. -/
theorem labSupply_postError_of_columnSquares (C : Channel K E)
    (U U' : Supply I H K) (S : Set (State (Register I))) :
    completeError (postChannel U.output C) (postChannel U'.output C) S ≤
      2 * Real.sqrt (∑ i : I, ∑' n, ‖U.enter i (U.stock.vec n) - U'.enter i (U'.stock.vec n)‖ ^ 2) := by
  let F := firstChannel (LinearIsometryEquiv.refl ℂ (joint K ℕ).E)
  let L := labSupplyIso U.enter U.distinct U.stock
  let L' := labSupplyIso U'.enter U'.distinct U'.stock
  have hU : postChannel U.output C = process (postChannel F C) L := by
    rw [labSupplyCanonical_output U]
    apply channel_eq_of_pull_eq
    intro B
    rfl
  have hU' : postChannel U'.output C = process (postChannel F C) L' := by
    rw [labSupplyCanonical_output U']
    apply channel_eq_of_pull_eq
    intro B
    rfl
  rw [hU, hU']
  refine (labProcessedDistance_of_columnSquares (postChannel F C) L L' S).trans_eq ?_
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply tsum_congr
  intro n
  change ‖labSupplyColumn U.enter (U.stock.vec n) (ket i) -
    labSupplyColumn U'.enter (U'.stock.vec n) (ket i)‖ ^ 2 = _
  rw [labSupplyColumn_apply, labSupplyColumn_apply]

/-- Both original supplies are processed by the same signed wait and
read on the field factor. The full flag factor and complete input
promise are retained in the error bound. -/
theorem labSupply_fullFlags_comparison {c : Constants} {x : Realized c}
    {η : Type} [Fintype η] (U U' : Supply I x.H K) (J : Split x.H (Register η) K)
    (D : Channel x.H (Register Lab.Report)) (t ε : ℝ) (S : Set (State (Register I)))
    (hε : 2 * Real.sqrt (∑ i : I, ∑' n,
      ‖U.enter i (U.stock.vec n) - U'.enter i (U'.stock.vec n)‖ ^ 2) ≤ ε) :
    ∃ (E : Hilbert) (R : Split (Register Lab.Report) (Register η) E)
      (Φ Ψ : Channel (Register I) E),
      FullFlags U J R (waitMap x t ∘ D.pull) Φ.pull ∧
      FullFlags U' J R (waitMap x t ∘ D.pull) Ψ.pull ∧ ErrorLE Φ.pull Ψ.pull ε S := by
  obtain ⟨E, ⟨R⟩⟩ := hasSplit (Register Lab.Report) (Register η)
  let D' := postChannel (rotation (x.wait t)) D
  have hD (B : Op (Register Lab.Report)) : D'.pull B = waitMap x t (D.pull B) := rotationPull _ _
  obtain ⟨C, hC⟩ := labFlagChannel_exists J R D'
  have hFlags (W : Supply I x.H K) :
      FullFlags W J R (waitMap x t ∘ D.pull) (postChannel W.output C).pull :=
    ⟨⟨D', fun B => (hD B).symm⟩, ⟨_, fun _ => rfl⟩,
      fun B F => by rw [postChannel_pull, hC, hD]; rfl⟩
  exact ⟨E, R, postChannel U.output C, postChannel U'.output C, hFlags U, hFlags U',
    ⟨_, _, fun _ => ⟨rfl, rfl⟩, (labSupply_postError_of_columnSquares C U U' S).trans hε⟩⟩

/-- Squared comparison errors add across the actual orthogonal flag
columns, with no extra flag-count factor. Arbitrary intervening waits
can be included in the field vectors before forming these columns. -/
theorem labFlaggedVector_error_sq {η : Type} [Fintype η] (J : Split H (Register η) K)
    (u v : η → H.E) :
    ‖(∑ f, J.pair (u f) (ket f)) - ∑ f, J.pair (v f) (ket f)‖ ^ 2 =
      ∑ f, ‖u f - v f‖ ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hPair (f : η) : J.pair (u f) (ket f) - J.pair (v f) (ket f) =
      J.pair (u f - v f) (ket f) := (map_sub (pairWith J (ket f)) _ _).symm
  simp_rw [hPair]
  rw [labSupply_orthogonal_sum_sq _ (fun f g hfg => ?_)]
  · apply Finset.sum_congr rfl
    intro f _
    rw [pairNorm]
    have hk : ‖ket f‖ = 1 := (EuclideanSpace.basisFun η ℂ).norm_eq_one f
    rw [hk, mul_one]
  · change ⟪J.pair (u f - v f) (ket f), J.pair (u g - v g) (ket g)⟫_ℂ = 0
    rw [J.inner]
    have he : ⟪ket f, ket g⟫_ℂ = 0 :=
      (EuclideanSpace.basisFun η ℂ).orthonormal.inner_eq_zero hfg
    rw [he, mul_zero]

end QG.Scalar.Laboratory
